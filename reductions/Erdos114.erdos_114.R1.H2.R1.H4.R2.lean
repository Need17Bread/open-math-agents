import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1
import Mathlib

/-!
# Structural Reduction of Erdős Problem 114 Step R1.H2.R1.H4 (Low Degrees 3 ≤ n ≤ 27)

Following Teng Zhang (arXiv:2611.12830, Sections 8–14) and Dahlke (2026, degree 3), we normalize
every monic polynomial `q` of degree `3 ≤ n ≤ 27` whose finite critical values lie on the unit
circle and are not all equal by:
1. Translating to a centered monic polynomial `p` (`coeff (n - 1) = 0`) with identical lemniscate
   length (`center_poly_props`).
2. Extracting a farthest pair of critical points `x₁, x₂` with `0 < ‖p(x₁) - p(x₂)‖ / 2 ≤ 1`
   (`exists_max_crit_diam`).
3. For the cubic case `n = 3`, proving the exact 1-parameter isometric reduction
   (`cubic_one_param_reduction`): every centered monic cubic with two distinct unit-circle critical
   values has the same lemniscate length as
   `X ^ 3 - C (3 * ((Real.sin γ / 2) ^ ((1 : ℝ) / 3) * Complex.exp ((Real.pi / 6 : ℂ) * Complex.I)) ^ 2) * X + C (Real.cos γ : ℂ)`
   for a unique chord half-angle `γ ∈ (0, π / 2]`.

This splits `Erdos114.erdos_114.R1.H2.R1.H4` into four independent degree regimes:
- `H1`: Degrees `9 ≤ n ≤ 27` (Zhang Sections 8–9, collinear Gram + conditional circle transfer).
- `H2`: Degrees `5 ≤ n ≤ 8` (Zhang Sections 10–13, small-degree line deficits + circle transfer).
- `H3`: Degree `n = 4` (Zhang Section 14, quartic boundary gap).
- `H4`: Degree `n = 3` (Dahlke 2026, 1-parameter cubic lemniscate length bound).
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2

open Polynomial Complex MeasureTheory Filter Set Metric
open scoped Topology ENNReal

section CenteringAndCubicNormalization


private lemma derivative_ne_zero_of_monic_pos {p : ℂ[X]} (hp : p.Monic) (hpos : 0 < p.natDegree) :
    p.derivative ≠ 0 := by
  intro h0
  have hlc : p.derivative.coeff (p.natDegree - 1) = (p.natDegree : ℂ) := by
    rw [coeff_derivative, show p.natDegree - 1 + 1 = p.natDegree by omega, hp.coeff_natDegree,
      one_mul]
    exact_mod_cast (Nat.sub_add_cancel hpos)
  rw [h0, coeff_zero] at hlc
  exact (Nat.cast_ne_zero.mpr hpos.ne') hlc.symm

private lemma coeff_X_sub_C_pow_pred (c : ℂ) :
    ∀ n : ℕ, 1 ≤ n → ((X - C c) ^ n).coeff (n - 1) = -(n : ℂ) * c := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp
    | succ k =>
      have hm : 1 ≤ k + 1 := by omega
      have hmon : ((X - C c) ^ (k + 1)).Monic := (monic_X_sub_C c).pow (k + 1)
      have hdeg : ((X - C c) ^ (k + 1)).natDegree = k + 1 := by
        rw [natDegree_pow, natDegree_X_sub_C, mul_one]
      have hlead : ((X - C c) ^ (k + 1)).coeff (k + 1) = 1 := by
        simpa [hdeg] using hmon.coeff_natDegree
      have hih : ((X - C c) ^ (k + 1)).coeff k = -(k + 1 : ℂ) * c := by
        simpa using ih hm
      simp only [Nat.add_sub_cancel]
      rw [pow_succ, mul_sub, coeff_sub, coeff_mul_X, coeff_mul_C, hih, hlead]
      push_cast
      ring

private lemma center_poly_props {n : ℕ} (hn : 2 ≤ n) {q : ℂ[X]}
    (hq : q.Monic) (hdq : q.natDegree = n)
    (hunit : ∀ x : ℂ, q.derivative.IsRoot x → ‖q.eval x‖ = 1)
    (hmulti : ∃ x y : ℂ, q.derivative.IsRoot x ∧ q.derivative.IsRoot y ∧ q.eval x ≠ q.eval y) :
    ∃ p : ℂ[X], p.Monic ∧ p.natDegree = n ∧ p.coeff (n - 1) = 0 ∧
      (∀ x : ℂ, p.derivative.IsRoot x → ‖p.eval x‖ = 1) ∧
      (∃ x y : ℂ, p.derivative.IsRoot x ∧ p.derivative.IsRoot y ∧ p.eval x ≠ p.eval y) ∧
      Erdos114.lemniscateLength p = Erdos114.lemniscateLength q := by
  let c₀ : ℂ := q.coeff (n - 1) / (n : ℂ)
  let p : ℂ[X] := q.comp (X - C c₀)
  have hlin_mon : (X - C c₀).Monic := monic_X_sub_C c₀
  have hlin_deg : (X - C c₀).natDegree = 1 := natDegree_X_sub_C c₀
  have hp_mon : p.Monic := hq.comp hlin_mon (by rw [hlin_deg]; norm_num)
  have hp_deg : p.natDegree = n := by
    simp [p, natDegree_comp, hdq, hlin_deg]
  have hp_center : p.coeff (n - 1) = 0 := by
    have hsum : q = (∑ i ∈ Finset.range (n - 1), C (q.coeff i) * X ^ i) +
        C (q.coeff (n - 1)) * X ^ (n - 1) + X ^ n := by
      have h0 := q.as_sum_range_C_mul_X_pow
      rw [hdq, Finset.sum_range_succ, show n = (n - 1) + 1 by omega,
        Finset.sum_range_succ] at h0
      have hqn : q.coeff ((n - 1) + 1) = 1 := by
        rw [show (n - 1) + 1 = n by omega, ← hdq]
        exact hq.coeff_natDegree
      rw [hqn, map_one, one_mul] at h0
      simpa [show (n - 1) + 1 = n by omega] using h0
    have hcomp : p = (∑ i ∈ Finset.range (n - 1), C (q.coeff i) * (X - C c₀) ^ i) +
        C (q.coeff (n - 1)) * (X - C c₀) ^ (n - 1) + (X - C c₀) ^ n := by
      dsimp only [p]
      conv_lhs => rw [hsum]
      simp [add_comp, mul_comp, pow_comp, sum_comp]
    rw [hcomp, coeff_add, coeff_add, finsetSum_coeff]
    have hlow : ∑ i ∈ Finset.range (n - 1), (C (q.coeff i) * (X - C c₀) ^ i).coeff (n - 1) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_range] at hi
      apply coeff_eq_zero_of_natDegree_lt
      have h1 : (C (q.coeff i) * (X - C c₀) ^ i).natDegree ≤
          (C (q.coeff i)).natDegree + ((X - C c₀) ^ i).natDegree := natDegree_mul_le
      have h2 : ((X - C c₀) ^ i).natDegree = i := by
        rw [natDegree_pow, hlin_deg, mul_one]
      rw [natDegree_C, zero_add, h2] at h1
      omega
    have hmid : (C (q.coeff (n - 1)) * (X - C c₀) ^ (n - 1)).coeff (n - 1) = q.coeff (n - 1) := by
      rw [coeff_C_mul]
      have hmon' : ((X - C c₀) ^ (n - 1)).Monic := hlin_mon.pow (n - 1)
      have hdeg' : ((X - C c₀) ^ (n - 1)).natDegree = n - 1 := by
        rw [natDegree_pow, hlin_deg, mul_one]
      have hlead' : ((X - C c₀) ^ (n - 1)).coeff (n - 1) = 1 := by
        simpa [hdeg'] using hmon'.coeff_natDegree
      rw [hlead', mul_one]
    have htop : ((X - C c₀) ^ n).coeff (n - 1) = -(n : ℂ) * c₀ :=
      coeff_X_sub_C_pow_pred c₀ n (by omega)
    rw [hlow, hmid, htop, zero_add]
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [c₀]
    field_simp [hn_ne]
    ring
  have hderiv : p.derivative = q.derivative.comp (X - C c₀) := by
    dsimp only [p]
    rw [derivative_comp, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
  have hcrit_iff : ∀ x : ℂ, p.derivative.IsRoot x ↔ q.derivative.IsRoot (x - c₀) := by
    intro x
    simp [IsRoot, hderiv, eval_comp]
  have heval : ∀ x : ℂ, p.eval x = q.eval (x - c₀) := by
    intro x
    simp [p, eval_comp]
  have hp_unit : ∀ x : ℂ, p.derivative.IsRoot x → ‖p.eval x‖ = 1 := by
    intro x hx
    rw [heval]
    exact hunit (x - c₀) ((hcrit_iff x).mp hx)
  have hp_multi : ∃ x y : ℂ, p.derivative.IsRoot x ∧ p.derivative.IsRoot y ∧
      p.eval x ≠ p.eval y := by
    obtain ⟨x, y, hx, hy, hne⟩ := hmulti
    refine ⟨x + c₀, y + c₀, ?_, ?_, ?_⟩
    · rw [hcrit_iff]; simpa using hx
    · rw [hcrit_iff]; simpa using hy
    · rw [heval, heval]; simpa using hne
  have hp_len : Erdos114.lemniscateLength p = Erdos114.lemniscateLength q := by
    have hset : Erdos114.lemniscate p =
        (IsometryEquiv.addRight (-c₀)) ⁻¹' Erdos114.lemniscate q := by
      ext z
      change ‖p.eval z‖ = 1 ↔ ‖q.eval (z + (-c₀))‖ = 1
      rw [heval, sub_eq_add_neg]
    rw [Erdos114.lemniscateLength, Erdos114.lemniscateLength, hset,
      IsometryEquiv.hausdorffMeasure_preimage]
  exact ⟨p, hp_mon, hp_deg, hp_center, hp_unit, hp_multi, hp_len⟩

private lemma exists_max_crit_diam {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]}
    (hp : p.Monic) (hdp : p.natDegree = n)
    (hunit : ∀ x : ℂ, p.derivative.IsRoot x → ‖p.eval x‖ = 1)
    (hmulti : ∃ x y : ℂ, p.derivative.IsRoot x ∧ p.derivative.IsRoot y ∧ p.eval x ≠ p.eval y) :
    ∃ x₁ x₂ : ℂ, p.derivative.IsRoot x₁ ∧ p.derivative.IsRoot x₂ ∧
      0 < ‖p.eval x₁ - p.eval x₂‖ / 2 ∧
      ‖p.eval x₁ - p.eval x₂‖ / 2 ≤ 1 ∧
      ∀ x y : ℂ, p.derivative.IsRoot x → p.derivative.IsRoot y →
        ‖p.eval x - p.eval y‖ ≤ ‖p.eval x₁ - p.eval x₂‖ := by
  classical
  have hdne : p.derivative ≠ 0 := derivative_ne_zero_of_monic_pos hp (hdp ▸ hn)
  let S : Finset ℂ := p.derivative.roots.toFinset
  have hmemS : ∀ x : ℂ, x ∈ S ↔ p.derivative.IsRoot x := by
    intro x
    simp [S, Multiset.mem_toFinset, Polynomial.mem_roots hdne]
  obtain ⟨x₀, y₀, hx₀, hy₀, hne₀⟩ := hmulti
  have hne : (S ×ˢ S).Nonempty := ⟨(x₀, y₀), Finset.mem_product.mpr ⟨(hmemS x₀).mpr hx₀, (hmemS y₀).mpr hy₀⟩⟩
  obtain ⟨⟨x₁, x₂⟩, hmem, hmax⟩ :=
    Finset.exists_max_image (S ×ˢ S) (fun z : ℂ × ℂ => ‖p.eval z.1 - p.eval z.2‖) hne
  have hx₁ : p.derivative.IsRoot x₁ := (hmemS x₁).mp (Finset.mem_product.mp hmem).1
  have hx₂ : p.derivative.IsRoot x₂ := (hmemS x₂).mp (Finset.mem_product.mp hmem).2
  have hle_all : ∀ x y : ℂ, p.derivative.IsRoot x → p.derivative.IsRoot y →
      ‖p.eval x - p.eval y‖ ≤ ‖p.eval x₁ - p.eval x₂‖ := by
    intro x y hx hy
    exact hmax (x, y) (Finset.mem_product.mpr ⟨(hmemS x).mpr hx, (hmemS y).mpr hy⟩)
  have hpos : 0 < ‖p.eval x₁ - p.eval x₂‖ / 2 := by
    have h0 : 0 < ‖p.eval x₀ - p.eval y₀‖ := norm_sub_pos_iff.mpr hne₀
    have h1 : ‖p.eval x₀ - p.eval y₀‖ ≤ ‖p.eval x₁ - p.eval x₂‖ := hle_all x₀ y₀ hx₀ hy₀
    linarith
  have hle1 : ‖p.eval x₁ - p.eval x₂‖ / 2 ≤ 1 := by
    have htri : ‖p.eval x₁ - p.eval x₂‖ ≤ ‖p.eval x₁‖ + ‖p.eval x₂‖ := norm_sub_le _ _
    rw [hunit x₁ hx₁, hunit x₂ hx₂] at htri
    linarith
  exact ⟨x₁, x₂, hx₁, hx₂, hpos, hle1, hle_all⟩

private lemma lemniscateLength_rotate_source_target (p : ℂ[X]) (α β : ℝ) :
    Erdos114.lemniscateLength
      (C (Complex.exp (-(β : ℂ) * Complex.I)) * p.comp (C (Complex.exp ((α : ℂ) * Complex.I)) * X)) =
      Erdos114.lemniscateLength p := by
  let u : ℂ := Complex.exp ((α : ℂ) * Complex.I)
  have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I α
  let rot : ℂ ≃ᵢ ℂ :=
    { toEquiv := Equiv.mulLeft₀ u (norm_ne_zero_iff.mp (by rw [hu]; norm_num))
      isometry_toFun := Isometry.of_dist_eq fun x y => by
        change dist (u * x) (u * y) = dist x y
        rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, hu, one_mul] }
  have hset : Erdos114.lemniscate
      (C (Complex.exp (-(β : ℂ) * Complex.I)) * p.comp (C u * X)) =
      rot ⁻¹' Erdos114.lemniscate p := by
    ext z
    change ‖(C (Complex.exp (-(β : ℂ) * Complex.I)) * p.comp (C u * X)).eval z‖ = 1 ↔
      ‖p.eval (u * z)‖ = 1
    simp only [eval_mul, eval_C, eval_comp, eval_X, norm_mul,
      show -(β : ℂ) * Complex.I = ((-β : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [Erdos114.lemniscateLength, Erdos114.lemniscateLength, hset, rot.hausdorffMeasure_preimage]

/-- Every centered monic cubic with two distinct unit-circle critical values has the exact same
lemniscate length as the explicit 1-parameter cubic `X^3 - 3 a(γ)^2 X + cos γ` for some `γ ∈ (0, π/2]`. -/
private lemma cubic_one_param_reduction {p : ℂ[X]} (hp : p.Monic) (hdp : p.natDegree = 3)
    (hcp : p.coeff 2 = 0)
    (hunit : ∀ x : ℂ, p.derivative.IsRoot x → ‖p.eval x‖ = 1)
    (hmulti : ∃ x y : ℂ, p.derivative.IsRoot x ∧ p.derivative.IsRoot y ∧ p.eval x ≠ p.eval y) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ Real.pi / 2 ∧
      Erdos114.lemniscateLength p =
        Erdos114.lemniscateLength
          (X ^ 3 - C (3 * ((((Real.sin γ / 2) ^ ((1 : ℝ) / 3) : ℝ) : ℂ) *
            Complex.exp ((Real.pi / 6 : ℂ) * Complex.I)) ^ 2) * X + C (Real.cos γ : ℂ)) := by
  -- Express `p = X^3 + C c₁ * X + C c₀`
  set c₁ : ℂ := p.coeff 1
  set c₀ : ℂ := p.coeff 0
  have hp_eq : p = X ^ 3 + C c₁ * X + C c₀ := by
    have hsum := p.as_sum_range_C_mul_X_pow
    rw [hdp] at hsum
    have hlead : p.coeff 3 = 1 := by simpa [hdp] using hp.coeff_natDegree
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one,
      hcp, map_zero, zero_mul, add_zero, hlead, map_one, one_mul] at hsum
    dsimp only [c₁, c₀]; linear_combination hsum
  have hp'_eq : p.derivative = C (3 : ℂ) * X ^ 2 + C c₁ := by
    rw [hp_eq]
    simp [derivative_add, derivative_mul, derivative_pow, derivative_X, derivative_C]
  -- Find a root `a₀` of `X^2 = -c₁ / 3`
  have hex_a : ∃ a₀ : ℂ, a₀ ^ 2 = -c₁ / 3 := by
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_root (X ^ 2 - C (-c₁ / 3) : ℂ[X]) (by
      rw [Polynomial.degree_X_pow_sub_C (by norm_num : 0 < 2)]; decide)
    exact ⟨w, by simpa [Polynomial.IsRoot, sub_eq_zero] using hw⟩
  obtain ⟨a₀, ha₀_sq⟩ := hex_a
  have hcrit_pos : p.derivative.IsRoot a₀ := by
    simp only [Polynomial.IsRoot, hp'_eq, eval_add, eval_mul, eval_C, eval_pow, eval_X, ha₀_sq]
    ring
  have hcrit_neg : p.derivative.IsRoot (-a₀) := by
    simp only [Polynomial.IsRoot, hp'_eq, eval_add, eval_mul, eval_C, eval_pow, eval_X, neg_sq, ha₀_sq]
    ring
  have hc₁_eq : c₁ = -3 * a₀ ^ 2 := by linear_combination 3 * ha₀_sq
  have hval_pos : p.eval a₀ = c₀ - 2 * a₀ ^ 3 := by
    rw [hp_eq, hc₁_eq]; simp; ring
  have hval_neg : p.eval (-a₀) = c₀ + 2 * a₀ ^ 3 := by
    rw [hp_eq, hc₁_eq]; simp; ring
  have ha₀_ne : a₀ ≠ 0 := by
    intro h0; subst h0
    obtain ⟨x, y, hx, hy, hne⟩ := hmulti
    have hroot0 : ∀ z : ℂ, p.derivative.IsRoot z → z = 0 := by
      intro z hz
      simp only [Polynomial.IsRoot, hp'_eq, hc₁_eq, zero_pow (by norm_num : 2 ≠ 0), mul_zero,
        map_zero, add_zero, eval_mul, eval_C, eval_pow, eval_X] at hz
      have hz2 : z ^ 2 = 0 := (mul_eq_zero.mp hz).resolve_left (by norm_num)
      exact sq_eq_zero_iff.mp hz2
    rw [hroot0 x hx, hroot0 y hy] at hne
    exact hne rfl
  set v₁ : ℂ := p.eval a₀
  set v₂ : ℂ := p.eval (-a₀)
  have hv₁ : ‖v₁‖ = 1 := hunit a₀ hcrit_pos
  have hv₂ : ‖v₂‖ = 1 := hunit (-a₀) hcrit_neg
  have hv12 : v₁ ≠ v₂ := by
    intro heq
    have h4 : 4 * a₀ ^ 3 = 0 := by
      have : v₂ - v₁ = 4 * a₀ ^ 3 := by rw [hval_pos, hval_neg]; ring
      rw [heq, sub_self] at this; exact this.symm
    have ha3 : a₀ ^ 3 = 0 := (mul_eq_zero.mp h4).resolve_left (by norm_num)
    exact pow_ne_zero 3 ha₀_ne ha3
  -- Rotate target so `v₁, v₂` become `e^{-iγ}, e^{iγ}` with `γ ∈ (0, π/2]`
  have hv₁_ne : v₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [hv₁]; norm_num)
  have hv₂_ne : v₂ ≠ 0 := norm_ne_zero_iff.mp (by rw [hv₂]; norm_num)
  set w : ℂ := v₂ / v₁
  have hw_norm : ‖w‖ = 1 := by dsimp only [w]; rw [norm_div, hv₂, hv₁, div_one]
  have hw_ne1 : w ≠ 1 := fun h1 => hv12 ((div_eq_one_iff_eq hv₁_ne).mp h1).symm
  have hw_exp : Complex.exp ((w.arg : ℂ) * Complex.I) = w := by
    simpa [hw_norm] using Complex.norm_mul_exp_arg_mul_I w
  have hw_arg_ne : w.arg ≠ 0 := by
    intro h0; apply hw_ne1
    rw [← hw_exp, h0, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  set φ₀ : ℝ := w.arg / 2
  have hφ₀_ne : φ₀ ≠ 0 := div_ne_zero hw_arg_ne two_ne_zero
  have hφ₀_abs_pos : 0 < |φ₀| := abs_pos.mpr hφ₀_ne
  have hφ₀_abs_le : |φ₀| ≤ Real.pi / 2 := by
    dsimp only [φ₀]
    rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
    have := Complex.abs_arg_le_pi w
    linarith
  set γ : ℝ := |φ₀|
  set β : ℝ := v₁.arg + φ₀
  have hv₁_exp : Complex.exp ((v₁.arg : ℂ) * Complex.I) = v₁ := by
    simpa [hv₁] using Complex.norm_mul_exp_arg_mul_I v₁
  have hv₁_rot : Complex.exp (-(β : ℂ) * Complex.I) * v₁ = Complex.exp (-(φ₀ : ℂ) * Complex.I) := by
    rw [← hv₁_exp, ← Complex.exp_add]; congr 1; dsimp only [β]; push_cast; ring
  have hv₂_rot : Complex.exp (-(β : ℂ) * Complex.I) * v₂ = Complex.exp ((φ₀ : ℂ) * Complex.I) := by
    have hv₂_eq : v₂ = v₁ * w := by dsimp only [w]; field_simp [hv₁_ne]
    rw [hv₂_eq, ← hv₁_exp, ← hw_exp, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; dsimp only [β, φ₀]; push_cast; ring
  have hc₀_rot : Complex.exp (-(β : ℂ) * Complex.I) * c₀ = (Real.cos γ : ℂ) := by
    have hc₀_mid : c₀ = (v₁ + v₂) / 2 := by rw [hval_pos, hval_neg]; ring
    rw [hc₀_mid, show Complex.exp (-(β : ℂ) * Complex.I) * ((v₁ + v₂) / 2) =
      (Complex.exp (-(β : ℂ) * Complex.I) * v₁ + Complex.exp (-(β : ℂ) * Complex.I) * v₂) / 2 by ring,
      hv₁_rot, hv₂_rot]
    have hcos_eq : (Complex.exp (-(φ₀ : ℂ) * Complex.I) + Complex.exp ((φ₀ : ℂ) * Complex.I)) / 2 =
        (Real.cos φ₀ : ℂ) := by
      rw [show -(φ₀ : ℂ) * Complex.I = ((-φ₀ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [hcos_eq]; dsimp only [γ]; rw [Real.cos_abs]
  have ha_rot : Complex.exp (-(β : ℂ) * Complex.I) * (2 * a₀ ^ 3) =
      ((Real.sin φ₀ : ℝ) : ℂ) * Complex.I := by
    have hdiff : 2 * a₀ ^ 3 = (v₂ - v₁) / 2 := by rw [hval_pos, hval_neg]; ring
    rw [hdiff, show Complex.exp (-(β : ℂ) * Complex.I) * ((v₂ - v₁) / 2) =
      (Complex.exp (-(β : ℂ) * Complex.I) * v₂ - Complex.exp (-(β : ℂ) * Complex.I) * v₁) / 2 by ring,
      hv₁_rot, hv₂_rot,
      show -(φ₀ : ℂ) * Complex.I = ((-φ₀ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  -- Define canonical `a_γ` with `a_γ ^ 3 = (I / 2) * sin γ`, and match `a_rot ^ 6 = a_γ ^ 6`!
  set aγ : ℂ := (((Real.sin γ / 2) ^ ((1 : ℝ) / 3) : ℝ) : ℂ) * Complex.exp ((Real.pi / 6 : ℂ) * Complex.I)
  have hsinγ_pos : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hφ₀_abs_pos (by linarith [Real.pi_pos])
  have haγ_cubed : aγ ^ 3 = ((Real.sin γ / 2 : ℝ) : ℂ) * Complex.I := by
    dsimp only [aγ]
    rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
    have hr3 : ((Real.sin γ / 2) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = Real.sin γ / 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hexp_i : Complex.exp (((3 : ℕ) : ℂ) * ((Real.pi / 6 : ℂ) * Complex.I)) = Complex.I := by
      have : ((3 : ℕ) : ℂ) * ((Real.pi / 6 : ℂ) * Complex.I) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
    rw [hr3, hexp_i]
  set a₁ : ℂ := Complex.exp (-(β / 3 : ℂ) * Complex.I) * a₀
  have ha₁_cubed : a₁ ^ 3 = ((Real.sin φ₀ / 2 : ℝ) : ℂ) * Complex.I := by
    dsimp only [a₁]
    rw [mul_pow, ← Complex.exp_nat_mul]
    have h3 : ((3 : ℕ) : ℂ) * (-(β / 3 : ℂ) * Complex.I) = -(β : ℂ) * Complex.I := by push_cast; ring
    rw [h3]
    have h2 : 2 * (Complex.exp (-(β : ℂ) * Complex.I) * a₀ ^ 3) = ((Real.sin φ₀ : ℝ) : ℂ) * Complex.I := by
      linear_combination ha_rot
    rw [Complex.ofReal_div, Complex.ofReal_ofNat]; linear_combination h2 / 2
  have hsin_sq : Real.sin φ₀ ^ 2 = Real.sin γ ^ 2 := by
    dsimp only [γ]; rcases le_or_gt 0 φ₀ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, Real.sin_neg, neg_sq]
  have ha₁_sq_cube : (a₁ ^ 2) ^ 3 = (aγ ^ 2) ^ 3 := by
    have hL : (a₁ ^ 2) ^ 3 = (a₁ ^ 3) ^ 2 := by ring
    have hR : (aγ ^ 2) ^ 3 = (aγ ^ 3) ^ 2 := by ring
    rw [hL, hR, ha₁_cubed, haγ_cubed, mul_pow, mul_pow, Complex.I_sq,
      ← Complex.ofReal_pow, ← Complex.ofReal_pow, div_pow, div_pow, hsin_sq]
  have haγ_ne : aγ ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num : 3 ≠ 0)] at haγ_cubed
    have him := congrArg Complex.im haγ_cubed
    simp only [Complex.zero_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero] at him
    linarith
  -- Hence `a₁^2 / aγ^2` is a cube root of unity `e^{i δ}` with `e^{3 i δ} = 1`!
  set ω : ℂ := a₁ ^ 2 / aγ ^ 2
  have hω3 : ω ^ 3 = 1 := by
    dsimp only [ω]; rw [div_pow, ha₁_sq_cube, div_self (pow_ne_zero 3 (pow_ne_zero 2 haγ_ne))]
  have hω_norm : ‖ω‖ = 1 := by
    have h1 : ‖ω‖ ^ 3 = 1 := by rw [← norm_pow, hω3, norm_one]
    nlinarith [norm_nonneg ω, sq_nonneg (‖ω‖ - 1)]
  set δ : ℝ := ω.arg
  have hω_exp : Complex.exp ((δ : ℂ) * Complex.I) = ω := by
    simpa [hω_norm] using Complex.norm_mul_exp_arg_mul_I ω
  have h3δ : Complex.exp (((3 * δ : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [← hω3, ← hω_exp, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  -- Choose `α = β / 3 - δ` so `exp(3 α I) = exp(β I)` and `exp(α I) * a₁^2 = ...`!
  refine ⟨γ, hφ₀_abs_pos, hφ₀_abs_le, ?_⟩
  have hlen := lemniscateLength_rotate_source_target p (β / 3 - δ) β
  rw [← hlen]
  congr 1
  apply Polynomial.funext; intro z
  simp only [eval_mul, eval_C, eval_comp, eval_X, eval_add, eval_sub, eval_pow, hp_eq, hc₁_eq]
  have hα3 : Complex.exp (-(β : ℂ) * Complex.I) * Complex.exp (((β / 3 - δ : ℝ) : ℂ) * Complex.I) ^ 3 = 1 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    have hrew : -(β : ℂ) * Complex.I + ((3 : ℕ) : ℂ) * (((β / 3 - δ : ℝ) : ℂ) * Complex.I) =
        -(((3 * δ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [hrew, Complex.exp_neg, h3δ, inv_one]
  have hlin : Complex.exp (-(β : ℂ) * Complex.I) * (-(3 : ℂ) * a₀ ^ 2 * Complex.exp (((β / 3 - δ : ℝ) : ℂ) * Complex.I)) =
      -(3 : ℂ) * aγ ^ 2 := by
    have h1 : Complex.exp (-(β : ℂ) * Complex.I) * Complex.exp (((β / 3 - δ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-(β / 3 : ℂ) * Complex.I) ^ 2 * ω⁻¹ := by
      rw [← hω_exp, ← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    have h2 : Complex.exp (-(β / 3 : ℂ) * Complex.I) ^ 2 * a₀ ^ 2 = a₁ ^ 2 := by
      dsimp only [a₁]; rw [mul_pow]
    have ha₁_ne : a₁ ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) ha₀_ne
    have h3 : a₁ ^ 2 * ω⁻¹ = aγ ^ 2 := by
      dsimp only [ω]; field_simp [haγ_ne, ha₁_ne]
    calc Complex.exp (-(β : ℂ) * Complex.I) * (-(3 : ℂ) * a₀ ^ 2 * Complex.exp (((β / 3 - δ : ℝ) : ℂ) * Complex.I))
        = -(3 : ℂ) * ((Complex.exp (-(β : ℂ) * Complex.I) * Complex.exp (((β / 3 - δ : ℝ) : ℂ) * Complex.I)) * a₀ ^ 2) := by ring
      _ = -(3 : ℂ) * ((Complex.exp (-(β / 3 : ℂ) * Complex.I) ^ 2 * a₀ ^ 2) * ω⁻¹) := by rw [h1]; ring
      _ = -(3 : ℂ) * aγ ^ 2 := by rw [h2, h3]
  have hcube : Complex.exp (-(β : ℂ) * Complex.I) * ((Complex.exp (((β / 3 - δ : ℝ) : ℂ) * Complex.I) * z) ^ 3) = z ^ 3 := by
    rw [mul_pow, ← mul_assoc, hα3, one_mul]
  calc Complex.exp (-(β : ℂ) * Complex.I) *
        ((Complex.exp (((β / 3 - δ : ℝ) : ℂ) * Complex.I) * z) ^ 3 +
          -(3 : ℂ) * a₀ ^ 2 * (Complex.exp (((β / 3 - δ : ℝ) : ℂ) * Complex.I) * z) + c₀)
      = Complex.exp (-(β : ℂ) * Complex.I) * ((Complex.exp (((β / 3 - δ : ℝ) : ℂ) * Complex.I) * z) ^ 3) +
        (Complex.exp (-(β : ℂ) * Complex.I) * (-(3 : ℂ) * a₀ ^ 2 * Complex.exp (((β / 3 - δ : ℝ) : ℂ) * Complex.I))) * z +
        Complex.exp (-(β : ℂ) * Complex.I) * c₀ := by ring
    _ = z ^ 3 - 3 * aγ ^ 2 * z + (Real.cos γ : ℂ) := by rw [hcube, hlin, hc₀_rot]; ring

end CenteringAndCubicNormalization

/-- Degrees `9 ≤ n ≤ 27`: centered monic polynomials with unit-circle critical values and positive
critical-value diameter `2 δ` satisfy `ℓ(∂E₁(p)) ≤ ℓ(∂E₁(X^n - 1))` (Zhang, Sections 8–9). -/
def H1 : Prop :=
  ∀ n : ℕ, 9 ≤ n → n ≤ 27 →
    ∀ p : ℂ[X], p.Monic → p.natDegree = n → p.coeff (n - 1) = 0 →
      (∀ x : ℂ, p.derivative.IsRoot x → ‖p.eval x‖ = 1) →
      ∀ x₁ x₂ : ℂ, p.derivative.IsRoot x₁ → p.derivative.IsRoot x₂ →
        0 < ‖p.eval x₁ - p.eval x₂‖ / 2 → ‖p.eval x₁ - p.eval x₂‖ / 2 ≤ 1 →
        (∀ x y : ℂ, p.derivative.IsRoot x → p.derivative.IsRoot y →
          ‖p.eval x - p.eval y‖ ≤ ‖p.eval x₁ - p.eval x₂‖) →
        Erdos114.lemniscateLength p ≤ Erdos114.lemniscateLength (X ^ n - 1)

/-- Degrees `5 ≤ n ≤ 8`: centered monic polynomials with unit-circle critical values and positive
critical-value diameter `2 δ` satisfy `ℓ(∂E₁(p)) ≤ ℓ(∂E₁(X^n - 1))` (Zhang, Sections 10–13). -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 8 →
    ∀ p : ℂ[X], p.Monic → p.natDegree = n → p.coeff (n - 1) = 0 →
      (∀ x : ℂ, p.derivative.IsRoot x → ‖p.eval x‖ = 1) →
      ∀ x₁ x₂ : ℂ, p.derivative.IsRoot x₁ → p.derivative.IsRoot x₂ →
        0 < ‖p.eval x₁ - p.eval x₂‖ / 2 → ‖p.eval x₁ - p.eval x₂‖ / 2 ≤ 1 →
        (∀ x y : ℂ, p.derivative.IsRoot x → p.derivative.IsRoot y →
          ‖p.eval x - p.eval y‖ ≤ ‖p.eval x₁ - p.eval x₂‖) →
        Erdos114.lemniscateLength p ≤ Erdos114.lemniscateLength (X ^ n - 1)

/-- Degree `n = 4`: centered monic quartics with unit-circle critical values and positive
critical-value diameter `2 δ` satisfy `ℓ(∂E₁(p)) ≤ ℓ(∂E₁(X^4 - 1))` (Zhang, Section 14). -/
def H3 : Prop :=
  ∀ p : ℂ[X], p.Monic → p.natDegree = 4 → p.coeff 3 = 0 →
    (∀ x : ℂ, p.derivative.IsRoot x → ‖p.eval x‖ = 1) →
    ∀ x₁ x₂ : ℂ, p.derivative.IsRoot x₁ → p.derivative.IsRoot x₂ →
      0 < ‖p.eval x₁ - p.eval x₂‖ / 2 → ‖p.eval x₁ - p.eval x₂‖ / 2 ≤ 1 →
      (∀ x y : ℂ, p.derivative.IsRoot x → p.derivative.IsRoot y →
        ‖p.eval x - p.eval y‖ ≤ ‖p.eval x₁ - p.eval x₂‖) →
      Erdos114.lemniscateLength p ≤ Erdos114.lemniscateLength (X ^ 4 - 1)

/-- Degree `n = 3`: the 1-parameter cubic family `p_γ(z) = z^3 - 3 a(γ)^2 z + cos γ` with
`γ ∈ (0, π / 2]` satisfies `ℓ(∂E₁(p_γ)) ≤ ℓ(∂E₁(X^3 - 1))` (Dahlke 2026). -/
def H4 : Prop :=
  ∀ γ : ℝ, 0 < γ → γ ≤ Real.pi / 2 →
    Erdos114.lemniscateLength
      (X ^ 3 - C (3 * ((((Real.sin γ / 2) ^ ((1 : ℝ) / 3) : ℝ) : ℂ) *
        Complex.exp ((Real.pi / 6 : ℂ) * Complex.I)) ^ 2) * X + C (Real.cos γ : ℂ)) ≤
      Erdos114.lemniscateLength (X ^ 3 - 1)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos114_erdos_114_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 n hn3 hn27 q hq hdq hunit hmulti
  obtain ⟨p, hp, hdp, hcp, hp_unit, hp_multi, hplen⟩ :=
    center_poly_props (by omega : 2 ≤ n) hq hdq hunit hmulti
  rw [← hplen]
  by_cases h9 : 9 ≤ n
  · obtain ⟨x₁, x₂, hx₁, hx₂, hδ0, hδ1, hdiam⟩ :=
      exists_max_crit_diam (by omega : 1 ≤ n) hp hdp hp_unit hp_multi
    exact h1 n h9 hn27 p hp hdp hcp hp_unit x₁ x₂ hx₁ hx₂ hδ0 hδ1 hdiam
  · by_cases h5 : 5 ≤ n
    · obtain ⟨x₁, x₂, hx₁, hx₂, hδ0, hδ1, hdiam⟩ :=
        exists_max_crit_diam (by omega : 1 ≤ n) hp hdp hp_unit hp_multi
      exact h2 n h5 (by omega) p hp hdp hcp hp_unit x₁ x₂ hx₁ hx₂ hδ0 hδ1 hdiam
    · by_cases h4eq : n = 4
      · subst h4eq
        obtain ⟨x₁, x₂, hx₁, hx₂, hδ0, hδ1, hdiam⟩ :=
          exists_max_crit_diam (by omega : 1 ≤ 4) hp hdp hp_unit hp_multi
        exact h3 p hp hdp hcp hp_unit x₁ x₂ hx₁ hx₂ hδ0 hδ1 hdiam
      · have h3eq : n = 3 := by omega
        subst h3eq
        obtain ⟨γ, hγ0, hγpi, heq⟩ := cubic_one_param_reduction hp hdp hcp hp_unit hp_multi
        rw [heq]
        exact h4 γ hγ0 hγpi

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2
