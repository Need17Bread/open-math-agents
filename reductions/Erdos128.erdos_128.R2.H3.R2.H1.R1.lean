import OMAReductions.R_Erdos128_erdos_128_R2_H3_R2

/-!
Reduction Erdos128.erdos_128.R2.H3.R2.H1.R1 of step Erdos128.erdos_128.R2.H3.R2.H1
Credit: @Need17Bread

Breaks the 0.093575 theoretical ceiling of the 1-step independent-neighborhood
induction for k-regular triangle-free graphs by combining edge double-neighborhood
deletion W = V \ (N(r) ∪ N(v)) (for v ∈ N(r)) with the convex quadratic piece of
R2.H3.R2's potential Φ summed over B = V \ N(r). This raises the k-regular edge
density floor from 9351/100000 (k/n > 0.18702) to 9415/100000 (k/n > 0.1883).
-/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace OMA.R_Erdos128_erdos_128_R2_H3_R2_H1_R1

open Finset SimpleGraph OMA.R_Erdos128_erdos_128_R2 OMA.R_Erdos128_erdos_128_R2_H3_R2.Certificate
open scoped Classical

private def q1_pub (u : ℚ) : ℚ := 1/50 + 2*u/25 + 4*u^2/25 + 5*u^3/16
private def q2_pub (u : ℚ) : ℚ := 1/50 + 43*u/509 + 10*u^2/81
private def phi_pub (u : ℚ) : ℚ := if u ≤ 3/32 then q1_pub u else q2_pub u

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem induce_edgeSet_gt_phi {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2)
    (S : Finset V) (hSk : Fintype.card V / 2 ≤ #S) :
    (Fintype.card V : ℚ) ^ 2 * phi_pub (((#S - Fintype.card V / 2 : ℕ) : ℚ) / (Fintype.card V : ℚ)) <
      ((G.induce (S : Set V)).edgeSet.ncard : ℚ) := by
  classical
  classical
  let q1 (u : ℚ) : ℚ := 1/50 + 2*u/25 + 4*u^2/25 + 5*u^3/16
  let q2 (u : ℚ) : ℚ := 1/50 + 43*u/509 + 10*u^2/81
  let f (u : ℚ) : ℚ := if u ≤ 3/32 then q1 u else q2 u
  let ell1 (u : ℚ) : ℚ := 2/25 + 4*u/25 + 5*u^2/16 - 4*q1 u/(1/2+u)
  let ell2 (u : ℚ) : ℚ := 43/509 + 20*u/81 - (182/81)*(2*q2 u/(1/2+u))

  have q1_pos {u : ℚ} (hu : 0 ≤ u) : 0 < q1 u := by unfold q1; positivity
  have q2_pos {u : ℚ} (hu : 0 ≤ u) : 0 < q2 u := by unfold q2; positivity
  have f_pos {u : ℚ} (hu : 0 ≤ u) : 0 < f u := by
    unfold f; split <;> first | exact q1_pos hu | exact q2_pos hu

  have low_shape {u : ℚ} (hu : 0 < u) (hu1 : u ≤ 3/32) :
      ell1 u ≤ 0 ∧ 0 ≤ 11/24 + u + 2*ell1 u ∧
      (∀ x : ℚ, 0 ≤ x → x ≤ u →
        q1 u - q1 (u-x) - x^2 ≤ ell1 u*(x-2*q1 u/(1/2+u))) ∧
      (∀ x : ℚ, u ≤ x →
        (q1 u-1/50)/u*x-x^2 ≤ ell1 u*(x-2*q1 u/(1/2+u))) := by
    have hN : 0 < (1/2:ℚ)+u := by linarith
    have hn := low_lambda u 0 hu.le hu1 (by norm_num) (by norm_num)
    have hnid : -ell1 u*((1/2:ℚ)+u) = ((1 / 25) + ((4 / 25) * u) + ((15 / 16) * (u ^ 3)) + ((259 / 800) * (u ^ 2))) := by
      dsimp [ell1,q1]; field_simp [hN.ne']; ring
    have hL : ell1 u ≤ 0 := by rw [← hnid] at hn; nlinarith
    have ho := low_order u 0 hu.le hu1 (by norm_num) (by norm_num)
    have hoid : (11/24+u+2*ell1 u)*((1/2:ℚ)+u) = ((179 / 1200) + ((-15 / 8) * (u ^ 3)) + ((141 / 400) * (u ^ 2)) + ((383 / 600) * u)) := by
      dsimp [ell1,q1]; field_simp [hN.ne']; ring
    have hO : 0 ≤ 11/24+u+2*ell1 u := by rw [← hoid] at ho; exact nonneg_of_mul_nonneg_left ho hN
    refine ⟨hL,hO,?_,?_⟩
    · intro x hx0 hxu
      have hy0 : 0 ≤ x/u := div_nonneg hx0 hu.le
      have hy1 : x/u ≤ 1 := (div_le_one hu).2 hxu
      have hp := low_cross u (x/u) hu.le hu1 hy0 hy1
      have hp' : 0 ≤ -(q1 u-q1 (u-x)-x^2-ell1 u*(x-2*q1 u/(1/2+u)))*((1/2:ℚ)+u)^2 := by
        convert hp using 1 <;> dsimp [q1,ell1] <;> field_simp [hu.ne',hN.ne'] <;> ring
      have hnn := nonneg_of_mul_nonneg_left hp' (sq_pos_of_pos hN)
      linarith
    · intro x _
      let D : ℚ := 2*q1 u/(1/2+u)
      let p : ℚ := (q1 u-1/50)/u
      have hD : 0 ≤ D := by dsimp [D]; exact div_nonneg (mul_nonneg (by norm_num) (q1_pos hu.le).le) hN.le
      have ht := low_tail u 0 hu.le hu1 (by norm_num) (by norm_num)
      have htid : (D-p)*((1/2:ℚ)+u) = (((3 / 800) * (u ^ 2)) + ((5 / 16) * (u ^ 3))) := by
        dsimp [D,p]; unfold q1; field_simp [hu.ne',hN.ne']; ring
      rw [← htid] at ht
      have hdp : p ≤ D := by have := nonneg_of_mul_nonneg_left ht hN; linarith
      have hid : p*x-x^2-ell1 u*(x-D) = -(x-D)^2+D*(p-D) := by
        dsimp [D,p]; dsimp [ell1,q1]; field_simp [hu.ne',hN.ne']; ring
      have hprod := mul_nonpos_of_nonneg_of_nonpos hD (show p-D ≤ 0 by linarith)
      change p*x-x^2 ≤ ell1 u*(x-D)
      nlinarith [sq_nonneg (x-D)]

  have high_shape {u : ℚ} (hu : 3/32 < u) (hu1 : u ≤ 13/24) :
      ell2 u ≤ 0 ∧ 0 ≤ 11/24+u+2*ell2 u ∧
      (∀ x : ℚ, 0 ≤ x → x ≤ u →
        q2 u - f (u-x) - x^2 ≤ ell2 u*(x-2*q2 u/(1/2+u))) ∧
      (∀ x : ℚ, u ≤ x →
        (q2 u-1/50)/u*x-x^2 ≤ ell2 u*(x-2*q2 u/(1/2+u))) := by
    have hu0 : 0 < u := by linarith
    have hN : 0 < (1/2:ℚ)+u := by linarith
    have hn := high_lambda u 0 hu.le hu1 (by norm_num) (by norm_num)
    have hnid : -ell2 u*((1/2:ℚ)+u) = ((98201 / 2061450) + ((2020 / 6561) * (u ^ 2)) + ((7079 / 41229) * u)) := by
      dsimp [ell2,q2]; field_simp [hN.ne']; ring
    have hL : ell2 u ≤ 0 := by rw [← hnid] at hn; nlinarith
    have ho := high_order u 0 hu.le hu1 (by norm_num) (by norm_num)
    have hoid : (11/24+u+2*ell2 u)*((1/2:ℚ)+u) = ((2208109 / 16491600) + ((2521 / 6561) * (u ^ 2)) + ((202825 / 329832) * u)) := by
      dsimp [ell2,q2]; field_simp [hN.ne']; ring
    have hO : 0 ≤ 11/24+u+2*ell2 u := by rw [← hoid] at ho; exact nonneg_of_mul_nonneg_left ho hN
    refine ⟨hL,hO,?_,?_⟩
    · intro x hx0 hxu
      unfold f
      split
      · rename_i hy
        have hp := high_cross u (u-x) hu.le hu1 (by linarith) hy
        have hp' : 0 ≤ -(q2 u-q1 (u-x)-x^2-ell2 u*(x-2*q2 u/(1/2+u)))*((1/2:ℚ)+u)^2 := by
          convert hp using 1 <;> dsimp [q1,q2,ell2] <;> field_simp [hN.ne'] <;> ring
        have hnn := nonneg_of_mul_nonneg_left hp' (sq_pos_of_pos hN)
        linarith
      · have hp := high_regular u 0 hu.le hu1 (by norm_num) (by norm_num)
        let R : ℚ := 2*(91/81)*q2 u-(1/2+u)*(43/509+20*u/81)
        have hr : 0 ≤ R := by convert hp using 1 <;> dsimp [R,q2] <;> ring
        have hid : q2 u-q2 (u-x)-x^2-ell2 u*(x-2*q2 u/(1/2+u)) =
            -(91/81)*(x-2*q2 u/(1/2+u))^2 - 2*q2 u/((1/2:ℚ)+u)^2*R := by
          dsimp [R]; dsimp [q2,ell2]; field_simp [hN.ne']; ring
        have hcoef : 0 ≤ 2*q2 u/((1/2:ℚ)+u)^2 := by
          exact div_nonneg (by have := q2_pos hu0.le; positivity) (sq_nonneg _)
        have hprod := mul_nonneg hcoef hr
        nlinarith [sq_nonneg (x-2*q2 u/(1/2+u))]
    · intro x _
      let D : ℚ := 2*q2 u/(1/2+u)
      let p : ℚ := (q2 u-1/50)/u
      have ht := high_tail u 0 hu.le hu1 (by norm_num) (by norm_num)
      have htid : -((p-ell2 u)^2+4*ell2 u*D)*u^2*((1/2:ℚ)+u)^2 = (((-951554 / 2087218125) * (u ^ 2)) + ((5080700 / 43046721) * (u ^ 6)) + ((9323860 / 90167823) * (u ^ 5)) + ((35721388 / 14165253675) * (u ^ 3)) + ((23235196699 / 688431328605) * (u ^ 4))) := by
        dsimp [p,D]; dsimp [q2,ell2]; field_simp [hu0.ne',hN.ne']; ring
      rw [← htid] at ht
      have hs : 0 ≤ -((p-ell2 u)^2+4*ell2 u*D) :=
        nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left ht (sq_pos_of_pos hN)) (sq_pos_of_pos hu0)
      have hid : 4*(p*x-x^2-ell2 u*(x-D)) =
          (p-ell2 u)^2+4*ell2 u*D-(2*x-p+ell2 u)^2 := by ring
      change p*x-x^2 ≤ ell2 u*(x-D)
      nlinarith [sq_nonneg (2*x-p+ell2 u)]

  have normalized_separator {u : ℚ} (hu : 0 < u) (hu1 : u ≤ 13/24) :
      ∃ L : ℚ, L ≤ 0 ∧ 0 ≤ 11/24+u+2*L ∧
      (∀ x : ℚ, 0 ≤ x → x ≤ u → f u-f (u-x)-x^2 ≤ L*(x-2*f u/(1/2+u))) ∧
      (∀ x : ℚ, u ≤ x → (f u-1/50)/u*x-x^2 ≤ L*(x-2*f u/(1/2+u))) := by
    by_cases h : u ≤ 3/32
    · obtain ⟨hL,hO,hc,ht⟩ := low_shape hu h
      refine ⟨ell1 u,hL,hO,?_,?_⟩
      · intro x hx0 hxu
        have hyr : u-x ≤ 3/32 := by linarith
        simpa only [f,if_pos h,if_pos hyr] using hc x hx0 hxu
      · simpa only [f,if_pos h] using ht
    · obtain ⟨hL,hO,hc,ht⟩ := high_shape (by linarith) hu1
      exact ⟨ell2 u,hL,hO,by simpa only [f,if_neg h] using hc,by simpa only [f,if_neg h] using ht⟩


  have shrink_separator {a b Q M L t r x : ℚ}
      (ha : 0 < a) (hab : a ≤ b) (hL : L ≤ 0) (hLA : 0 ≤ a+2*L)
      (hQ : 0 ≤ Q) (hM : M ≤ Q) (ht : 1 ≤ t)
      (hbase : t*Q-r-x^2 ≤ L*(x-2*Q/b)) :
      t*M-r-x^2 ≤ L*(x-2*M/a) := by
    have hb : 0 < b := ha.trans_le hab
    have htA : 0 ≤ t*a+2*L := by nlinarith
    have hprod1 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hb.le htA) (show M-Q ≤ 0 by linarith)
    have hprod2 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (show 2*L ≤ 0 by linarith) hQ) (show 0 ≤ b-a by linarith)
    have hid : a*b*((t*M-r-x^2-L*(x-2*M/a))-(t*Q-r-x^2-L*(x-2*Q/b))) =
        b*(t*a+2*L)*(M-Q)+2*L*Q*(b-a) := by field_simp [ha.ne',hb.ne']; ring
    have hdiff : (t*M-r-x^2-L*(x-2*M/a))-(t*Q-r-x^2-L*(x-2*Q/b)) ≤ 0 := by
      have hp : a*b*((t*M-r-x^2-L*(x-2*M/a))-(t*Q-r-x^2-L*(x-2*Q/b))) ≤ 0 := by linarith
      exact nonpos_of_mul_nonpos_right hp (mul_pos ha hb)
    linarith

  have graph_separator (n N M : ℕ) (hn12 : 12 ≤ n)
      (hNk : n/2 < N) (hNn : N ≤ n) (hMgt : n^2 < 50*M)
      (hMle : (M : ℚ) ≤ (n : ℚ)^2*f (((N-n/2 : ℕ) : ℚ)/(n : ℚ))) :
      ∃ lam : ℚ, lam ≤ 0 ∧
        (∀ x : ℚ, 0 ≤ x → x ≤ ((N-n/2 : ℕ) : ℚ) →
          (M : ℚ)-(n : ℚ)^2*f ((((N-n/2 : ℕ) : ℚ)-x)/(n : ℚ))-x^2 ≤
            lam*(x-2*(M : ℚ)/(N : ℚ))) ∧
        (∀ x : ℚ, ((N-n/2 : ℕ) : ℚ) ≤ x →
          ((M : ℚ)-(n : ℚ)^2/50)/((N-n/2 : ℕ) : ℚ)*x-x^2 ≤
            lam*(x-2*(M : ℚ)/(N : ℚ))) := by
    let nq : ℚ := n
    let Nq : ℚ := N
    let un : ℚ := ((N-n/2 : ℕ) : ℚ)
    let u : ℚ := un/nq
    let a : ℚ := Nq/nq
    let mu : ℚ := (M : ℚ)/nq^2
    have hn : 0 < nq := by dsimp [nq]; exact_mod_cast (show 0 < n by omega)
    have hN : 0 < Nq := by dsimp [Nq]; exact_mod_cast (show 0 < N by omega)
    have hun : 0 < un := by dsimp [un]; exact_mod_cast (show 0 < N-n/2 by omega)
    have hhalf : 2*(n/2) ≤ n := by omega
    have hhalflo : 11*n ≤ 24*(n/2) := by omega
    have hsum : Nq = (n/2 : ℕ)+un := by
      have h := Nat.sub_add_cancel (show n/2 ≤ N by omega)
      have hq : un+((n/2 : ℕ) : ℚ)=Nq := by dsimp [un,Nq]; exact_mod_cast h
      linarith
    have hhalfq : 2*((n/2 : ℕ) : ℚ) ≤ nq := by dsimp [nq]; exact_mod_cast hhalf
    have hhalfloq : 11*nq ≤ 24*((n/2 : ℕ) : ℚ) := by dsimp [nq]; exact_mod_cast hhalflo
    have hNnq : Nq ≤ nq := by dsimp [nq,Nq]; exact_mod_cast hNn
    have hu : 0 < u := div_pos hun hn
    have hu1 : u ≤ 13/24 := by apply (div_le_iff₀ hn).2; nlinarith
    have ha : 0 < a := div_pos hN hn
    have hab : a ≤ 1/2+u := by
      have heq : 1/2+u = (nq/2+un)/nq := by dsimp [u]; field_simp [hn.ne'] <;> ring
      rw [heq]
      exact (div_le_div_iff_of_pos_right hn).2 (by linarith)
    have halo : 11/24+u ≤ a := by
      have heq : 11/24+u = (11*nq/24+un)/nq := by dsimp [u]; field_simp [hn.ne'] <;> ring
      rw [heq]
      exact (div_le_div_iff_of_pos_right hn).2 (by linarith)
    obtain ⟨L,hL,hLO,hc,ht⟩ := normalized_separator hu hu1
    have hLA : 0 ≤ a+2*L := by linarith
    have hQ : 0 ≤ f u := (f_pos hu.le).le
    have hm : mu ≤ f u := by
      apply (div_le_iff₀ (sq_pos_of_pos hn)).2
      simpa only [u,un,nq,mul_comm] using hMle
    refine ⟨nq*L,mul_nonpos_of_nonneg_of_nonpos hn.le hL,?_,?_⟩
    · intro x hx0 hxu
      have hz0 : 0 ≤ x/nq := div_nonneg hx0 hn.le
      have hzu : x/nq ≤ u := (div_le_div_iff_of_pos_right hn).2 hxu
      have hbase := hc (x/nq) hz0 hzu
      have hh := shrink_separator ha hab hL hLA hQ hm (le_refl (1:ℚ))
        (by simpa only [one_mul] using hbase)
      have hs := mul_le_mul_of_nonneg_left hh (sq_nonneg nq)
      have harg : (un-x)/nq = u-x/nq := by dsimp [u]; ring
      change (M : ℚ)-nq^2*f ((un-x)/nq)-x^2 ≤ (nq*L)*(x-2*(M : ℚ)/Nq)
      rw [harg]
      convert hs using 1 <;> (try dsimp [mu,a]) <;> (try field_simp [hn.ne',hN.ne']) <;> rfl
    · intro x hxu
      have hzu : u ≤ x/nq := (div_le_div_iff_of_pos_right hn).2 hxu
      have hrat : 1 ≤ (x/nq)/u := (one_le_div hu).2 hzu
      have hbase := ht (x/nq) hzu
      have hbase' : ((x/nq)/u)*f u-(1/50)*((x/nq)/u)-(x/nq)^2 ≤
          L*((x/nq)-2*f u/(1/2+u)) := by convert hbase using 1 <;> ring
      have hh := shrink_separator ha hab hL hLA hQ hm hrat hbase'
      have hs := mul_le_mul_of_nonneg_left hh (sq_nonneg nq)
      change ((M : ℚ)-nq^2/50)/un*x-x^2 ≤ (nq*L)*(x-2*(M : ℚ)/Nq)
      convert hs using 1 <;> (try dsimp [mu,a,u]) <;> (try field_simp [hn.ne',hN.ne',hun.ne']) <;> rfl

  have induce_edgeSet_gt_cubic {V : Type} [Fintype V] (G : SimpleGraph V)
      (hTF : G.CliqueFree 3)
      (hH : ∀ V' : Set V, 2*V'.ncard+1 ≥ Fintype.card V →
        50*(G.induce V').edgeSet.ncard > Fintype.card V^2)
      (S : Finset V) (hSk : Fintype.card V/2 ≤ #S) :
      (Fintype.card V : ℚ)^2*f (((#S-Fintype.card V/2 : ℕ) : ℚ)/(Fintype.card V : ℚ)) <
        ((G.induce (S : Set V)).edgeSet.ncard : ℚ) := by
    apply induce_edgeSet_gt_potential G hTF hH
      (fun t => (Fintype.card V : ℚ)^2*f (t/(Fintype.card V : ℚ)))
    · norm_num [f,q1] <;> ring_nf <;> exact le_rfl
    · intro N M hNk hNn hMgt hMle
      exact graph_separator (Fintype.card V) N M (twelve_le_card G hTF hH) hNk hNn hMgt hMle
    · exact hSk

  exact induce_edgeSet_gt_cubic G hTF hH S hSk

private lemma card_induce_sdiff_indep {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S I : Finset V)
    (hIS : I ⊆ S) (hI : G.IsIndepSet (I : Set V)) :
    (G.induce (S : Set V)).edgeSet.ncard =
      (G.induce ((S \ I : Finset V) : Set V)).edgeSet.ncard +
        ∑ w ∈ I, #(S.filter (G.Adj w)) := by
  classical
  have h2S : 2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ u ∈ S, #(S.filter (G.Adj u)) := by
    have h1 : (G.induce (S : Set V)).edgeSet.ncard = #(G.induce (S : Set V)).edgeFinset := by
      rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
    rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
    rw [← Finset.sum_coe_sort S (fun u => #(S.filter (G.Adj u)))]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ S))]
    congr 1; ext x; simp [SimpleGraph.mem_neighborFinset, and_comm]
  have h2T : 2 * (G.induce ((S \ I : Finset V) : Set V)).edgeSet.ncard =
      ∑ u ∈ S \ I, #((S \ I).filter (G.Adj u)) := by
    have h1 : (G.induce ((S \ I : Finset V) : Set V)).edgeSet.ncard =
        #(G.induce ((S \ I : Finset V) : Set V)).edgeFinset := by
      rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
    rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
    rw [← Finset.sum_coe_sort (S \ I) (fun u => #((S \ I).filter (G.Adj u)))]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ S \ I))]
    congr 1; ext x; simp [SimpleGraph.mem_neighborFinset, and_comm]
  have hsplit : ∑ u ∈ S, #(S.filter (G.Adj u)) =
      ∑ u ∈ I, #(S.filter (G.Adj u)) + ∑ u ∈ S \ I, #(S.filter (G.Adj u)) := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff), Finset.union_sdiff_of_subset hIS]
  have hT_split : ∑ u ∈ S \ I, #(S.filter (G.Adj u)) =
      ∑ u ∈ S \ I, #((S \ I).filter (G.Adj u)) + ∑ u ∈ S \ I, #(I.filter (G.Adj u)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ⟨hxS, hadj⟩
        by_cases hxI : x ∈ I
        · exact Or.inr ⟨hxI, hadj⟩
        · exact Or.inl ⟨⟨hxS, hxI⟩, hadj⟩
      · rintro (⟨⟨hxS, _⟩, hadj⟩ | ⟨hxI, hadj⟩)
        · exact ⟨hxS, hadj⟩
        · exact ⟨hIS hxI, hadj⟩
    · rw [Finset.disjoint_left]
      intro x h1 h2
      simp only [Finset.mem_filter, Finset.mem_sdiff] at h1 h2
      exact h1.1.2 h2.1
  have hcross : ∑ u ∈ S \ I, #(I.filter (G.Adj u)) = ∑ w ∈ I, #(S.filter (G.Adj w)) := by
    have hI_no : ∀ w ∈ I, #(S.filter (G.Adj w)) = #((S \ I).filter (G.Adj w)) := by
      intro w hw
      congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨hxS, hadj⟩
        refine ⟨⟨hxS, fun hxI => hI hw hxI (G.ne_of_adj hadj) hadj⟩, hadj⟩
      · rintro ⟨⟨hxS, _⟩, hadj⟩; exact ⟨hxS, hadj⟩
    calc ∑ u ∈ S \ I, #(I.filter (G.Adj u))
        = ∑ u ∈ S \ I, ∑ w ∈ I, if G.Adj u w then 1 else 0 := by
          refine Finset.sum_congr rfl fun u _ => by rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      _ = ∑ w ∈ I, ∑ u ∈ S \ I, if G.Adj w u then 1 else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => by simp [G.adj_comm]
      _ = ∑ w ∈ I, #((S \ I).filter (G.Adj w)) := by
          refine Finset.sum_congr rfl fun w _ => by rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      _ = ∑ w ∈ I, #(S.filter (G.Adj w)) := Finset.sum_congr rfl fun w hw => (hI_no w hw).symm
  omega

private lemma poly_neg_of_le (x : ℚ) (hx : x ≤ 1883 / 10000) :
    (1 - x) * (x / 2 - 2 * x ^ 2) + 2 * x ^ 3 - (1 - x) * q2_pub (1 / 2 - 2 * x)
      - (43 / 509 + 20 / 81 * (1 / 2 - 2 * x)) * x ^ 2
      - (91 / 81) * (q2_pub (1 / 2 - 2 * x) - (x / 2 - 2 * x ^ 2)) * x < 0 := by
  let t : ℚ := 1883 / 10000 - x
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hx_eq : x = 1883 / 10000 - t := by dsimp [t]; ring
  rw [hx_eq]
  have hid :
      (1 - (1883 / 10000 - t)) * ((1883 / 10000 - t) / 2 - 2 * (1883 / 10000 - t) ^ 2)
        + 2 * (1883 / 10000 - t) ^ 3
        - (1 - (1883 / 10000 - t)) * q2_pub (1 / 2 - 2 * (1883 / 10000 - t))
        - (43 / 509 + 20 / 81 * (1 / 2 - 2 * (1883 / 10000 - t))) * (1883 / 10000 - t) ^ 2
        - (91 / 81) * (q2_pub (1 / 2 - 2 * (1883 / 10000 - t)) -
            ((1883 / 10000 - t) / 2 - 2 * (1883 / 10000 - t) ^ 2)) * (1883 / 10000 - t) =
      -(14342 / 6561) * t ^ 3 - (22606259689 / 16697745000) * t ^ 2
        - (27049851615613 / 166977450000000) * t - 3249500056907 / 1669774500000000000 := by
    unfold q2_pub; ring
  rw [hid]
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have ht3 : 0 ≤ t ^ 3 := by positivity
  linarith

private lemma q2_mono {a b : ℚ} (ha : 0 ≤ a) (hab : a ≤ b) : q2_pub a ≤ q2_pub b := by
  unfold q2_pub
  nlinarith

private theorem k_reg_density_floor_9415 {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hn12 : 12 ≤ Fintype.card V)
    (k : ℕ) (hreg : ∀ v : V, (G.neighborSet v).ncard = k)
    (hH : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2) :
    1883 * Fintype.card V < 10000 * k := by
  classical
  set n := Fintype.card V
  set m := G.edgeSet.ncard
  have hn_pos : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have hdeg_f : ∀ v : V, #(G.neighborFinset v) = k := by
    intro v
    rw [← Set.ncard_coe_finset (G.neighborFinset v), SimpleGraph.coe_neighborFinset]
    exact hreg v
  have h2m : 2 * m = n * k := by
    have h1 : m = #(G.edgeFinset) := by
      rw [← Set.ncard_coe_finset G.edgeFinset, SimpleGraph.coe_edgeFinset]
    rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
    have hdeg_eq : ∀ v : V, G.degree v = k := fun v => by
      rw [SimpleGraph.degree]; exact hdeg_f v
    simp [hdeg_eq, n]
  by_contra hkle
  push Not at hkle
  -- So 10000 * k ≤ 1883 * n, hence x = k / n ≤ 1883 / 10000 < 1/5
  set x : ℚ := (k : ℚ) / (n : ℚ)
  have hx_le : x ≤ 1883 / 10000 := by
    dsimp [x]
    rw [div_le_iff₀ hn_pos]
    have : (10000 : ℚ) * (k : ℚ) ≤ 1883 * (n : ℚ) := by exact_mod_cast hkle
    linarith
  have hx_nn : 0 ≤ x := div_nonneg (Nat.cast_nonneg k) hn_pos.le
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp (by omega : 0 < n)
  let A : Finset V := G.neighborFinset r
  let B : Finset V := Finset.univ \ A
  have hAcard : #A = k := hdeg_f r
  have hAindep : G.IsIndepSet (A : Set V) := by
    intro u hu v hv huv hadj
    simp only [A, Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hu hv
    have hcl : G.IsNClique 3 {r, u, v} := by
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact absurd rfl hab
        · exact hu
        · exact hv
        · exact hu.symm
        · exact absurd rfl hab
        · exact hadj
        · exact hv.symm
        · exact hadj.symm
        · exact absurd rfl hab
      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [huv]
        · simp [G.ne_of_adj hu, G.ne_of_adj hv]
    exact hTF {r, u, v} hcl
  have hBcard : #B = n - k := by
    dsimp [B]; rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hAcard]
  have hG_eq : (G.induce ((Finset.univ : Finset V) : Set V)).edgeSet.ncard = m := by
    have h1 : (G.induce ((Finset.univ : Finset V) : Set V)).edgeSet.ncard =
        #(G.induce ((Finset.univ : Finset V) : Set V)).edgeFinset := by
      rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
    have h2 : m = #G.edgeFinset := by
      rw [← Set.ncard_coe_finset G.edgeFinset, SimpleGraph.coe_edgeFinset]
    rw [h1, h2]
    refine Finset.card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he ⊢
        exact he
    · intro e1 _ e2 _ heq
      exact Sym2.map.injective Subtype.val_injective heq
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        refine ⟨s(⟨u, Finset.mem_univ u⟩, ⟨v, Finset.mem_univ v⟩), ?_, by simp⟩
        simpa [SimpleGraph.mem_edgeFinset] using he
  have hB_edges : (G.induce (B : Set V)).edgeSet.ncard + k ^ 2 = m := by
    have h := card_induce_sdiff_indep G Finset.univ A (Finset.subset_univ A) hAindep
    rw [hG_eq] at h
    have hsumA : ∑ w ∈ A, #(Finset.univ.filter (G.Adj w)) = k ^ 2 := by
      have hfil : ∀ w : V, #(Finset.univ.filter (G.Adj w)) = k := fun w => by
        have : Finset.univ.filter (G.Adj w) = G.neighborFinset w := by ext z; simp [SimpleGraph.mem_neighborFinset]
        rw [this, hdeg_f w]
      simp [hfil, hAcard, pow_two]
    rw [hsumA] at h
    exact h.symm
  -- Step 1: For every v ∈ A, W_v = B \ N(v) = univ \ (A ∪ N(v)) gives a lower bound on e(A, N(v))
  let dA : V → ℕ := fun b => #(A.filter (G.Adj b))
  let dB : V → ℕ := fun b => #(B.filter (G.Adj b))
  have hdAB : ∀ b ∈ B, dA b + dB b = k := by
    intro b _
    have hdisj : Disjoint (A.filter (G.Adj b)) (B.filter (G.Adj b)) :=
      Finset.disjoint_filter_filter Finset.disjoint_sdiff
    have hun : A.filter (G.Adj b) ∪ B.filter (G.Adj b) = G.neighborFinset b := by
      ext z; simp only [Finset.mem_union, Finset.mem_filter, B, Finset.mem_sdiff, Finset.mem_univ,
        true_and, SimpleGraph.mem_neighborFinset]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hun, hdeg_f b]
  have hsum_dA : ∑ b ∈ B, dA b = k ^ 2 := by
    calc ∑ b ∈ B, #(A.filter (G.Adj b))
        = ∑ b ∈ B, ∑ a ∈ A, if G.Adj b a then 1 else 0 :=
          Finset.sum_congr rfl fun b _ => by rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      _ = ∑ a ∈ A, ∑ b ∈ B, if G.Adj a b then 1 else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by simp [G.adj_comm]
      _ = ∑ a ∈ A, #(B.filter (G.Adj a)) :=
          Finset.sum_congr rfl fun a _ => by rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      _ = ∑ a ∈ A, k := by
          refine Finset.sum_congr rfl fun a ha => ?_
          have hsub : B.filter (G.Adj a) = G.neighborFinset a := by
            ext z; simp only [Finset.mem_filter, B, Finset.mem_sdiff, Finset.mem_univ, true_and,
              SimpleGraph.mem_neighborFinset]
            exact ⟨fun h => h.2, fun h => ⟨fun hzA => hAindep ha hzA (G.ne_of_adj h) h, h⟩⟩
          rw [hsub, hdeg_f a]
      _ = k ^ 2 := by simp [hAcard, pow_two]
  have hsum_dA2_eq : ∑ b ∈ B, (dA b) ^ 2 = ∑ v ∈ A, ∑ w ∈ B.filter (G.Adj v), dA w := by
    calc ∑ b ∈ B, (dA b) ^ 2
        = ∑ b ∈ B, dA b * #(A.filter (G.Adj b)) := by simp [dA, pow_two]
      _ = ∑ b ∈ B, ∑ v ∈ A, if G.Adj b v then dA b else 0 := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ v ∈ A, ∑ b ∈ B, if G.Adj v b then dA b else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun b _ => by simp [G.adj_comm]
      _ = ∑ v ∈ A, ∑ w ∈ B.filter (G.Adj v), dA w := by
          refine Finset.sum_congr rfl fun v _ => by rw [Finset.sum_filter]
  -- For each v ∈ A, B.filter (G.Adj v) = G.neighborFinset v is an independent subset of B of size k
  have hW_lb : ∀ v ∈ A, (n : ℚ) ^ 2 * q2_pub (1 / 2 - 2 * x) <
      (m : ℚ) - 2 * (k : ℚ) ^ 2 + (∑ w ∈ B.filter (G.Adj v), dA w : ℚ) := by
    intro v hv
    let Nv : Finset V := B.filter (G.Adj v)
    have hNv_eq : Nv = G.neighborFinset v := by
      ext z; simp only [Nv, Finset.mem_filter, B, Finset.mem_sdiff, Finset.mem_univ, true_and,
        SimpleGraph.mem_neighborFinset]
      exact ⟨fun h => h.2, fun h => ⟨fun hzA => hAindep hv hzA (G.ne_of_adj h) h, h⟩⟩
    have hNv_card : #Nv = k := by rw [hNv_eq, hdeg_f v]
    have hNv_sub : Nv ⊆ B := Finset.filter_subset _ B
    have hNv_indep : G.IsIndepSet (Nv : Set V) := by
      intro a ha b hb hab hadj
      rw [hNv_eq] at ha hb
      simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at ha hb
      have hcl : G.IsNClique 3 {v, a, b} := by
        refine ⟨?_, ?_⟩
        · intro p hp q hq hpq
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
          · exact absurd rfl hpq
          · exact ha
          · exact hb
          · exact ha.symm
          · exact absurd rfl hpq
          · exact hadj
          · exact hb.symm
          · exact hadj.symm
          · exact absurd rfl hpq
        · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hab]
          · simp [G.ne_of_adj ha, G.ne_of_adj hb]
      exact hTF {v, a, b} hcl
    have hWcard : #(B \ Nv) = n - 2 * k := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hNv_sub, hBcard, hNv_card]; omega
    have hW_ge : n / 2 ≤ #(B \ Nv) := by rw [hWcard]; omega
    have hpot := induce_edgeSet_gt_phi G hTF hH (B \ Nv) hW_ge
    rw [hWcard] at hpot
    have hu_ge : 1 / 2 - 2 * x ≤ (((n - 2 * k - n / 2 : ℕ) : ℚ) / (n : ℚ)) := by
      dsimp [x]
      rw [le_div_iff₀ hn_pos]
      have hnat : n ≤ 2 * (n - 2 * k - n / 2) + 4 * k := by omega
      have hq : (n : ℚ) ≤ 2 * ((n - 2 * k - n / 2 : ℕ) : ℚ) + 4 * (k : ℚ) := by exact_mod_cast hnat
      have hmul : (1 / 2 - 2 * ((k : ℚ) / (n : ℚ))) * (n : ℚ) = (n : ℚ) / 2 - 2 * (k : ℚ) := by
        field_simp [hn_pos.ne']; try ring
      rw [hmul]; linarith
    have hu_gt : 3 / 32 < (((n - 2 * k - n / 2 : ℕ) : ℚ) / (n : ℚ)) := by linarith
    have hphi_eq : phi_pub (((n - 2 * k - n / 2 : ℕ) : ℚ) / (n : ℚ)) =
        q2_pub (((n - 2 * k - n / 2 : ℕ) : ℚ) / (n : ℚ)) := by
      unfold phi_pub; rw [if_neg (not_le.mpr hu_gt)]
    rw [hphi_eq] at hpot
    have hq2_le : q2_pub (1 / 2 - 2 * x) ≤ q2_pub (((n - 2 * k - n / 2 : ℕ) : ℚ) / (n : ℚ)) :=
      q2_mono (by linarith) hu_ge
    have hW_edg := card_induce_sdiff_indep G B Nv hNv_sub hNv_indep
    have hsum_dB_Nv : ∑ w ∈ Nv, dB w + ∑ w ∈ Nv, dA w = k ^ 2 := by
      rw [← Finset.sum_add_distrib]
      calc ∑ w ∈ Nv, (dB w + dA w)
          = ∑ _w ∈ Nv, k := Finset.sum_congr rfl fun w hw => by have := hdAB w (hNv_sub hw); omega
        _ = k ^ 2 := by simp [hNv_card, pow_two]
    have hedg_q : ((G.induce ((B \ Nv : Finset V) : Set V)).edgeSet.ncard : ℚ) =
        (m : ℚ) - 2 * (k : ℚ) ^ 2 + (∑ w ∈ Nv, dA w : ℚ) := by
      have h1 : (G.induce ((B \ Nv : Finset V) : Set V)).edgeSet.ncard + 2 * k ^ 2 =
          m + ∑ w ∈ Nv, dA w := by
        change (G.induce (B : Set V)).edgeSet.ncard =
          (G.induce ((B \ Nv : Finset V) : Set V)).edgeSet.ncard + ∑ w ∈ Nv, dB w at hW_edg
        omega
      have h1q : ((G.induce ((B \ Nv : Finset V) : Set V)).edgeSet.ncard : ℚ) + 2 * (k : ℚ) ^ 2 =
          (m : ℚ) + (∑ w ∈ Nv, dA w : ℚ) := by exact_mod_cast h1
      linarith
    have hmul := mul_le_mul_of_nonneg_left hq2_le (sq_nonneg (n : ℚ))
    linarith
  -- Sum hW_lb over v ∈ A (nonempty since k > 0!)
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    have hm0 : m = 0 := by rw [hk0'] at h2m; omega
    obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq (show n / 2 ≤ #(Finset.univ : Finset V) by simp; omega)
    have hbad := hH (S : Set V) (by rw [Set.ncard_coe_finset, hScard]; omega)
    have hle : (G.induce (S : Set V)).edgeSet.ncard ≤ m := by
      rw [← hG_eq, Finset.coe_univ]
      simpa only [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] using
        Fintype.card_le_of_embedding (G.induceHomOfLE (Set.subset_univ (S : Set V))).mapEdgeSet
    omega
  have hS2_lb : (k : ℚ) * ((n : ℚ) ^ 2 * q2_pub (1 / 2 - 2 * x) - ((m : ℚ) - 2 * (k : ℚ) ^ 2)) <
      (∑ b ∈ B, (dA b : ℚ) ^ 2) := by
    have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
    have hsum_lt : ∑ _v ∈ A, ((n : ℚ) ^ 2 * q2_pub (1 / 2 - 2 * x)) <
        ∑ v ∈ A, ((m : ℚ) - 2 * (k : ℚ) ^ 2 + (∑ w ∈ B.filter (G.Adj v), dA w : ℚ)) :=
      Finset.sum_lt_sum_of_nonempty hA_ne hW_lb
    simp only [Finset.sum_const, hAcard, nsmul_eq_mul, Finset.sum_add_distrib] at hsum_lt
    have heq_cast : (∑ v ∈ A, (∑ w ∈ B.filter (G.Adj v), dA w : ℚ)) = ∑ b ∈ B, (dA b : ℚ) ^ 2 := by
      have : (∑ v ∈ A, ∑ w ∈ B.filter (G.Adj v), dA w) = ∑ b ∈ B, (dA b) ^ 2 := hsum_dA2_eq.symm
      exact_mod_cast this
    rw [heq_cast] at hsum_lt
    linarith
  -- Step 2: For every b ∈ B, apply induce_edgeSet_gt_phi to B \ N_B(b)
  have hB_step : ∀ b ∈ B, (n : ℚ) ^ 2 * q2_pub (1 / 2 - 2 * x + (dA b : ℚ) / (n : ℚ)) <
      ((G.induce (B : Set V)).edgeSet.ncard : ℚ) - (∑ w ∈ B.filter (G.Adj b), dB w : ℚ) := by
    intro b hb
    let Nb : Finset V := B.filter (G.Adj b)
    have hNb_sub : Nb ⊆ B := Finset.filter_subset _ B
    have hNb_card : #Nb = dB b := rfl
    have hNb_indep : G.IsIndepSet (Nb : Set V) := by
      intro u hu v hv huv hadj
      simp only [Nb, Finset.mem_coe, Finset.mem_filter] at hu hv
      have hcl : G.IsNClique 3 {b, u, v} := by
        refine ⟨?_, ?_⟩
        · intro p hp q hq hpq
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
          · exact absurd rfl hpq
          · exact hu.2
          · exact hv.2
          · exact hu.2.symm
          · exact absurd rfl hpq
          · exact hadj
          · exact hv.2.symm
          · exact hadj.symm
          · exact absurd rfl hpq
        · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [huv]
          · simp [G.ne_of_adj hu.2, G.ne_of_adj hv.2]
      exact hTF {b, u, v} hcl
    have hdB_le : dB b ≤ k := by have := hdAB b hb; omega
    have hBNcard : #(B \ Nb) = n - k - dB b := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hNb_sub, hBcard, hNb_card]
    have hBN_ge : n / 2 ≤ #(B \ Nb) := by rw [hBNcard]; omega
    have hpot := induce_edgeSet_gt_phi G hTF hH (B \ Nb) hBN_ge
    rw [hBNcard] at hpot
    have hu_ge : 1 / 2 - 2 * x + (dA b : ℚ) / (n : ℚ) ≤
        (((n - k - dB b - n / 2 : ℕ) : ℚ) / (n : ℚ)) := by
      dsimp [x]
      have hsum_b := hdAB b hb
      have hnat : n + 2 * dA b ≤ 2 * (n - k - dB b - n / 2) + 4 * k := by omega
      have hq : (n : ℚ) + 2 * (dA b : ℚ) ≤ 2 * ((n - k - dB b - n / 2 : ℕ) : ℚ) + 4 * (k : ℚ) := by
        exact_mod_cast hnat
      rw [show 1 / 2 - 2 * ((k : ℚ) / (n : ℚ)) + (dA b : ℚ) / (n : ℚ) =
          ((n : ℚ) - 4 * (k : ℚ) + 2 * (dA b : ℚ)) / (2 * (n : ℚ)) by field_simp [hn_pos.ne']; try ring]
      rw [div_le_div_iff₀ (by positivity) hn_pos]
      nlinarith
    have hu_gt : 3 / 32 < (((n - k - dB b - n / 2 : ℕ) : ℚ) / (n : ℚ)) := by
      have : (0 : ℚ) ≤ (dA b : ℚ) / (n : ℚ) := div_nonneg (Nat.cast_nonneg _) hn_pos.le
      linarith
    have hphi_eq : phi_pub (((n - k - dB b - n / 2 : ℕ) : ℚ) / (n : ℚ)) =
        q2_pub (((n - k - dB b - n / 2 : ℕ) : ℚ) / (n : ℚ)) := by
      unfold phi_pub; rw [if_neg (not_le.mpr hu_gt)]
    rw [hphi_eq] at hpot
    have hq2_le : q2_pub (1 / 2 - 2 * x + (dA b : ℚ) / (n : ℚ)) ≤
        q2_pub (((n - k - dB b - n / 2 : ℕ) : ℚ) / (n : ℚ)) :=
      q2_mono (by have : (0 : ℚ) ≤ (dA b : ℚ) / (n : ℚ) := div_nonneg (Nat.cast_nonneg _) hn_pos.le; linarith) hu_ge
    have hBN_edg := card_induce_sdiff_indep G B Nb hNb_sub hNb_indep
    have hedg_q : ((G.induce ((B \ Nb : Finset V) : Set V)).edgeSet.ncard : ℚ) =
        ((G.induce (B : Set V)).edgeSet.ncard : ℚ) - (∑ w ∈ Nb, dB w : ℚ) := by
      have h1q : ((G.induce (B : Set V)).edgeSet.ncard : ℚ) =
          ((G.induce ((B \ Nb : Finset V) : Set V)).edgeSet.ncard : ℚ) + (∑ w ∈ Nb, dB w : ℚ) := by
        exact_mod_cast hBN_edg
      linarith
    have hmul := mul_le_mul_of_nonneg_left hq2_le (sq_nonneg (n : ℚ))
    linarith
  -- Sum hB_step over b ∈ B
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hsum_B : ∑ b ∈ B, (n : ℚ) ^ 2 * q2_pub (1 / 2 - 2 * x + (dA b : ℚ) / (n : ℚ)) <
      ∑ b ∈ B, (((G.induce (B : Set V)).edgeSet.ncard : ℚ) - (∑ w ∈ B.filter (G.Adj b), dB w : ℚ)) :=
    Finset.sum_lt_sum_of_nonempty hB_ne hB_step
  have hsum_dB2 : (∑ b ∈ B, ∑ w ∈ B.filter (G.Adj b), dB w) = ∑ b ∈ B, (dB b) ^ 2 := by
    calc ∑ b ∈ B, ∑ w ∈ B.filter (G.Adj b), dB w
        = ∑ b ∈ B, ∑ w ∈ B, if G.Adj b w then dB w else 0 :=
          Finset.sum_congr rfl fun b _ => by rw [Finset.sum_filter]
      _ = ∑ w ∈ B, ∑ b ∈ B, if G.Adj w b then dB w else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun b _ => by simp [G.adj_comm]
      _ = ∑ w ∈ B, (dB w) ^ 2 := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, pow_two]
  -- Expand both sides of hsum_B in terms of S2 = ∑ b ∈ B, (dA b : ℚ)^2
  set S2 : ℚ := ∑ b ∈ B, (dA b : ℚ) ^ 2
  have hsum_dAq : (∑ b ∈ B, (dA b : ℚ)) = (k : ℚ) ^ 2 := by exact_mod_cast hsum_dA
  have hBcard_q : (#B : ℚ) = (n : ℚ) - (k : ℚ) := by
    rw [hBcard]; exact Nat.cast_sub (by omega)
  have h2mq : 2 * (m : ℚ) = (n : ℚ) * (k : ℚ) := by exact_mod_cast h2m
  have hB_edg_q : ((G.induce (B : Set V)).edgeSet.ncard : ℚ) = (m : ℚ) - (k : ℚ) ^ 2 := by
    have : ((G.induce (B : Set V)).edgeSet.ncard : ℚ) + (k : ℚ) ^ 2 = (m : ℚ) := by exact_mod_cast hB_edges
    linarith
  have hRHS_eq : ∑ b ∈ B, (((G.induce (B : Set V)).edgeSet.ncard : ℚ) - (∑ w ∈ B.filter (G.Adj b), dB w : ℚ)) =
      ((n : ℚ) - (k : ℚ)) * ((m : ℚ) - (k : ℚ) ^ 2) - (((n : ℚ) - (k : ℚ)) * (k : ℚ) ^ 2 - 2 * (k : ℚ) ^ 3 + S2) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hBcard_q, hB_edg_q]
    have h1 : (∑ b ∈ B, (∑ w ∈ B.filter (G.Adj b), dB w : ℚ)) = ∑ b ∈ B, (dB b : ℚ) ^ 2 := by
      exact_mod_cast hsum_dB2
    rw [h1]
    have h2 : ∑ b ∈ B, (dB b : ℚ) ^ 2 = ((n : ℚ) - (k : ℚ)) * (k : ℚ) ^ 2 - 2 * (k : ℚ) ^ 3 + S2 := by
      have hpt : ∀ b ∈ B, (dB b : ℚ) ^ 2 = (k : ℚ) ^ 2 - 2 * (k : ℚ) * (dA b : ℚ) + (dA b : ℚ) ^ 2 := by
        intro b hb
        have : (dA b : ℚ) + (dB b : ℚ) = (k : ℚ) := by exact_mod_cast hdAB b hb
        nlinarith
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, hBcard_q, ← Finset.mul_sum, hsum_dAq]
      dsimp [S2]; ring
    rw [h2]
  have hLHS_eq : ∑ b ∈ B, (n : ℚ) ^ 2 * q2_pub (1 / 2 - 2 * x + (dA b : ℚ) / (n : ℚ)) =
      ((n : ℚ) - (k : ℚ)) * (n : ℚ) ^ 2 * q2_pub (1 / 2 - 2 * x)
        + (43 / 509 + 20 / 81 * (1 / 2 - 2 * x)) * (n : ℚ) * (k : ℚ) ^ 2
        + (10 / 81) * S2 := by
    have hpt : ∀ b ∈ B, (n : ℚ) ^ 2 * q2_pub (1 / 2 - 2 * x + (dA b : ℚ) / (n : ℚ)) =
        (n : ℚ) ^ 2 * q2_pub (1 / 2 - 2 * x)
          + (43 / 509 + 20 / 81 * (1 / 2 - 2 * x)) * (n : ℚ) * (dA b : ℚ)
          + (10 / 81) * (dA b : ℚ) ^ 2 := by
      intro b _
      unfold q2_pub; field_simp [hn_pos.ne']; try ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_const, nsmul_eq_mul, hBcard_q, ← Finset.mul_sum, ← Finset.mul_sum, hsum_dAq]
    dsimp [S2]; ring
  rw [hLHS_eq, hRHS_eq] at hsum_B
  -- Combine hsum_B and hS2_lb and divide by n^3 to contradict poly_neg_of_le!
  have hn3_pos : (0 : ℚ) < (n : ℚ) ^ 3 := by positivity
  have hP_pos : 0 < (1 - x) * (x / 2 - 2 * x ^ 2) + 2 * x ^ 3 - (1 - x) * q2_pub (1 / 2 - 2 * x)
      - (43 / 509 + 20 / 81 * (1 / 2 - 2 * x)) * x ^ 2
      - (91 / 81) * (q2_pub (1 / 2 - 2 * x) - (x / 2 - 2 * x ^ 2)) * x := by
    have hcomb : (91 / 81) * ((k : ℚ) * ((n : ℚ) ^ 2 * q2_pub (1 / 2 - 2 * x) - ((m : ℚ) - 2 * (k : ℚ) ^ 2))) <
        ((n : ℚ) - (k : ℚ)) * ((m : ℚ) - (k : ℚ) ^ 2) - (((n : ℚ) - (k : ℚ)) * (k : ℚ) ^ 2 - 2 * (k : ℚ) ^ 3)
          - ((n : ℚ) - (k : ℚ)) * (n : ℚ) ^ 2 * q2_pub (1 / 2 - 2 * x)
          - (43 / 509 + 20 / 81 * (1 / 2 - 2 * x)) * (n : ℚ) * (k : ℚ) ^ 2 := by
      linarith
    have hk_eq : (k : ℚ) = x * (n : ℚ) := by dsimp [x]; field_simp [hn_pos.ne']; try ring
    have hm_eq : (m : ℚ) = x * (n : ℚ) ^ 2 / 2 := by rw [hk_eq] at h2mq; linarith
    have hscale : (n : ℚ) ^ 3 * ((1 - x) * (x / 2 - 2 * x ^ 2) + 2 * x ^ 3 - (1 - x) * q2_pub (1 / 2 - 2 * x)
        - (43 / 509 + 20 / 81 * (1 / 2 - 2 * x)) * x ^ 2
        - (91 / 81) * (q2_pub (1 / 2 - 2 * x) - (x / 2 - 2 * x ^ 2)) * x) =
      ((n : ℚ) - (k : ℚ)) * ((m : ℚ) - (k : ℚ) ^ 2) - (((n : ℚ) - (k : ℚ)) * (k : ℚ) ^ 2 - 2 * (k : ℚ) ^ 3)
        - ((n : ℚ) - (k : ℚ)) * (n : ℚ) ^ 2 * q2_pub (1 / 2 - 2 * x)
        - (43 / 509 + 20 / 81 * (1 / 2 - 2 * x)) * (n : ℚ) * (k : ℚ) ^ 2
        - (91 / 81) * ((k : ℚ) * ((n : ℚ) ^ 2 * q2_pub (1 / 2 - 2 * x) - ((m : ℚ) - 2 * (k : ℚ) ^ 2))) := by
      rw [hk_eq, hm_eq]; ring
    have hpos : 0 < (n : ℚ) ^ 3 * ((1 - x) * (x / 2 - 2 * x ^ 2) + 2 * x ^ 3 - (1 - x) * q2_pub (1 / 2 - 2 * x)
        - (43 / 509 + 20 / 81 * (1 / 2 - 2 * x)) * x ^ 2
        - (91 / 81) * (q2_pub (1 / 2 - 2 * x) - (x / 2 - 2 * x ^ 2)) * x) := by linarith [hscale, hcomb]
    exact (mul_pos_iff_of_pos_left hn3_pos).mp hpos
  exact absurd (poly_neg_of_le x hx_le) (not_lt.mpr hP_pos.le)


/-- Tightened k-regular residual branch with density floor raised past 0.093575 to 9415/100000. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let m := G.edgeSet.ncard
    let d := fun v => (G.neighborSet v).ncard
    12 ≤ n → 9415*n^2 < 100000*m → 500000*m < 99999*n^2 →
    (∀ I : Set V, G.IsIndepSet I → 5*I.ncard < 2*n) →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∃ a b c d e : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧
      c ≠ d ∧ c ≠ e ∧ d ≠ e ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
    (∃ a b c d : V, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj c d ∧
      ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d) →
    (∃ k : ℕ, (∀ v, d v = k) ∧ 1883*n < 10000*k ∧ 3*k ≤ n ∧
      2315950*k^2 + 191929*n^2 < 2061450*m + 428650*n*k) →
    (∀ S : Set V, 2*S.ncard+1 ≥ n → 50*(G.induce S).edgeSet.ncard > n^2) → ¬ G.CliqueFree 3

theorem main : H1 → OMA.R_Erdos128_erdos_128_R2_H3_R2.H1 := by
  classical
  intro h1 V _ G
  dsimp only
  intro hn _ hUpper hInd hC4 hC5 h2K2 hReg hAll hTF
  obtain ⟨k, hdeg, h3k, hquad⟩ := hReg
  have hk_lb : 1883 * Fintype.card V < 10000 * k :=
    k_reg_density_floor_9415 G hTF hn k hdeg hAll
  have h2m : 2 * G.edgeSet.ncard = Fintype.card V * k := by
    have h1' : G.edgeSet.ncard = #(G.edgeFinset) := by
      rw [← Set.ncard_coe_finset G.edgeFinset, SimpleGraph.coe_edgeFinset]
    rw [h1', ← SimpleGraph.sum_degrees_eq_twice_card_edges]
    have hd : ∀ v : V, G.degree v = k := fun v => by
      rw [SimpleGraph.degree, ← Set.ncard_coe_finset (G.neighborFinset v), SimpleGraph.coe_neighborFinset]
      exact hdeg v
    simp [hd]
  have hm_lb : 9415 * Fintype.card V ^ 2 < 100000 * G.edgeSet.ncard := by
    have hpos : 0 < Fintype.card V := by omega
    nlinarith
  exact h1 V G hn hm_lb hUpper hInd hC4 hC5 h2K2 ⟨k, hdeg, hk_lb, h3k, hquad⟩ hAll hTF

end OMA.R_Erdos128_erdos_128_R2_H3_R2_H1_R1

