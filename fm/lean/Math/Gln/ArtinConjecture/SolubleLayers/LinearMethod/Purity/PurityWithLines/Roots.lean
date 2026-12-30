import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.GluingLines.PolynomialFunctions
namespace ArtinSoluble.L.Purity₂.PurityWithLines
open Polynomial GluingLines
variable {k ι κ : Type} [Field k] [DecidableEq ι]

def ind (S : Finset ι) : ι → k := fun q => if q ∈ S then 1 else 0

theorem top_coeff (S : Finset ι) {D : (ι → k) → k} (h : IsMultiAffine₂ D) : ∃ c : k, ∀ y : ι → k, ∃ P : k[X],
    P.natDegree ≤ S.card ∧ P.coeff S.card = c * ∏ q ∈ S, y q ∧ ∀ u : k, D (u • (ind S * y)) = P.eval u := by
  induction S using Finset.induction generalizing D with
  | empty => exact ⟨D 0, fun y => ⟨C (D 0), by simp, by simp, fun u => by rw [eval_C]; congr 1; ext; simp [ind]⟩⟩
  | insert q S n ih =>
    obtain ⟨_, a⟩ := ih h
    obtain ⟨c, b⟩ := ih ((h.shift (Pi.single q 1)).sub h)
    refine ⟨c, fun y => ?_⟩
    obtain ⟨P, p1, -, p3⟩ := a y
    obtain ⟨Q, q1, q2, q3⟩ := b y
    rw [Finset.card_insert_of_notMem n, Finset.prod_insert n]
    refine ⟨P + C (y q) * (Q * X), natDegree_add_le_of_degree_le (by omega)
      ((natDegree_C_mul_le _ _).trans (natDegree_mul_le_of_le q1 natDegree_X_le)), ?_, fun u => ?_⟩
    · rw [coeff_add, coeff_C_mul, coeff_mul_X, q2, coeff_eq_zero_of_natDegree_lt (by omega)]; ring
    · have : u • (ind (insert q S) * y) = u • (ind S * y) + Pi.single q (u * y q) := by
        ext i; by_cases e : i = q <;> simp [ind, e, n]
      rw [this, h]
      simp only [eval_add, eval_mul, eval_C, eval_X, ← p3, ← q3, add_comm (Pi.single q (1 : k) : ι → k)]; ring

theorem coeff_prod (s : Finset κ) (P : κ → k[X]) (d : κ → ℕ) (h : ∀ i, (P i).natDegree ≤ d i) :
    (∏ i ∈ s, P i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (P i).coeff (d i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s n ih =>
    simp only [Finset.prod_cons, Finset.sum_cons]
    rw [coeff_mul_add_eq_of_natDegree_le (h i) ((natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ => h i)), ih]

variable [Infinite k] [Fintype κ]

theorem count {a b : κ → k[X]} {n m : ℕ} {c : k} (ne : ∀ i, a i ≠ 0) (le : n ≤ (∏ i, a i).natDegree)
    (h : ∀ l : k, (∏ i, (a i + C l * (b i * X))).natDegree ≤ n ∧ (∏ i, (a i + C l * (b i * X))).coeff n = c * (l + 1) ^ m) :
    ∃ I : Finset κ, m ≤ I.card ∧ ∀ i ∈ I, ¬ a i ∣ b i := by
  classical
  let d := fun i => max (a i).natDegree (b i * X).natDegree
  let E : κ → k[X] := fun i => C ((b i * X).coeff (d i)) * X + C ((a i).coeff (d i))
  have ev : ∀ l : k, (∏ i, (a i + C l * (b i * X))).coeff (∑ i, d i) = (∏ i, E i).eval l := fun l => by
    rw [coeff_prod _ _ d fun i => natDegree_add_le_of_le le_rfl (natDegree_C_mul_le _ _), eval_prod]
    exact Fintype.prod_congr _ _ fun i => by simp [E]; ring
  have En : ∏ i, E i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ z => by
    have z0 : (a i).coeff (d i) = 0 := by simpa [E] using congrArg (coeff · 0) z
    have z1 : (b i * X).coeff (d i) = 0 := by simpa [E] using congrArg (coeff · 1) z
    rcases le_or_gt (b i * X).natDegree (a i).natDegree with l | l
    · rw [show d i = _ from max_eq_left l] at z0; exact ne i (leadingCoeff_eq_zero.1 z0)
    · rw [show d i = _ from max_eq_right l.le] at z1; exact ne_zero_of_natDegree_gt l (leadingCoeff_eq_zero.1 z1)
  have l1 : ∑ i, d i ≤ n := not_lt.1 fun lt => En (Polynomial.funext fun l => by
    rw [← ev, eval_zero, coeff_eq_zero_of_natDegree_lt ((h l).1.trans_lt lt)])
  have l2 := le.trans (natDegree_prod_le _ _)
  have l3 : ∀ i ∈ Finset.univ, (a i).natDegree ≤ d i := fun i _ => le_max_left _ _
  have l4 := Finset.sum_le_sum l3
  have eq := (Finset.sum_eq_sum_iff_of_le l3).1 (l4.antisymm (l1.trans l2))
  have Ee : ∏ i, E i = C c * (X + C 1) ^ m := Polynomial.funext fun l => by rw [← ev, l1.antisymm (l2.trans l4), (h l).2]; simp
  refine ⟨Finset.univ.filter fun i => ¬ a i ∣ b i, ?_, by simp⟩
  have := natDegree_prod_le Finset.univ E
  rw [Ee, natDegree_C_mul (by rintro rfl; exact En (by simp [Ee])), natDegree_pow_X_add_C] at this
  rw [Finset.card_filter]
  refine this.trans (Finset.sum_le_sum fun i m => ?_)
  split_ifs with dv
  · suffices b i = 0 by simp [E, this]
    by_contra z
    have := natDegree_le_of_dvd dv z
    have := eq i m
    simp only [d, natDegree_mul_X z] at this; omega
  · exact natDegree_linear_le

theorem moving {D : Bool → (ι → k) → k} (ma : IsMultiAffine₂ (D true)) {S S' : Finset ι} (sub : S' ⊆ S) (ne : S.Nonempty) {P : Bool → k[X]}
    (hP : ∀ b (u : k), D b (u • ind S) = (P b).eval u) (cop : IsCoprime (P true) (P false)) (deg : S.card ≤ (P true).natDegree)
    (c : k) (E : Bool → κ → k → k → k) (fac : ∀ b (u s : k), D b (u • ind S + s • ind S') = c * ∏ i, E b i u s)
    (aff : ∀ b i u s, E b i u s = E b i u 0 + s * (E b i u 1 - E b i u 0)) (po : ∀ b i s, ∃ R : k[X], ∀ u, E b i u s = R.eval u) :
    ∃ I : Finset κ, S'.card ≤ I.card ∧ ∀ i ∈ I, ∃ u, E true i u 0 * E false i u 1 ≠ E false i u 0 * E true i u 1 := by
  choose R hR using po
  have eP : ∀ b, P b = C c * ∏ i, R b i 0 := fun b => Polynomial.funext fun u => by simpa [hP, hR, eval_prod] using fac b u 0
  have n0 : P true ≠ 0 := ne_zero_of_natDegree_gt (ne.card_pos.trans_le deg)
  rw [eP] at n0 deg
  have c0 : c ≠ 0 := by rintro rfl; simp at n0
  obtain ⟨c', top⟩ := top_coeff S ma
  obtain ⟨I, le, hI⟩ := count (a := fun i => R true i 0) (b := fun i => R true i 1 - R true i 0) (c := c' / c) (m := S'.card)
    (fun i => Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul n0) i (by simp)) (deg.trans (natDegree_C_mul_le _ _)) fun l => by
      obtain ⟨Q, q1, q2, q3⟩ := top fun q => if q ∈ S' then l + 1 else 1
      have : Q = C c * ∏ i, (R true i 0 + C l * ((R true i 1 - R true i 0) * X)) := Polynomial.funext fun u => by
        rw [← q3, eval_mul, eval_C, eval_prod]
        refine .trans (congrArg _ ?_) ((fac true u (l * u)).trans (congrArg _ (Fintype.prod_congr _ _ fun i => ?_)))
        · ext q; by_cases m : q ∈ S'
          · simp [ind, m, sub m]; ring
          · simp [ind, m]
        · rw [aff]; simp [hR]; ring
      rw [this, natDegree_C_mul c0] at q1
      rw [this, coeff_C_mul, Finset.prod_ite_mem, Finset.inter_eq_right.2 sub, Finset.prod_const] at q2
      exact ⟨q1, mul_left_cancel₀ c0 (q2.trans (by rw [← mul_assoc, mul_div_cancel₀ _ c0]))⟩
  refine ⟨I, le, fun i m => not_forall.1 fun z => hI i m ?_⟩
  have dv : ∀ b, R b i 0 ∣ P b := fun b => eP b ▸ (Finset.dvd_prod_of_mem (R b · 0) (Finset.mem_univ i)).mul_left _
  exact dvd_sub ((cop.mono (dv _) (dv _)).dvd_of_dvd_mul_left ⟨R false i 1, Polynomial.funext fun u => by simp [← hR, z u]⟩) dvd_rfl

end ArtinSoluble.L.Purity₂.PurityWithLines
