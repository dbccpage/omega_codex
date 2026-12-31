import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.IntegralClosure.SumOfRiemannRochSpaces

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField nonZeroDivisors
open Polynomial
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem divisor_le_of_forall_le {D E : Dv k F} (h : ∀ V : Place k F, D V ≤ E V) : D ≤ E := Finsupp.le_def.mpr h

theorem deg_sum_single₄ (S : Finset (Place k F)) (c : Place k F → ℤ) :
    deg (∑ V ∈ S, Finsupp.single V (c V)) = ∑ V ∈ S, c V := by
  classical
  refine Finset.induction_on S ?_ ?_
  · rw [Finset.sum_empty, Finset.sum_empty, deg_zero]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, deg_add, deg_single, ih]

theorem sum_apply_mem {S : Finset (Place k F)} (c : Place k F → ℤ) {W : Place k F} (hW : W ∈ S) :
    (∑ V ∈ S, Finsupp.single V (c V)) W = c W := by
  classical
  rw [Finsupp.finset_sum_apply, Finset.sum_eq_single W]
  · simp
  · intro b _ hb; simp [Finsupp.single_apply, hb]
  · intro h; exact absurd hW h

theorem sum_apply_not {S : Finset (Place k F)} (c : Place k F → ℤ) {W : Place k F} (hW : W ∉ S) :
    (∑ V ∈ S, Finsupp.single V (c V)) W = 0 := by
  classical
  rw [Finsupp.finset_sum_apply]
  refine Finset.sum_eq_zero fun b hb => ?_
  have : b ≠ W := fun h => hW (h ▸ hb)
  simp [Finsupp.single_apply, this]

theorem strong_approximation_off_infinity (S : Finset (Place k F)) (a : Place k F → F) (n : Place k F → ℤ)
    (hS : ∀ V ∈ S, ¬ LiesOverInfty V) :
    ∃ f : F, (∀ V ∈ S, f - a V ≠ 0 ∧ ord V (f - a V) = n V) ∧ ∀ V ∉ S, ¬ LiesOverInfty V → f ∈ V.1 := by
  classical
  obtain ⟨f0, hf0⟩ := approx S a n
  obtain ⟨P, hP⟩ := exists_place_liesOverInfty (k := k) (F := F)
  have hPS : P ∉ S := fun h => hS P h hP
  have hIfin := finite_liesOverInfty_thm (k := k) (F := F)
  obtain ⟨N, hN⟩ : ∃ N : ℤ, N = 2 * (gen k F : ℤ) + ∑ V ∈ S, (|n V| + 1) + ∑ V ∈ hIfin.toFinset, |ord V f0| :=
    ⟨_, rfl⟩
  have hS1 : 0 ≤ ∑ V ∈ S, (|n V| + 1) := Finset.sum_nonneg fun V _ => by positivity
  have hI1 : 0 ≤ ∑ V ∈ hIfin.toFinset, |ord V f0| := Finset.sum_nonneg fun V _ => abs_nonneg _
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  have hNI : ∀ V : Place k F, LiesOverInfty V → -ord V f0 ≤ N := by
    intro V hV
    have h1 : |ord V f0| ≤ ∑ V ∈ hIfin.toFinset, |ord V f0| :=
      Finset.single_le_sum (f := fun V => |ord V f0|) (fun V _ => abs_nonneg _)
        (hIfin.mem_toFinset.mpr hV)
    have h2 := neg_le_abs (ord V f0)
    rw [hN]; omega
  let dfun : Place k F → ℤ := fun V =>
    if V ∈ S then -(n V + 1) else if LiesOverInfty V then N else max 0 (-ord V f0)
  let efun : Place k F → ℤ := fun V =>
    if V ∈ S then max (-(n V + 1)) (-ord V f0) else if LiesOverInfty V then N else 0
  have hsD : (Function.support dfun).Finite := by
    refine (S.finite_toSet.union (hIfin.union (ord_finite (k := k) f0))).subset fun V hV => ?_
    simp only [Function.mem_support, Set.mem_union, Finset.mem_coe, Set.mem_setOf_eq] at hV ⊢
    by_cases h1 : V ∈ S
    · exact Or.inl h1
    by_cases h2 : LiesOverInfty V
    · exact Or.inr (Or.inl h2)
    · right; right
      simp only [dfun, if_neg h1, if_neg h2] at hV
      intro h; apply hV; rw [h]; simp
  have hsE : (Function.support efun).Finite := by
    refine (S.finite_toSet.union hIfin).subset fun V hV => ?_
    simp only [Function.mem_support, Set.mem_union, Finset.mem_coe, Set.mem_setOf_eq] at hV ⊢
    by_cases h1 : V ∈ S
    · exact Or.inl h1
    by_cases h2 : LiesOverInfty V
    · exact Or.inr h2
    · simp only [efun, if_neg h1, if_neg h2] at hV; exact absurd rfl hV
  let D : Dv k F := Finsupp.ofSupportFinite dfun hsD
  let E : Dv k F := Finsupp.ofSupportFinite efun hsE
  have hDV : ∀ V, D V = dfun V := fun V => rfl
  have hEV : ∀ V, E V = efun V := fun V => rfl
  let G : Dv k F := N • Finsupp.single P 1 - ∑ V ∈ S, Finsupp.single V (|n V| + 1)
  have hGV : ∀ W, G W = N * (Finsupp.single P (1 : ℤ)) W - (∑ V ∈ S, Finsupp.single V (|n V| + 1)) W := by
    intro W; simp only [G, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hGD : G ≤ D := divisor_le_of_forall_le fun W => by
    rw [hGV, hDV]; simp only [dfun]
    by_cases h1 : W ∈ S
    · have hWP : W ≠ P := fun h => hPS (h ▸ h1)
      rw [if_pos h1, sum_apply_mem _ h1, Finsupp.single_apply, if_neg (Ne.symm hWP)]
      have := le_abs_self (n W); omega
    · rw [if_neg h1, sum_apply_not _ h1]
      by_cases hWP : W = P
      · subst hWP; rw [if_pos hP, Finsupp.single_eq_same]; omega
      · rw [Finsupp.single_apply, if_neg (Ne.symm hWP)]
        split_ifs
        · omega
        · have := le_max_left 0 (-ord W f0); omega
  have hGE : G ≤ E := divisor_le_of_forall_le fun W => by
    rw [hGV, hEV]; simp only [efun]
    by_cases h1 : W ∈ S
    · have hWP : W ≠ P := fun h => hPS (h ▸ h1)
      rw [if_pos h1, sum_apply_mem _ h1, Finsupp.single_apply, if_neg (Ne.symm hWP)]
      have := le_abs_self (n W)
      have := le_max_left (-(n W + 1)) (-ord W f0)
      omega
    · rw [if_neg h1, sum_apply_not _ h1]
      by_cases hWP : W = P
      · subst hWP; rw [if_pos hP, Finsupp.single_eq_same]; omega
      · rw [Finsupp.single_apply, if_neg (Ne.symm hWP)]
        split_ifs <;> omega
  have hGle : G ≤ D ⊓ E := le_inf hGD hGE
  have hdG : deg G = N - ∑ V ∈ S, (|n V| + 1) := by
    simp only [G]; rw [deg_sub, deg_smul, deg_single, deg_sum_single₄, mul_one]
  have hdeg : 2 * (gen k F : ℤ) - 1 ≤ deg (D ⊓ E) := by
    have := deg_mono hGle; rw [hdG, hN] at this; omega
  have hf0mem : f0 ∈ RiemannRochSubspace₄ (D ⊔ E) := by
    rw [mem_riemannRochSpace_iff₆]
    by_cases hz : f0 = 0
    · exact Or.inl hz
    right; intro V
    rw [Finsupp.sup_apply]
    have key : -ord V f0 ≤ D V ∨ -ord V f0 ≤ E V := by
      rw [hDV, hEV]; simp only [dfun, efun]
      by_cases h1 : V ∈ S
      · right; rw [if_pos h1]; exact le_max_right _ _
      · left; rw [if_neg h1]
        split_ifs with h2
        · exact hNI V h2
        · exact le_max_right _ _
    rcases key with h | h
    · have := le_sup_left (a := D V) (b := E V); omega
    · have := le_sup_right (a := D V) (b := E V); omega
  rw [← riemannRochSpace_sup_of_deg_inf_ge hdeg] at hf0mem
  obtain ⟨h, hh, e, he, hsum⟩ := Submodule.mem_sup.mp hf0mem
  refine ⟨e, fun V hV => ?_, fun V hV hVi => ?_⟩
  · obtain ⟨h1, h2⟩ := hf0 V hV
    have hre : e - a V = (f0 - a V) + -h := by rw [← hsum]; ring
    have hlt : -h = 0 ∨ ord V (f0 - a V) < ord V (-h) := by
      by_cases h0 : h = 0
      · left; rw [h0, neg_zero]
      · right
        rw [ord_neg]
        have := ((mem_riemannRochSpace_iff₆ D h).mp hh).resolve_left h0 V
        rw [hDV] at this; simp only [dfun, if_pos hV] at this
        omega
    obtain ⟨h3, h4⟩ := ord_add_of_lt V h1 hlt
    rw [hre]; exact ⟨h3, h4.trans h2⟩
  · rw [mem_iff_ord]
    rcases (mem_riemannRochSpace_iff₆ E e).mp he with h0 | h0
    · rw [h0, ord_zero]
    · have := h0 V
      rw [hEV] at this; simp only [efun, if_neg hV, if_neg hVi] at this
      omega

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
