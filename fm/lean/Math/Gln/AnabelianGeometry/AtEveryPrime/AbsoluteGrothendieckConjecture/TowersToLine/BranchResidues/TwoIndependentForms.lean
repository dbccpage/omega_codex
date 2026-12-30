import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.BranchResidues.TwoIndependentForms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.FormKillingGenerator


namespace AbsoluteGrothendieck.TowerFormsPoints.S8
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints.KY Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem forms_subset_of_le₂_atEveryPrime (hg : CrossedProductTowers.GaloisTheoryStatementAtEveryPrime p) (ho : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) {V N : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) (hN : IsOpen (N : Set X.F)) (hle : N ≤ V) : T.Frm V ⊆ T.Frm N := by
  rintro g ⟨w, hw, h⟩
  exact ⟨w, (characterDifferential_restrict_atEveryPrime hg ho T hV hw h hN hle).1, (characterDifferential_restrict_atEveryPrime hg ho T hV hw h hN hle).2⟩

theorem curveFunctionField_le_of_le_atEveryPrime (hg : CrossedProductTowers.GaloisTheoryStatementAtEveryPrime p) (ho : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) {V N : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) (hN : IsOpen (N : Set X.F)) (hle : N ≤ V) : T.CoverFunctionField V ≤ T.CoverFunctionField N := by
  refine IntermediateField.adjoin.mono _ _ _ ?_
  rintro z ⟨g, hg1, g', hg2, rfl⟩
  exact ⟨g, forms_subset_of_le₂_atEveryPrime hg ho T hV hN hle hg1, g', forms_subset_of_le₂_atEveryPrime hg ho T hV hN hle hg2, rfl⟩

theorem coordinate_ne_algebraMap₂_atEveryPrime (T : Pre0AtEveryPrime A) (s : Qb p) : T.x ≠ algebraMap (Qb p) T.KK s := by
  intro h
  rw [Pre0AtEveryPrime.x, IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) T.KK] at h
  have h2 := (algebraMap (RatFunc (Qb p)) T.KK).injective h
  have h3 := congrArg RatFunc.intDegree h2
  rw [RatFunc.intDegree_X, RatFunc.algebraMap_eq_C, RatFunc.intDegree_C] at h3
  exact one_ne_zero h3

theorem curveFunctionField_eq_bot_of_not_two_atEveryPrime (T : Pre0AtEveryPrime A) {N : Subgroup X.F} (hn : ¬ TwoAtEveryPrime T N) : T.CoverFunctionField N = ⊥ := by
  refine le_bot_iff.mp (IntermediateField.adjoin_le_iff.mpr ?_)
  rintro z ⟨g, hg1, g', hg2, rfl⟩
  by_cases h0 : g' = 0
  · rw [h0, div_zero]; exact (⊥ : IntermediateField (Qb p) T.KK).zero_mem
  · have hd : ¬ LinearIndependent (Qb p) ![g, g'] := fun hi => hn ⟨g, hg1, g', hg2, hi⟩
    rw [LinearIndependent.pair_iff] at hd
    push Not at hd
    obtain ⟨s, t, hst, hne⟩ := hd
    have hs : s ≠ 0 := by
      intro hs0
      rw [hs0, zero_smul, zero_add] at hst
      exact hne hs0 ((smul_eq_zero.mp hst).resolve_right h0)
    have hg : g = algebraMap (Qb p) T.KK (-(t / s)) * g' := by
      have : s • g = -(t • g') := eq_neg_of_add_eq_zero_left hst
      rw [Algebra.smul_def, Algebra.smul_def] at this
      have hs' : algebraMap (Qb p) T.KK s ≠ 0 := (map_ne_zero _).mpr hs
      rw [map_neg, map_div₀, neg_mul, div_mul_eq_mul_div, ← neg_div, ← this, mul_div_cancel_left₀ _ hs']
    rw [hg, mul_div_assoc, div_self h0, mul_one]
    exact IntermediateField.algebraMap_mem _ _

theorem exists_two_independent_forms_small_levels_atEveryPrime (hg : CrossedProductTowers.GaloisTheoryStatementAtEveryPrime p) (ho : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) (hT : T.Tower) :
    ∃ V0 : Subgroup X.F, IsOpen (V0 : Set X.F) ∧
      ∀ N : Subgroup X.F, IsOpen (N : Set X.F) → N ≤ V0 → TwoAtEveryPrime T.toPre0AtEveryPrime N := by
  obtain ⟨V0, hV0, hx⟩ := hT T.x
  refine ⟨V0, hV0, fun N hN hle => ?_⟩
  by_contra hn
  have h1 := curveFunctionField_le_of_le_atEveryPrime hg ho T hV0 hN hle hx
  rw [curveFunctionField_eq_bot_of_not_two_atEveryPrime T.toPre0AtEveryPrime hn, IntermediateField.mem_bot] at h1
  obtain ⟨s, hs⟩ := h1
  exact coordinate_ne_algebraMap₂_atEveryPrime T.toPre0AtEveryPrime s hs.symm

end

end AbsoluteGrothendieck.TowerFormsPoints.S8
