import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.BranchResidues.BranchOverCusp
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.BranchResidues.BranchPlaceValue

namespace AbsoluteGrothendieck.TowerFormsPoints.S8
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints.KY Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem exists_function_zero_at_place_atEveryPrime (h : InAtEveryPrime p) (T : PreAtEveryPrime A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    [FiniteDimensional (RatFunc (Qb p)) (T.M V)] (h2 : TwoAtEveryPrime T.toPre0AtEveryPrime V) (O : Place (Qb p) T.KK) :
    ∃ τ : T.M V, (τ : T.KK) ∈ T.CoverFunctionField V ∧ τ ≠ 0 ∧ O.1.valuation (τ : T.KK) < 1 := by
  obtain ⟨g1, ⟨w1, hw1, ho1⟩, g2, ⟨w2, hw2, ho2⟩, hli⟩ := h2
  have hg1M := characterDifferential_mem_atEveryPrime h.gal h.om T hV hw1 ho1
  have hg2M := characterDifferential_mem_atEveryPrime h.gal h.om T hV hw2 ho2
  have hg2ne : g2 ≠ 0 := by simpa using hli.ne_zero 1
  set uM : T.M V := ⟨g1, hg1M⟩ / ⟨g2, hg2M⟩ with huM
  have huc : (uM : T.KK) = g1 / g2 := rfl
  have huKY : (uM : T.KK) ∈ T.CoverFunctionField V := by
    rw [huc]
    exact IntermediateField.subset_adjoin _ _ ⟨g1, ⟨w1, hw1, ho1⟩, g2, ⟨w2, hw2, ho2⟩, rfl⟩
  have hunc : ∀ s : Qb p, uM ≠ algebraMap (Qb p) (T.M V) s := by
    intro s hs
    have h1 : g1 = algebraMap (Qb p) T.KK s * g2 := by
      have := congrArg (fun z : T.M V => (z : T.KK)) hs
      simp only [huc, coe_algebraMap_level_atEveryPrime] at this
      rw [← this, div_mul_cancel₀ _ hg2ne]
    have := LinearIndependent.pair_iff.mp hli 1 (-s) (by
      rw [one_smul, neg_smul, ← sub_eq_add_neg, Algebra.smul_def, ← h1, sub_self])
    exact one_ne_zero this.1
  obtain ⟨b, hb⟩ := exists_place_below₃_atEveryPrime h.gal T.toPre0AtEveryPrime hV O
  by_cases hu : uM ∈ b.1
  · obtain ⟨s, hs⟩ := exists_value_thm b hu
    refine ⟨uM - algebraMap (Qb p) (T.M V) s, ?_, sub_ne_zero.mpr (hunc s),
      (valuation_lt_one_iff_of_comap_eq₃_atEveryPrime T.toPre0AtEveryPrime hb _).mp hs⟩
    rw [AddSubgroupClass.coe_sub, coe_algebraMap_level_atEveryPrime]
    exact sub_mem huKY (IntermediateField.algebraMap_mem _ s)
  · have hu0 : uM ≠ 0 := fun h0 => hunc 0 (by rw [h0, map_zero])
    refine ⟨uM⁻¹, ?_, inv_ne_zero hu0, (valuation_lt_one_iff_of_comap_eq₃_atEveryPrime T.toPre0AtEveryPrime hb _).mp ?_⟩
    · rw [IntermediateField.coe_inv]
      exact inv_mem huKY
    · exact (valuation_lt_one_iff_eq_zero_or_inv_notMem₅ b.1 uM⁻¹).mpr (Or.inr (by rwa [inv_inv]))

end

end AbsoluteGrothendieck.TowerFormsPoints.S8
