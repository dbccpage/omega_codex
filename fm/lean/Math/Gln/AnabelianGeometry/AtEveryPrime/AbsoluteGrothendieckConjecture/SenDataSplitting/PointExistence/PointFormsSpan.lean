import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.PointFormsSpan
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.Statements

namespace AbsoluteGrothendieck.W71.Ex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem point_forms_span_and_separate_atEveryPrime (hD : Dim_Cut_atEveryPrime p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) :
    (∀ c' : Fin M.h → ℂ_[p], M.FormHasWeight 1 c' → c' ∈ Submodule.span ℂ_[p] (Set.range z.c)) ∧
    ∀ b : M.B, (∀ j, form (z.c j) b = 0) → b = 0 := by
  obtain ⟨c, _, hc2, hc3, hc4⟩ := hD X M
  have hle : Submodule.span ℂ_[p] (Set.range z.c) ≤ Submodule.span ℂ_[p] (Set.range c) :=
    Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hc3 _ (z.c_wt j))
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by
    rw [finrank_span_eq_card z.c_ind, finrank_span_eq_card hc2])
  refine ⟨fun c' hc' => by rw [heq]; exact hc3 c' hc', fun b hb => hc4 b fun k => ?_⟩
  have hk : c k ∈ Submodule.span ℂ_[p] (Set.range z.c) := by
    rw [heq]; exact Submodule.subset_span ⟨k, rfl⟩
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).mp hk
  rw [← hμ, ← linearForm_toV_eq_form, linearForm_sum_smul]
  simp only [linearForm_toV_eq_form, hb, mul_zero, Finset.sum_const_zero]

end

end AbsoluteGrothendieck.W71.Ex
