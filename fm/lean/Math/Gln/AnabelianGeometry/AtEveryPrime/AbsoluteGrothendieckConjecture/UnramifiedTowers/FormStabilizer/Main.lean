import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.FormStabilizer.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.UnramifiedTowers.FormStabilizer.InvariantForms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.Hypotheses

namespace AbsoluteGrothendieck.UnramifiedTowerOpen.TowerFormStabilizer
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem form_stabilizer_monotonicity_atEveryPrime : Mono_Cut_atEveryPrime p := tower_forms_monotone_atEveryPrime p

theorem form_stabilizer_level_atEveryPrime : Lvl_Cut_atEveryPrime p := by
  intro X A T Q _ f V0 hE hV0 hk0 hB0
  have h := (W82.towerBranchPoint_hypotheses_atEveryPrime p).h
  have : V0.FiniteIndex := by
    have := V0.quotient_finite_of_isOpen hV0
    exact Subgroup.finiteIndex_of_finite_quotient
  have hV : IsOpen (V0.normalCore : Set X.F) := V0.normalCore.isOpen_of_isClosed_of_finiteIndex
    (V0.normalCore_isClosed (V0.isClosed_of_isOpen hV0))
  have hk : f.ker ≤ V0.normalCore := Subgroup.normal_le_normalCore.mpr hk0
  have hB : RatiosGenerateFieldAtEveryPrime T.toPre0AtEveryPrime (FormsKillingKernelAtEveryPrime T.toPre0AtEveryPrime f V0.normalCore) := by
    refine ratiosGenerateField_of_subset_span_atEveryPrime T.toPre0AtEveryPrime (fun g hg => Submodule.subset_span ?_) hB0
    obtain ⟨w, hw, h0, hg⟩ := hg
    obtain ⟨h1, h2⟩ := characterDifferential_restrict_atEveryPrime h.gal h.om T hV0 hw hg hV V0.normalCore_le
    exact ⟨w, h1, h0, h2⟩
  have hle : V0.normalCore ≤ towerFixingSubgroupAtEveryPrime T.toPre0AtEveryPrime hE (FormsKillingKernelAtEveryPrime T.toPre0AtEveryPrime f V0.normalCore) := by
    rintro v hv g ⟨w, hw, -, hg⟩
    exact characterDifferential_mem_atEveryPrime h.gal h.om T hV hw hg v ⟨mem_geometricGroup_of_eq_top_atEveryPrime T.toPre0AtEveryPrime hE v, hv⟩
  have hsub : FormsKillingKernelAtEveryPrime T.toPre0AtEveryPrime f V0.normalCore ⊆
      FormsKillingKernelAtEveryPrime T.toPre0AtEveryPrime f (towerFixingSubgroupAtEveryPrime T.toPre0AtEveryPrime hE (FormsKillingKernelAtEveryPrime T.toPre0AtEveryPrime f V0.normalCore)) :=
    fun g hg => mem_formsKillingKernel_of_fixed_atEveryPrime h T hE f hV hk hle hg fun t ht => ht g hg
  exact ⟨_, Subgroup.isOpen_mono hle hV, hk.trans hle,
    ratiosGenerateField_of_subset_span_atEveryPrime T.toPre0AtEveryPrime (fun g hg => Submodule.subset_span (hsub hg)) hB, fun t ht g hg => ht g (hsub hg)⟩

end

end AbsoluteGrothendieck.UnramifiedTowerOpen.TowerFormStabilizer
