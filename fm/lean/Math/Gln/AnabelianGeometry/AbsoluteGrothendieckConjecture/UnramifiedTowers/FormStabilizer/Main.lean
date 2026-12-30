import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.FormStabilizer.InvariantForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.Hypotheses

namespace AbsoluteGrothendieck.UnramifiedTowerOpen.TowerFormStabilizer
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem form_stabilizer_monotonicity : Mono_Cut p := tower_forms_monotone p

theorem form_stabilizer_level : Lvl_Cut p := by
  intro X A T Q _ f V0 hE hV0 hk0 hB0
  have h := (W82.towerBranchPoint_hypotheses p).h
  have : V0.FiniteIndex := by
    have := V0.quotient_finite_of_isOpen hV0
    exact Subgroup.finiteIndex_of_finite_quotient
  have hV : IsOpen (V0.normalCore : Set X.F) := V0.normalCore.isOpen_of_isClosed_of_finiteIndex
    (V0.normalCore_isClosed (V0.isClosed_of_isOpen hV0))
  have hk : f.ker ≤ V0.normalCore := Subgroup.normal_le_normalCore.mpr hk0
  have hB : RatiosGenerateField T.toPre0 (FormsKillingKernel T.toPre0 f V0.normalCore) := by
    refine ratiosGenerateField_of_subset_span T.toPre0 (fun g hg => Submodule.subset_span ?_) hB0
    obtain ⟨w, hw, h0, hg⟩ := hg
    obtain ⟨h1, h2⟩ := characterDifferential_restrict h.gal h.om T hV0 hw hg hV V0.normalCore_le
    exact ⟨w, h1, h0, h2⟩
  have hle : V0.normalCore ≤ towerFixingSubgroup T.toPre0 hE (FormsKillingKernel T.toPre0 f V0.normalCore) := by
    rintro v hv g ⟨w, hw, -, hg⟩
    exact characterDifferential_mem h.gal h.om T hV hw hg v ⟨mem_geometricGroup_of_eq_top T.toPre0 hE v, hv⟩
  have hsub : FormsKillingKernel T.toPre0 f V0.normalCore ⊆
      FormsKillingKernel T.toPre0 f (towerFixingSubgroup T.toPre0 hE (FormsKillingKernel T.toPre0 f V0.normalCore)) :=
    fun g hg => mem_formsKillingKernel_of_fixed h T hE f hV hk hle hg fun t ht => ht g hg
  exact ⟨_, Subgroup.isOpen_mono hle hV, hk.trans hle,
    ratiosGenerateField_of_subset_span T.toPre0 (fun g hg => Submodule.subset_span (hsub hg)) hB, fun t ht g hg => ht g (hsub hg)⟩

end
end AbsoluteGrothendieck.UnramifiedTowerOpen.TowerFormStabilizer
