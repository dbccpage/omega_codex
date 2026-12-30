import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Equidistribution.WeightZeroSystems
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerSpecialization.ValuationExtension
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerSpecialization.ResidueField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerSpecialization.GaloisGroup
import Gln.AnabelianGeometry.Foundations.Assembly.GoodReduction.TowerUp
import Gln.AnabelianGeometry.Foundations.Assembly.GoodReduction.Lift
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.InertiaAndParameters
noncomputable section
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
open PadicSections.B PadicSections.V IsLocalRing

theorem towerSpecialisationEqualChar_holds : PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.TowerSpecialisationEqualChar := by
  intro l Ω L A Fb A' _ _ _ _ _ _ _ _ _ _ O _ S R hl hS hl0
  have hlΩ : (l : Ω) ≠ 0 := by
    intro h
    rw [ringChar.spec, hS.2.2.2.2, ← ringChar.spec] at h
    exact hl0 h
  have hb : twBase Ω L A l := ⟨hS.1, R.Gr.fun_F, IsAlgClosure.isAlgClosed L, inferInstance, hl, hlΩ⟩
  have hb' : twBase (ResidueField O) Fb A' l :=
    ⟨hS.2.2.1, R.Gr.isFunField_reduction, IsAlgClosure.isAlgClosed Fb, inferInstance, hl, hl0⟩
  obtain ⟨w, hw⟩ := towerValuationUniqueExtension_of_unramified unramifiedTowerHasGoodReduction_holds trivial_inertia_iff_unramified l Ω L A Fb A' O S R hS hb hb'
  obtain ⟨r, h1, h2, h3⟩ := towerResidueMapSurjective_of_unramified unramifiedTowerHasGoodReduction_holds (unramifiedTowerLifts_of_functionLifting divisibleDivisorFunctionLifting_holds) trivial_inertia_iff_unramified
    l Ω L A Fb A' O S R hS hb hb' w hw
  obtain ⟨sp, hsp⟩ := towerGaloisGroupResidueIso_of_unramified unramifiedTowerHasGoodReduction_holds trivial_inertia_iff_unramified l Ω L A Fb A' O S R hS hb hb' w hw r h1 h2 h3
  exact ⟨w, r, sp, hw, h1, h2, fun x h => h3 x ⟨_, h⟩ rfl, fun σ a h => hsp σ a ⟨_, h⟩ rfl⟩

end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
