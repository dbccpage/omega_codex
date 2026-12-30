import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerForms.HomomorphismForm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerForms.KummerOrder

section

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.DE
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers
noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem homomorphismFormsExist_of_eta_of_galois₂ (hHy : EtaExistsUnique p) (hFld : EtaBoundByIndex p) (hGal : GaloisTheoryStatement p)
    (hPnt : Pnt_Cut p) : HomomorphismFormsExist₂ p := by
  intro X A T V _ hV
  obtain ⟨m, g, hgi, hgs⟩ := exists_basis_log_pole_forms hGal T V hV
  refine ⟨m, g, hgi, ?_, fun z hz => (hgs z).2 hz, ?_, fun l hl =>
    exists_logFormPullbackAt_of_isHom₉ hHy AbsoluteGrothendieck.GaussFieldAbelConverse.etaFormProperties_holds₂ hFld (AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.KU.kummerFunctionsExist_holds₉ p) (AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.KU.kummerFunctionOrder_holds₉ p) hGal hPnt T V hV m g hgi hgs l hl⟩
  · intro i b
    obtain ⟨O, hO⟩ := exists_place_over_fixedField_place₄ T V b
    obtain ⟨ν, hν, -⟩ := ((hGal X A T.toPre0 V hV).2.2.2.2.2.1 O).2
    exact (((hgs (g i)).1 (Submodule.subset_span ⟨i, rfl⟩)) b O ν hO hν).1
  · intro i b O hO hν
    exact (((hgs (g i)).1 (Submodule.subset_span ⟨i, rfl⟩)) b O 1 hO hν).2 rfl

end
end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.DE
end
