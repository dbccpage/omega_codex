import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.FormsOfHomomorphisms.FormOfHomomorphism
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.KummerElementOrders.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Main

namespace AbsoluteGrothendieck.CrossedProductTowers.DE
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers
noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem forms_of_homomorphisms_statement_of_eta (hHy : EtaExistsUnique p) (hFld : EtaBoundByIndex p) (hGal : GaloisTheoryStatement p)
    (hPnt : Pnt_Cut p) : DifferentialOfPadicHom₄ p := by
  intro X A T V _ hV
  obtain ⟨m, g, hgi, hgs⟩ := exists_basis_logarithmic_forms hGal T V hV
  refine ⟨m, g, hgi, ?_, fun z hz => (hgs z).2 hz, ?_, fun l hl =>
    exists_logFormPullbackAt_of_isHom₇ hHy AbsoluteGrothendieck.GaussFieldAbelConverse.etaFormProperties_holds₂ hFld (AbsoluteGrothendieck.CrossedProductTowers.KU.kummerFunctionsExist_holds₇ p) (AbsoluteGrothendieck.CrossedProductTowers.KU.kummerFunctionOrder_holds₇ p) hGal hPnt T V hV m g hgi hgs l hl⟩
  · intro i b
    obtain ⟨O, hO⟩ := exists_place_comap_fixedField_eq T V b
    obtain ⟨ν, hν, -⟩ := ((hGal X A T.toPre0 V hV).2.2.2.2.2.1 O).2
    exact (((hgs (g i)).1 (Submodule.subset_span ⟨i, rfl⟩)) b O ν hO hν).1
  · intro i b O hO hν
    exact (((hgs (g i)).1 (Submodule.subset_span ⟨i, rfl⟩)) b O 1 hO hν).2 rfl

end
end AbsoluteGrothendieck.CrossedProductTowers.DE
