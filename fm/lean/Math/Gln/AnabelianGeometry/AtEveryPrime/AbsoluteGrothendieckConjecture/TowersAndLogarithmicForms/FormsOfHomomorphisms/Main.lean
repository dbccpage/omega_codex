import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.FormsOfHomomorphisms.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.FormsOfHomomorphisms.LogarithmicForms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.FormsOfHomomorphisms.FormOfHomomorphism
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.KummerElementOrders.Main

namespace AbsoluteGrothendieck.CrossedProductTowers.DE
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem forms_of_homomorphisms_statement_of_eta_atEveryPrime (hHy : EtaExistsUnique p) (hFld : EtaBoundByIndex p) (hGal : GaloisTheoryStatementAtEveryPrime p)
    (hPnt : Pnt_Cut_atEveryPrime p) : DifferentialOfPadicHom₄AtEveryPrime p := by
  intro X A T V _ hV
  obtain ⟨m, g, hgi, hgs⟩ := exists_basis_logarithmic_forms_atEveryPrime hGal T V hV
  refine ⟨m, g, hgi, ?_, fun z hz => (hgs z).2 hz, ?_, fun l hl =>
    exists_logFormPullbackAt_of_isHom₇_atEveryPrime hHy AbsoluteGrothendieck.GaussFieldAbelConverse.etaFormProperties_holds₂ hFld (AbsoluteGrothendieck.CrossedProductTowers.KU.kummerFunctionsExist_holds₇_atEveryPrime p) (AbsoluteGrothendieck.CrossedProductTowers.KU.kummerFunctionOrder_holds₇_atEveryPrime p) hGal hPnt T V hV m g hgi hgs l hl⟩
  · intro i b
    obtain ⟨O, hO⟩ := exists_place_comap_fixedField_eq_atEveryPrime T V b
    obtain ⟨ν, hν, -⟩ := ((hGal X A T.toPre0AtEveryPrime V hV).2.2.2.2.2.1 O).2
    exact (((hgs (g i)).1 (Submodule.subset_span ⟨i, rfl⟩)) b O ν hO hν).1
  · intro i b O hO hν
    exact (((hgs (g i)).1 (Submodule.subset_span ⟨i, rfl⟩)) b O 1 hO hν).2 rfl

end

end AbsoluteGrothendieck.CrossedProductTowers.DE
