import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.CappedGroups.HomomorphismForm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.CappedGroups.KummerOrder

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.DE
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers
noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem homomorphismFormsExist_of_eta_of_galois (hHy : EtaExistsUnique p) (hFld : EtaBoundByIndex p) (hGal : GaloisTheoryStatement p)
    (hPnt : Pnt_Cut p) : HomomorphismFormsExist p := by
  intro X A T V _ hV
  obtain ⟨m, g, hgi, hgs⟩ := exists_basis_forms_with_log_poles hGal T V hV
  refine ⟨m, g, hgi, ?_, fun z hz => (hgs z).2 hz, ?_, fun l hl =>
    exists_logFormPullbackAt_of_hom hHy AbsoluteGrothendieck.GaussFieldAbelConverse.etaFormProperties_holds₂ hFld (AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.KU.kummerFunctionsExist_holds₆ p) (AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.KU.kummerFunctionOrder_holds₆ p) hGal hPnt T V hV m g hgi hgs l hl⟩
  · intro i b
    obtain ⟨O, hO⟩ := exists_place_over_fixed_field_place T V b
    obtain ⟨ν, hν, -⟩ := ((hGal X A T.toPre0 V hV).2.2.2.2.2.1 O).2
    exact (((hgs (g i)).1 (Submodule.subset_span ⟨i, rfl⟩)) b O ν hO hν).1
  · intro i b O hO hν
    exact (((hgs (g i)).1 (Submodule.subset_span ⟨i, rfl⟩)) b O 1 hO hν).2 rfl

end
end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.DE
end
