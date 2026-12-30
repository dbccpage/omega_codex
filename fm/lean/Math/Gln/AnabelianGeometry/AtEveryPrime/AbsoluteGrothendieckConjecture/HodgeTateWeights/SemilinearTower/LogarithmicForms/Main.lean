import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.LogarithmicForms.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.LogarithmicForms.Basic
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.LogarithmicForms.HomomorphismForm
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.KummerOrders.Main

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.R.LogarithmicForms
open AbsoluteGrothendieck.CrossedProductTowers (algClosureRootOfUnity IsPadicPower₃ LogFormPullbackAt)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem logarithmic_forms_of_homomorphisms_atEveryPrime (hHy : EtaExistsUnique p) (hFld : EtaBoundByIndex p) (hGal : GaloisTheoryStatementAtEveryPrime p)
    (hPnt : Pnt_Cut_atEveryPrime p) : HomDifferentialFormExistsAtEveryPrime p := by
  intro X A T V _ hV
  obtain ⟨m, g, hgi, hgs⟩ := exists_basis_logarithmic_forms₂_atEveryPrime hGal T V hV
  refine ⟨m, g, hgi, ?_, fun z hz => (hgs z).2 hz, ?_, fun l hl =>
    exists_logFormPullbackAt_of_isHom₈_atEveryPrime hHy AbsoluteGrothendieck.GaussFieldAbelConverse.etaFormProperties_holds₂ hFld (AbsoluteGrothendieck.CurveHodgeTateWeights.R.KummerOrders₂.kummerFunctionsExist_holds₈_atEveryPrime p) (AbsoluteGrothendieck.CurveHodgeTateWeights.R.KummerOrders₂.kummerFunctionOrder_holds₈_atEveryPrime p) hGal hPnt T V hV m g hgi hgs l hl⟩
  · intro i b
    obtain ⟨O, hO⟩ := exists_place_comap_fixed_field_eq_atEveryPrime T V b
    obtain ⟨ν, hν, -⟩ := ((hGal X A T.toPre0AtEveryPrime V hV).2.2.2.2.2.1 O).2
    exact (((hgs (g i)).1 (Submodule.subset_span ⟨i, rfl⟩)) b O ν hO hν).1
  · intro i b O hO hν
    exact (((hgs (g i)).1 (Submodule.subset_span ⟨i, rfl⟩)) b O 1 hO hν).2 rfl

end

end AbsoluteGrothendieck.CurveHodgeTateWeights.R.LogarithmicForms
