import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.Statement
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Block.SupportsClosed
import Gln.ArtinConjecture.AllFieldsProofs.Assembly.Automorphy.Main
import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.CharacteristicZeroChains.CongruenceSubgroupFiniteness
import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.CharacteristicZeroChains.FiniteArithmeticHomology
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Assembly.ConstantLift
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Assembly.PatchedOccurrence
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.ArithmeticHypotheses.TotallyComplex
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.ArithmeticHypotheses.UnramifiedAwayFromP
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.SatakeParameters.IsobaricSum
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.SatakeParameters.Unitarity
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.SatakeParameters.Twist
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.SatakeParameters.CuspForm
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.SatakeParameters.Cardinality
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.SatakeParameters.Frobenius
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.SatakeParameters.ElementarySymmetric
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy
open ArtinSoluble ArtinSoluble.L Gal
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {𝔫 : Sh.Num D.K} (V : An.Block D 𝔫) {S : D.K.Lev}

theorem aut_of_mem (deep : S.IsDeep) (𝒱' : Loc.Weight D.N) (δ : Chars D (PadicAlgCl p)) (x) (hx : IsLiftQ x)
    (unr : ∀ g ∈ inertiaOff D.K.G (pPlaces p), x g = 1)
    (wt : ∀ v g, g.1.1 ∈ v.1.1.place.I → ∀ i, δ v g i = toQ (D.K.ε g.1) ^ if up v.1.1 then D.h i else -D.h i)
    (h : V.Ψ S 𝒱' δ x 0) : Aut D x :=
  ArtinAllFieldsProofs.EfAuto.assemble ArtinAllFieldsProofs.EfAuto.frameLift_holds ArtinAllFieldsProofs.EfAuto.occurringLiftIsPresent_holds ThetaMeasures.EfAuto.AutomorphyAssembly.step12
    ThetaMeasures.EfAuto.AutomorphyAssembly.step34 ArtinAllFieldsProofs.EfAuto.settingFieldTotallyComplex_holds ArtinAllFieldsProofs.EfAuto.unrOff_holds
    (ArtinAllFieldsProofs.EfAuto.step5J_holds ArtinAllFieldsProofs.EfAuto.s5Unit_holds ArtinAllFieldsProofs.EfAuto.s5Twist_holds ArtinAllFieldsProofs.EfAuto.s5Form_holds
      ArtinAllFieldsProofs.EfAuto.s5Card_holds ArtinAllFieldsProofs.EfAuto.s5Frob_holds ArtinAllFieldsProofs.EfAuto.s5Esymm_holds)
    (ThetaMeasures.EfAuto.CharacteristicZeroChains.w3Arith_holds ThetaMeasures.EfAuto.ArithmeticHomologyFiniteness.finiteArithW) V deep 𝒱' δ x hx unr wt h

end ArtinAllFields.EF.EveryFieldAutomorphy
