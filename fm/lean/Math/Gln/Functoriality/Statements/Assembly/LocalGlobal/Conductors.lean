import Gln.Functoriality.Statements.LocalFields.ArtinConductor.Main
import Gln.Functoriality.Statements.PadicGroups.NewVector.SphericalWhittaker
import Gln.Functoriality.Statements.LocalFields.WeilDeligneConductor.GlobalModel
import Gln.Functoriality.Statements.LocalFields.WeilDeligneConductor.UltrametricFunction
import Gln.Functoriality.Statements.LocalFields.WeilDeligneConductor.TraceSum
import Gln.Functoriality.Statements.LocalFields.WeilDeligneConductor.InertiaField
import Gln.Functoriality.Statements.PadicGroups.NewVector.RankOne
import Gln.Functoriality.Statements.LocalFields.WeilDeligneConductor.ConductorFunction
import Gln.Functoriality.Statements.PadicGroups.NewVector.Main
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
namespace WeilDeligneDictionary
theorem kSum' : ArtinConductorSumComparison := kSum kRam EpsilonArtinConductor.ramificationGroupProperties_holds
theorem condZero' : CondZero := condZero kMod kSum' inertiaThroughFiniteExtension_holds kDet
theorem conductorS (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) : ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → Conductor ε :=
  conductor (LocalCorrespondence.MOD_of_supercuspidalCorrespondenceExists S) EpsilonArtinConductor.epsilonExponentArtinConductor_holds₂ kMod kSum' inertiaThroughFiniteExtension_holds kPsi kDet kLev
theorem levelEx : LevelEx := fun x D => (LocalCorrespondence.Fin0.modelNonempty_holds x).elim fun M => ⟨_, (kLev x M D.ψ D.cont D.ne).1⟩
theorem conductorsS (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) : Conductors := ⟨condZero', levelEx, fun a ε r h =>
  ⟨conductorS S a ε r h, newVector S (LocalCorrespondence.MOD_of_supercuspidalCorrespondenceExists S) (GenericNewVector.newVector_of_supercuspidal_correspondence S) newOne kLev (conductorS S) a ε r h⟩⟩
theorem condFunS (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) : CondFun := condFun (LocalCorrespondence.local_langlands_of_supercuspidal_correspondence S).2.2.1 kLev condZero' (conductorS S)
end WeilDeligneDictionary
