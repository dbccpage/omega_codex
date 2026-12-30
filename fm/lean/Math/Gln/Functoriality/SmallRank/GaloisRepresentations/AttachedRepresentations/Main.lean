import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.TensorAdequate
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.ChebotarevElement
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.DivisionPlaces
import Gln.Functoriality.SmallRank.NumberFields.Towers.CyclotomicTotallyRamified
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.Main
import Gln.Functoriality.SmallRank.NumberFields.Towers.QuadraticSteps
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.TypesUnderTwists
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SphericalDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.InertialTypes
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SplitSatakeParameters
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.ClozelConjugation
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Existence
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.TowerBaseChange
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Congruences
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.SupercuspidalBaseChange
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.MonomialIrreducibility
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.DeRhamCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.CrystallineTensorProducts
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.TameCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrescribedQuadraticCharacter

namespace PolarisedDeformation
structure IsobaricInputs : Prop where
  smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne
  glob : BaseChangeAndInduction.Glob
  exp : BaseChangeAndInduction.LocalExponentBounds
  wops : BaseChangeAndInduction.WeakLiftFormalProperties
  p1 : BaseChangeAndInduction.P1
  locN : BaseChangeAndInduction.WeakLiftNonSplitProperties
  bc : BaseChangeAndInduction.BCw
  ai : BaseChangeAndInduction.AIw
  locS : BaseChangeAndInduction.WeakLiftSplitExactness
  locBC : BaseChangeAndInduction.LocalBaseChangeOfSupports
  inf : BaseChangeAndInduction.InfinitesimalCharacterOfLifts
  desc : BaseChangeAndInduction.Desc
  locBC2 : BaseChangeAndInduction.LocBC2
  supercuspidalGlobalisation₃ : BaseChangeAndInduction.SupercuspidalGlobalisation
theorem inS (a : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (b : BaseChangeAndInduction.Glob) (c : BaseChangeAndInduction.LocalExponentBounds) (d : BaseChangeAndInduction.WeakLiftFormalProperties) (e : BaseChangeAndInduction.P1) (f : BaseChangeAndInduction.WeakLiftNonSplitProperties)
    (g : BaseChangeAndInduction.BCw) (h : BaseChangeAndInduction.AIw) (i : BaseChangeAndInduction.WeakLiftSplitExactness) (j : BaseChangeAndInduction.LocalBaseChangeOfSupports) (k : BaseChangeAndInduction.InfinitesimalCharacterOfLifts) (l : BaseChangeAndInduction.Desc) (m : BaseChangeAndInduction.LocBC2)
    (n : BaseChangeAndInduction.SupercuspidalGlobalisation) : IsobaricInputs := ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n⟩
theorem flMain : K.Fl := K.fl AutomorphicTensorProduct.fl.quad
theorem irrTMain : H.IrreducibleOverCyclotomic := H.irrT ha.cycTot
theorem eltMain (h : TameTaylorWilesSystems.T.FontaineLaffailleTameWeights) : H.FrobeniusPlaceWithCharpoly := H.elt ha.cycTot h
namespace IsobaricInputs
variable (I : IsobaricInputs)
include I
theorem sp : da.Sp := ⟨I.smo, I.glob, I.exp, I.wops, I.p1, I.locN, I.bc, I.ai, I.locS, I.locBC, I.inf⟩
theorem lo : K.Lo := K.lo I.glob I.exp I.sp I.locBC2 flMain I.supercuspidalGlobalisation₃
theorem up : K.Up := K.up I.sp I.locBC2 I.lo
theorem baseChangeExists_holds : K.BaseChangeExistsAlongTower := K.baseChangeExists_of_descent I.glob I.bc I.desc
theorem baseChangeSupercuspidalSplit_holds : K.BaseChangeSupercuspidalSplit := K.baseChangeSupercuspidalSplit_of_places I.glob I.bc AutomorphicTensorProduct.fl.places
theorem kill : K.Kill := K.kill I.sp I.locBC2 flMain I.up
theorem attachedRepresentation_of_galois (g : GaloisRepresentationAtSplitPlace) : K.At := K.«at» I.smo g
theorem gt (g : GaloisRepresentationAtSplitPlace) : K.InertialTypeCompatibility :=
  K.gt I.sp I.locBC2 flMain (I.attachedRepresentation_of_galois g) I.up I.baseChangeSupercuspidalSplit_holds (hu.satSp I.sp) (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂)
theorem gal2 (g : GaloisRepresentationAtSplitPlace) : K.GaloisCompatibilityAwayFromEll :=
  K.gal2 (I.attachedRepresentation_of_galois g) I.up I.baseChangeSupercuspidalSplit_holds (I.gt g) K.tyIrr flMain I.lo g (hu.satSp I.sp) AutomorphicTensorProduct.fl.quad
end IsobaricInputs
end PolarisedDeformation
