import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.UnipotentFixedVector
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCM.LocalConditions
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCM.TameCharacterRoots
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCM.DiamondOperators

noncomputable section
namespace LocalGlobalTorsion.T

theorem distinctConjugateCharacters_of_galoisFamilyExists (hcore : T.Core) (hgf : T.GaloisFamilyExists) (hadm : T.AdmEx) (hgu1 : T.GaloisIwahoriU1EigenvectorWeilRep) (_hcft : T.RayClassGaloisCharacters) (_hq : T.QuoOf) : DistinctConjugateCharacters :=
  UnipotentFixedVector₂.distinctConjugateCharacters_of_residualDiagonal hcore hgf hadm hgu1 local_galois_field_holds local_galois_character_holds local_galois_inertia_holds localCondition_weight_holds local_galois_cyclotomic_holds cyclotomicUnitValues_holds localConditionAtS_holds local_galois_tame_holds place_over_prime_holds
    inertia_normal_holds diagonal_entries_holds

end LocalGlobalTorsion.T
