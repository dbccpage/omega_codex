import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.DivisorCounting.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.ZetaFunction.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.FrobeniusAutomorphism.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.FiniteFieldRank.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.Specialisation.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.ReducedBasis.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.CharacteristicZero.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.UnramifiedProPExtension.Generators

namespace AbsoluteGrothendieck.ClassGroupPTorsion

theorem newton_eulerProductLogDeriv_holds : NewtonEulerProductLogDeriv := zn
theorem classesOnLine_holds₂ : ClassesStatement := zc
theorem pRankBoundOfDivisorCount_holds : PRankBoundOfDivisorCount := pRankBoundOfDivisorCount_of_newtonEulerProduct zn zc
theorem riemannRochLargeDegree_holds₂ : RiemannRochLargeDegreeAnyChar := C.rrs
theorem frobeniusTheoremCyclic_holds₂ : FrobeniusStatement := fr
theorem picardPRankBoundFiniteField_holds : PicardPRankBoundFiniteFieldClosure := pf fr pRankBoundOfDivisorCount_holds
theorem degreePreservingSpecialization_holds : DegreePreservingSpecialization := sp

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M]
  [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]

theorem adaptedBasisExists_holds : AdaptedBasisExists₂ k M := nb k M
theorem w79_Loc : EigenbasisWeightCount p k M := fun _ _ hw hf hp => lo_main p hw hf hp
theorem picardClassesAndDivisors_holds : PicardGroupStatement p k M := pc p k M sp picardPRankBoundFiniteField_holds (adaptedBasisExists_holds k M) (w79_Loc p k M)
theorem w79_Kum : KummerStatement p k M := ku2 (picardClassesAndDivisors_holds p k M)
theorem unramifiedQuotientGenusBound_holds₃ : QuotientBoundByGenus p k M := gg (w79_Kum p k M)

end AbsoluteGrothendieck.ClassGroupPTorsion
