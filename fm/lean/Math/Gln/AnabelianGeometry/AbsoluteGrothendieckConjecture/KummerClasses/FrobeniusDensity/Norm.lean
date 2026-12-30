import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.FrobeniusDensity.RamificationStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.ResidueCongruences.PrimeBelow
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.FrobeniusDensity₃
open NumberField IsDedekindDomain

theorem fr_norm : NormOfPrimeOver := by
  intro k K _ _ _ _ _ q w hw hl
  have := q.isMaximal
  exact (Ideal.absNorm_pow_inertiaDeg q.asIdeal w).symm

theorem fr_down : DegreeOnePrimeBelow := by
  intro k K _ _ _ _ _ w hw
  obtain ⟨v, h1, h2, -⟩ := ResidueCongruences.residueCongruence_primeBelow_holds k K (algebraMap k K) w hw
  exact ⟨v, by change Nat.Prime _; rw [h2]; exact hw, h1.symm, h2⟩
end AbsoluteGrothendieck.DegreeOnePrimeRigidity.FrobeniusDensity₃
