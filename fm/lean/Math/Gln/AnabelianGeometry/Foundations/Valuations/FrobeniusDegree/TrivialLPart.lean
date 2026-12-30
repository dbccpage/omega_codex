import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusDegree.Statement
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.Main02
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.DegenerateKummerCase.FieldSizes
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.Characteristic

noncomputable section

namespace PadicSections
namespace G

open HE

theorem kummerVanishingTrivialPart_holds : KummerVanishingTrivialPart := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKO m b hb h hh hh0 hKa g hg _
  have hp : p.Prime := Fact.out
  have : CharP D.Om p :=
    (CharP.charP_iff_prime_eq_zero hp).2 (datum_natCast_char_eq_zero (ka := ka) D hR)
  have hQ := (prime_pow_dvd_Qb_sub_one p l D hp hl hpl hR.2.1 b hb).1
  have hker : kummerKerAtLevel p l D m h g b := (kummerKerAtLevel_iff p l D m h g).1 (hKa g hg) b hb
  have hpow := (kummerKerIffCharacterPow_holds p l hp hl hpl ka K hK D hR io ch hKO m b hb h hh hh0 g hg).1 hker
  refine ⟨(Qb l D b - 1) / l ^ padicValNat l (Qb l D b - 1), ?_, by rw [div_one]; exact hpow⟩
  have hc := Nat.coprime_ordCompl hl (Nat.pos_iff_ne_zero.1 hQ)
  rw [Nat.factorization_def _ hl] at hc
  exact hc.symm

end G
end PadicSections

end
