import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.FieldStatements
import Gln.AnabelianGeometry.Foundations.FieldTheory.RootsOfUnityDegrees.Characteristic
import Gln.AnabelianGeometry.Foundations.FieldTheory.RootsOfUnityDegrees.FiniteRootsField
import Gln.AnabelianGeometry.Foundations.FieldTheory.RootsOfUnityDegrees.LiftingTheExponent

noncomputable section

namespace PadicSections
namespace G

theorem primePowersDvdDegrees_holds : PrimePowersDvdDegrees := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hR k
  have hp : p.Prime := Fact.out
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  have h0 := natCast_prime_eq_zero p l D hR
  have : CharP D.Om p := (CharP.charP_iff_prime_eq_zero hp).2 h0
  obtain ⟨c, hc⟩ := exists_pow_sub_dvd_of_pow_dvd_pow_sub_one p l hp hl hpl
  obtain ⟨z, hz⟩ := hR.2.1.1 (k + c)
  obtain ⟨n, hn1, hcard, hdvd⟩ := card_rootsField_eq_pow_and_dvd_sub_one D.Om p l (k + c) hl hpl z hz
  refine ⟨k + c, ?_⟩
  have hab : (HE.abOf p l D (k + c) : ℕ) = n := by
    unfold HE.abOf HE.Qb
    rw [hcard, Nat.log_pow hp.one_lt, Nat.toPNat'_coe, if_pos (by omega)]
  have := hc n (by omega) (k + c) hdvd
  rw [Nat.add_sub_cancel] at this
  rw [hab]
  exact this

end G
end PadicSections

end
