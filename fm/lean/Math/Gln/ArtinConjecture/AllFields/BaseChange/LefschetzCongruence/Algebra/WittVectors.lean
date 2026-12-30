import Mathlib
namespace ArtinAllFields.Tr
variable {p : ℕ} [hp : Fact p.Prime] {κ : Type} [Field κ] [CharP κ p] [PerfectRing κ p]

instance witt_complete : IsAdicComplete (IsLocalRing.maximalIdeal (WittVector p κ)) (WittVector p κ) := by
  rw [(WittVector.irreducible p).maximalIdeal_eq]; infer_instance

instance witt_charZero : CharZero (WittVector p κ) := by
  obtain h | ⟨q, hq, _⟩ := CharP.exists' (WittVector p κ)
  · exact h
  have : (q : κ) = 0 := by rw [← map_natCast (WittVector.constantCoeff (p := p)), CharP.cast_eq_zero, map_zero]
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp.out hq.out).1 ((CharP.cast_eq_zero_iff κ p q).1 this)
  exact absurd (CharP.cast_eq_zero _ p) (WittVector.p_nonzero p κ)

end ArtinAllFields.Tr
