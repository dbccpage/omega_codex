import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.BdRNeighbourhoodMonotone
open PadicHodge
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem deRhamSmall_mono {κ κ' m m' : ℕ} {y : BdRPlusWithCoefficients p A} (h : IsSmallInDeRham p A κ' m' y) (h1 : κ ≤ κ') (h2 : m ≤ m') :
    IsSmallInDeRham p A κ m y := by
  obtain ⟨r, d, rfl⟩ := h
  refine ⟨(p : AinfWithCoefficients p A) ^ (m' - m) * r, xiD p A ^ (κ' - κ) * d, ?_⟩
  rw [map_mul, map_pow, map_natCast, ← pow_mul_pow_sub (p : BdRPlusWithCoefficients p A) h2, ← pow_mul_pow_sub (xiD p A) h1]
  ring

theorem deRhamSmall_neg {κ m : ℕ} {y : BdRPlusWithCoefficients p A} (h : IsSmallInDeRham p A κ m y) : IsSmallInDeRham p A κ m (-y) := by
  obtain ⟨r, d, rfl⟩ := h
  exact ⟨-r, -d, by rw [map_neg]; ring⟩

theorem deRhamSmall_sub_comm {κ m : ℕ} {y y' : BdRPlusWithCoefficients p A} (h : IsSmallInDeRham p A κ m (y - y')) : IsSmallInDeRham p A κ m (y' - y) := by
  simpa using deRhamSmall_neg h

end ArtinAllFieldsProofs.BdRNeighbourhoodMonotone
