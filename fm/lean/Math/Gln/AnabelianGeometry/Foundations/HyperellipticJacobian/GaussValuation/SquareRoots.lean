import Mathlib

noncomputable section

open Polynomial

namespace PadicSections
namespace J

theorem sqrt_of_frac {R L : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field L] [Algebra R L] [IsFractionRing R L] (f : R) (r : L)
    (h : r ^ 2 = algebraMap R L f) : ∃ s : R, s ^ 2 = f := by
  have hi : IsIntegral R r := by
    refine ⟨X ^ 2 - C f, monic_X_pow_sub_C _ two_ne_zero, ?_⟩
    simp [eval₂_sub, h]
  obtain ⟨s, hs⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  refine ⟨s, IsFractionRing.injective R L ?_⟩
  rw [map_pow, hs, h]

theorem not_sq_of_squarefree_of_natDegree_pos {k : Type*} [Field k] (h s : k[X]) (hsq : Squarefree h)
    (hd : 1 ≤ h.natDegree) (hs : s ^ 2 = h) : False := by
  have hu : IsUnit s := hsq s ⟨1, by rw [← hs]; ring⟩
  have h0 : s.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
  rw [← hs, natDegree_pow, h0] at hd
  omega

end J
end PadicSections

end
