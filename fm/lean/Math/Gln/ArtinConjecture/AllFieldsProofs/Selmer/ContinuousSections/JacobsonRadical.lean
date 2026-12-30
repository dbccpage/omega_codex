import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LocalSurjectionJacobsonRadical
open IsLocalRing

theorem map_max_jacobson {P V : Type} [CommRing P] [CommRing V] [IsLocalRing P] (φ : P →+* V)
    (hφ : Function.Surjective φ) : ∀ a ∈ maximalIdeal P, φ a ∈ Ring.jacobson V := by
  intro a ha
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_bot]
  intro y
  obtain ⟨b, rfl⟩ := hφ y
  have hu : IsUnit (a * b + 1) := by
    by_contra h
    have h1 : a * b + 1 ∈ maximalIdeal P := h
    have h2 := sub_mem h1 (Ideal.mul_mem_right b _ ha)
    rw [add_sub_cancel_left] at h2
    exact (maximalIdeal.isMaximal P).ne_top ((Ideal.eq_top_iff_one _).2 h2)
  have := hu.map φ
  simpa using this

end ArtinAllFieldsProofs.LocalSurjectionJacobsonRadical
