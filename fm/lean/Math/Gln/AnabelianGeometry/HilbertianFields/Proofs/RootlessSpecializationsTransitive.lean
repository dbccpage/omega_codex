import Gln.AnabelianGeometry.HilbertianFields.SpecializationStatements
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs
open Polynomial

theorem rootless_specializations_transitive : HilbertianFields.RootlessSpecializationsTransitive := by
  intro K R S T _ _ _ _ _ _ _ _ _ h1 h2 H g hg hH
  classical
  have hd : ∀ h : R[X], ∃ d : R, h ∈ H → d ≠ 0 ∧ ∃ a b : R[X], a * h + b * derivative h = C d := by
    intro h
    by_cases hh : h ∈ H
    · obtain ⟨a, b, d, hd, e⟩ := (hH h hh).2.1
      exact ⟨d, fun _ => ⟨hd, a, b, e⟩⟩
    · exact ⟨0, fun h' => absurd h' hh⟩
  choose d hd using hd
  obtain ⟨φ, hφ, hr⟩ := h1 H (g * ∏ h ∈ H, d h) (mul_ne_zero hg (Finset.prod_ne_zero_iff.2 fun h hh => (hd h hh).1)) hH
  rw [map_mul, map_prod] at hφ
  have hφg : φ g ≠ 0 := left_ne_zero_of_mul hφ
  have hφd : ∀ h ∈ H, φ (d h) ≠ 0 := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hφ)
  obtain ⟨ψ, hψ, hs⟩ := h2 (H.image (Polynomial.map φ.toRingHom)) (φ g) hφg (by
    intro h' hh'
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hh'
    obtain ⟨a, b, e⟩ := (hd h hh).2
    refine ⟨(hH h hh).1.map _, ⟨a.map φ.toRingHom, b.map φ.toRingHom, φ (d h), hφd h hh, ?_⟩, hr h hh⟩
    have := congrArg (Polynomial.map φ.toRingHom) e
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, ← derivative_map] at this
    exact this)
  refine ⟨ψ.comp φ, hψ, fun h hh x => ?_⟩
  have := hs _ (Finset.mem_image_of_mem _ hh) x
  rw [Polynomial.map_map] at this
  exact this

end HilbertianFields.HilbertianProofs
