import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.RRegular5
open IsLocalRing

theorem exists_dim (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    ∃ n : ℕ, ringKrullDim R = n := by
  rw [← maximalIdeal_height_eq_ringKrullDim]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (maximalIdeal R).height = n :=
    ENat.ne_top_iff_exists.1 (((maximalIdeal R).height_le_spanFinrank (maximalIdeal.isMaximal R).ne_top).trans_lt (ENat.natCast_lt_top _)).ne |>.imp fun _ h => h.symm
  exact ⟨n, by rw [hn]; rfl⟩

variable {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]

theorem map_ne_top [Algebra A B] [IsLocalHom (algebraMap A B)] : (maximalIdeal A).map (algebraMap A B) ≠ ⊤ :=
  fun h => (maximalIdeal.isMaximal B).ne_top (eq_top_iff.2 (h ▸ ((local_hom_TFAE (algebraMap A B)).out 1 3).1 (inferInstance : IsLocalHom (algebraMap A B))))

theorem map_le [Algebra A B] [IsLocalHom (algebraMap A B)] :
    (maximalIdeal A).map (algebraMap A B) ≤ maximalIdeal B :=
  ((local_hom_TFAE (algebraMap A B)).out 1 3).1 (inferInstance : IsLocalHom (algebraMap A B))

theorem comap_eq_maximalIdeal_aux [Algebra A B] [IsLocalHom (algebraMap A B)] :
    (maximalIdeal B).comap (algebraMap A B) = maximalIdeal A :=
  ((local_hom_TFAE (algebraMap A B)).out 1 5).1 (inferInstance : IsLocalHom (algebraMap A B))

theorem dim_add_fibre [IsNoetherianRing A] [IsNoetherianRing B] [Algebra A B] [IsLocalHom (algebraMap A B)]
    [Module.Flat A B] [IsLocalRing (B ⧸ (maximalIdeal A).map (algebraMap A B))] :
    ringKrullDim A + ringKrullDim (B ⧸ (maximalIdeal A).map (algebraMap A B)) = ringKrullDim B := by
  have : (maximalIdeal B).LiesOver (maximalIdeal A) :=
    ⟨(comap_eq_maximalIdeal_aux (A := A) (B := B)).symm⟩
  have h := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal A) (P := maximalIdeal B)
  have e : (maximalIdeal B).map (Ideal.Quotient.mk ((maximalIdeal A).map (algebraMap A B))) =
      maximalIdeal (B ⧸ (maximalIdeal A).map (algebraMap A B)) := by
    refine IsLocalRing.eq_maximalIdeal (Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective ?_)
    rw [Ideal.mk_ker]
    exact map_le
  rw [e] at h
  rw [← maximalIdeal_height_eq_ringKrullDim (R := A), ← maximalIdeal_height_eq_ringKrullDim (R := B),
    ← maximalIdeal_height_eq_ringKrullDim (R := B ⧸ _), h]
  rfl

end ArtinAllFieldsProofs.RRegular5
