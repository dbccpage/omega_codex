import Mathlib
set_option autoImplicit false
open IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.LocalCompletionFlat

theorem rel_of_flat {A M : Type} [CommRing A] [CommRing M] (G : A →+* M) (hG : G.Flat)
    {ι : Type} [Fintype ι] (w : ι → A) (xx : ι → M) (h : ∑ i, G (w i) * xx i = 0) :
    ∃ (k : ℕ) (d : ι → Fin k → A) (y : Fin k → M),
      (∀ i, xx i = ∑ j, G (d i j) * y j) ∧ ∀ j, ∑ i, w i * d i j = 0 := by
  let _ := G.toAlgebra
  have hfl : Module.Flat A M := hG
  have h' : ∑ i, w i • xx i = 0 := by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using h
  obtain ⟨k, d, y, h1, h2⟩ := @Module.Flat.isTrivialRelation_of_sum_smul_eq_zero A M _ _ _ hfl ι _ w xx h'
  exact ⟨k, d, y, fun i => by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using h1 i, h2⟩

theorem flat_of_rel {R M : Type} [CommRing R] [CommRing M] (F : R →+* M)
    (H : ∀ (l : ℕ) (f : Fin l → R) (x : Fin l → M), ∑ i, F (f i) * x i = 0 →
      ∃ (k : ℕ) (a : Fin l → Fin k → R) (y : Fin k → M),
        (∀ i, x i = ∑ j, F (a i j) * y j) ∧ ∀ j, ∑ i, f i * a i j = 0) : F.Flat := by
  let _ := F.toAlgebra
  show Module.Flat R M
  refine Module.Flat.of_forall_isTrivialRelation fun {l f x} h => ?_
  have h' : ∑ i, F (f i) * x i = 0 := by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using h
  obtain ⟨k, a, y, h1, h2⟩ := H l f x h'
  exact ⟨k, a, y, fun i => by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using h1 i, h2⟩

theorem vec_mem_smul_top {M : Type} [CommRing M] (I : Ideal M) {l : ℕ} (w : Fin l → M)
    (hw : ∀ i, w i ∈ I) : w ∈ I • (⊤ : Submodule M (Fin l → M)) := by
  have : w = ∑ i, w i • (Pi.single i 1 : Fin l → M) := by
    ext j; simp [Pi.single_apply]
  rw [this]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (hw i) trivial

theorem map_pow_le {R M : Type} [CommRing R] [CommRing M] [IsLocalRing R] [IsLocalRing M]
    (F : R →+* M) [IsLocalHom F] (n : ℕ) (r : R) (hr : r ∈ maximalIdeal R ^ n) :
    F r ∈ maximalIdeal M ^ n := by
  have h1 : (maximalIdeal R).map F ≤ maximalIdeal M := by
    rw [Ideal.map_le_iff_le_comap]
    intro z hz
    simp only [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff] at hz ⊢
    exact fun hu => hz (isUnit_of_map_unit F z hu)
  have := Ideal.mem_map_of_mem F hr
  rw [Ideal.map_pow] at this
  exact Ideal.pow_right_mono h1 n this

end ArtinGaloisProofs.LocalCompletionFlat
