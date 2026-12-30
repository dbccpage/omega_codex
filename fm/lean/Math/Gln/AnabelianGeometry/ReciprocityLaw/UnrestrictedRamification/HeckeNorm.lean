import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.EmbeddingExtension

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong.Hecke
open Module

variable {K F C I : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Field C] [CharZero C]
  [Fintype I]

theorem norm_apply_pow (τ : K →+* F) (x : K) :
    Algebra.norm ℚ (τ x) ^ finrank ℚ K = Algebra.norm ℚ x ^ finrank ℚ F := by
  let _ := τ.toAlgebra
  rw [← Algebra.norm_norm (S := K), ← τ.algebraMap_toAlgebra, Algebra.norm_algebraMap, map_pow,
    ← pow_mul', finrank_mul_finrank]

theorem exists_complex_extension (j : C →+* ℂ) (e : F →+* C) (φ : F →+* ℂ) :
    ∃ ι : C →+* ℂ, ∀ y, ι (e y) = φ y := by
  let _ := e.toAlgebra
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ C
  exact (ProPGrothendieck.IR.SingleIrreducibleLayer.hp_ext hs (hs.1.map' (f := j.toRatAlgHom) j.injective) φ).imp fun _ h => h.1

theorem pow_finrank_eq_of_norm_prod (j : C →+* ℂ) (τ : I → K →+* C) (b : I → ℕ) (x : K) {r : ℝ}
    (h : ∀ ι : C →+* ℂ, ‖ι (∏ i, τ i x ^ b i)‖ = r) :
    r ^ finrank ℚ K = |(Algebra.norm ℚ x : ℝ)| ^ ∑ i, b i := by
  obtain ⟨F, _, _, e, κ, hκ⟩ : ∃ (F : Type) (_ : Field F) (_ : NumberField F) (e : F →+* C)
      (κ : I → K →+* F), ∀ i, e (κ i x) = τ i x :=
    ⟨IntermediateField.normalClosure ℚ K C, inferInstance,
      { to_finiteDimensional := normalClosure.is_finiteDimensional ℚ K C }, algebraMap _ _,
      fun i => (τ i).codRestrict _ fun y => (τ i).toRatAlgHom.fieldRange_le_normalClosure ⟨y, rfl⟩,
      fun _ => rfl⟩
  have hφ (φ : F →ₐ[ℚ] ℂ) : ‖φ (∏ i, κ i x ^ b i)‖ = r := by
    obtain ⟨ι, hι⟩ := exists_complex_extension j e φ
    simpa only [← hκ, map_prod, map_pow, hι, RingHom.coe_coe] using h ι
  have hr := congrArg norm (Algebra.norm_eq_prod_embeddings ℚ ℂ (∏ i, κ i x ^ b i))
  simp only [norm_prod, hφ, Finset.prod_const, Finset.card_univ, AlgHom.card, eq_ratCast,
    Complex.norm_ratCast] at hr
  have hx : Algebra.norm ℚ (∏ i, κ i x ^ b i) ^ finrank ℚ K =
      (Algebra.norm ℚ x ^ finrank ℚ F) ^ ∑ i, b i := by
    rw [map_prod, ← Finset.prod_pow, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ => by rw [map_pow, pow_right_comm, norm_apply_pow]
  have h0 : 0 ≤ r := h j ▸ norm_nonneg _
  rw [← pow_left_inj₀ (by positivity) (by positivity) (finrank_pos (R := ℚ) (M := F)).ne',
    pow_right_comm, ← hr, ← abs_pow, ← Rat.cast_pow, hx, pow_right_comm]
  simp

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong.Hecke
