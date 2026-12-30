import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.SmallAlgebraicIntegers.FiniteFamilies

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {n g : ℕ} {K : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] {X : GalRep K n}
  {Rel : (ℂ ≃+* ℂ) → ℕ → Matrix (Fin n) (Fin n) ℤ → Prop}

theorem exists_linearIndependent_integers_norm_le (L L' : Type) [Field L] [Field L'] [NumberField L] [NumberField L']
    [Algebra L L'] {H : ℝ} (h : ⊤ ≤ Submodule.span ℚ
      {t : L' | IsIntegral ℤ t ∧ 0 ≤ H ∧ ∀ σ : L' →+* ℂ, ‖σ t‖ ≤ H}) :
    ∃ ω : Module.Free.ChooseBasisIndex ℤ (𝓞 L) → 𝓞 L,
      LinearIndependent ℚ (fun b => (ω b : L)) ∧
        ∀ b (σ : L →+* ℂ), ‖σ (ω b)‖ ≤ Module.finrank ℚ L' * H := by
  set S : Set L := {t | IsIntegral ℤ t ∧ ∀ σ : L →+* ℂ, ‖σ t‖ ≤ Module.finrank ℚ L' * H}
  have hS : ⊤ ≤ Submodule.span ℚ S := by
    intro x _
    obtain ⟨y, rfl⟩ := Algebra.trace_surjective L L' x
    have := Submodule.apply_mem_span_image_of_mem_span ((Algebra.trace L L').restrictScalars ℚ)
      (h (Submodule.mem_top (x := y)))
    refine Submodule.span_mono ?_ this
    rintro _ ⟨t, ⟨h1, h2, h3⟩, rfl⟩
    refine ⟨Algebra.isIntegral_trace h1, fun σ => ?_⟩
    letI := σ.toAlgebra
    have e : σ (Algebra.trace L L' t) = _ := trace_eq_sum_embeddings ℂ (K := L) (x := t)
    show ‖σ (Algebra.trace L L' t)‖ ≤ _
    rw [e]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun τ _ => h3 τ.toRingHom).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, AlgHom.card, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ h2
    rw [← Module.finrank_mul_finrank ℚ L L']
    exact_mod_cast Nat.le_mul_of_pos_left _ Module.finrank_pos
  let B := Module.Basis.ofSpan hS
  have hB : ∀ i, B i ∈ S := fun i => Module.Basis.ofSpan_subset hS ⟨i, rfl⟩
  let e := (NumberField.integralBasis L).indexEquiv B
  exact ⟨fun b => ⟨B (e b), (hB _).1⟩, B.linearIndependent.comp e e.injective,
    fun b σ => (hB _).2 σ⟩

theorem isIntegral_and_norm_embedding_le_of_small (L : IntermediateField K ℂ) [NumberField L] {H : ℝ} (x : L) (h : IsSmallAlgebraicInteger H x) :
    IsIntegral ℤ x ∧ 0 ≤ H ∧ ∀ σ : L →+* ℂ, ‖σ x‖ ≤ H := by
  haveI : Countable L := (Module.finBasis ℚ L).equivFun.injective.countable
  refine ⟨(isIntegral_algHom_iff (algebraMap L ℂ).toIntAlgHom (algebraMap L ℂ).injective).1 h.1,
    (norm_nonneg _).trans (h.2 (RingEquiv.refl ℂ)), fun σ => ?_⟩
  obtain ⟨τ, hτ⟩ := ext_hom (algebraMap L ℂ) σ
  rw [← hτ]
  exact h.2 τ

theorem small_of_span (L L' : IntermediateField K ℂ) [NumberField L] [NumberField L']
    (le : L ≤ L') {H : ℝ}
    (h : ∀ x ∈ L', x ∈ Submodule.span ℚ {t | t ∈ L' ∧ IsSmallAlgebraicInteger H t}) :
    ∃ ω : Module.Free.ChooseBasisIndex ℤ (𝓞 L) → 𝓞 L,
      LinearIndependent ℚ (fun b => (ω b : L)) ∧
        ∀ b (σ : L →+* ℂ), ‖σ (ω b)‖ ≤ Module.finrank ℚ L' * H := by
  letI := (IntermediateField.inclusion le).toRingHom.toAlgebra
  refine exists_linearIndependent_integers_norm_le L L' fun x _ => ?_
  let f : L' →ₗ[ℚ] ℂ := (algebraMap L' ℂ).toRatAlgHom.toLinearMap
  have hf : Function.Injective f := (algebraMap L' ℂ).injective
  rw [← Submodule.apply_mem_span_image_iff_mem_span hf]
  refine Submodule.span_mono ?_ (h x x.2)
  rintro t ⟨h1, h2⟩
  exact ⟨⟨t, h1⟩, isIntegral_and_norm_embedding_le_of_small L' ⟨t, h1⟩ h2, rfl⟩

theorem exists_ringOfIntegers_of_small (L : IntermediateField K ℂ) [NumberField L] {H : ℝ} {x : ℂ}
    (hx : x ∈ L) (h : IsSmallAlgebraicInteger H x) :
    ∃ y : 𝓞 L, ((y : L) : ℂ) = x ∧ ∀ σ : L →+* ℂ, ‖σ (y : L)‖ ≤ H := 
  ⟨⟨⟨x, hx⟩, (isIntegral_and_norm_embedding_le_of_small L ⟨x, hx⟩ h).1⟩, rfl, (isIntegral_and_norm_embedding_le_of_small L ⟨x, hx⟩ h).2.2⟩

end MumfordTateTateForms
