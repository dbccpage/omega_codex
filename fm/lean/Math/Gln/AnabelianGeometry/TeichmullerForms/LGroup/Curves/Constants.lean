import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Line
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Curves.Semilinear
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Curves.Embeddings

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Curves
open Function Polynomial

open Markings

variable {k : Type} (Ω : Type) [Field k] [Field Ω] [Algebra k[X] Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k[X] (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] [IsAlgClosed k] [CharZero k] [RiemannLine]

omit [RiemannLine] in
theorem injective_withInfinity {A : Type} {r : ℕ} {S : Fin r → A} (h : Injective S) : Injective (withInfinity S) :=
  Fin.cons_injective_iff.2 ⟨by simp, (Option.some_injective _).comp h⟩

theorem exists_marking_line (θ : algebraicClosure ℚ ℂ →+* k) {S : Set k} (hS : S.Finite) (h₀ : 0 ∈ S) (h₁ : 1 ∈ S) :
    ∃ (s : ℕ) (p : Fin s → Option k) (μ : _), 3 ≤ s ∧ Set.range p = insert none (some '' S) ∧ IsMarking (Ω := Ω) p μ ∧
      ∀ (σ : k ≃+* k) (e : Ω ≃+* Ω), Semilinear (σ : k →+* k) (e : Ω →+* Ω) → S.MapsTo σ S →
        ∃ α φ τ, Extends α φ ∧ Induces μ e α ∧ ActsOnTripod τ φ ∧
          ∀ z w : algebraicClosure ℚ ℂ, τ z = w → σ (θ z) = θ w := by
  obtain ⟨k₀, _, i, _, _, hi, stable⟩ := exists_countable_subfield hS
  have := i.charZero
  obtain ⟨θ₀, hθ⟩ := exists_algebraic_comp_eq i θ
  obtain ⟨j, hj : ∀ z, j (θ₀ z) = z⟩ := exists_embedding θ₀ (algebraMap _ ℂ)
  obtain ⟨r, f, hf, f₀, f₁, range⟩ := exists_enumeration (hS.preimage i.injective.injOn) (by simpa) (by simpa)
  obtain ⟨μ, hμ, H⟩ := Line.exists_marking_extends (AlgebraicClosure (RatFunc k₀)) j hf f₀ f₁
  obtain ⟨J, hJ⟩ := exists_semilinear (AlgebraicClosure (RatFunc k₀)) Ω i
  refine ⟨_, _, _, by omega, ?_, hμ.comp_restrict (by omega) (injective_withInfinity hf) hJ, fun σ e he hσ => ?_⟩
  · rw [← Set.image_preimage_eq_of_subset hi]
    simp only [Set.range_comp, withInfinity, Fin.range_cons, range, Set.image_insert_eq, Set.image_image,
      Option.map_none, Option.map_some]
  obtain ⟨σ₀, hσ₀⟩ := stable σ hσ
  obtain ⟨e₀, he₀, same⟩ := exists_restriction hJ he hσ₀ μ
  obtain ⟨α, φ, h, hα, hφ⟩ := H σ₀ e₀ he₀ fun n => range.ge (by simpa [hσ₀] using hσ (range.le ⟨n, rfl⟩))
  obtain ⟨τ, hτ⟩ := exists_ringEquiv_extension j σ₀
  refine ⟨α, φ, τ, h, (same α).2 hα, hφ τ hτ, fun z w hz => ?_⟩
  rw [← hθ, ← hθ, ← hσ₀, i.injective.eq_iff, ← j.injective.eq_iff, ← hτ, hj, hj, hz]

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Curves
