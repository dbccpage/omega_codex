import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.BoundedDegreeField

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

variable {U : Ultrafilter ℕ} {k L : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)]

private theorem eq_inv_of_mul_mul_eq {F : Type} [Field F] (x y : F) (h1 : x * y * x = x)
    (h2 : y * x * y = y) : y = x⁻¹ := by
  by_cases hx : x = 0
  · subst hx; simpa using h2.symm
  · have : x * y = 1 := by
      have := congrArg (· * x⁻¹) h1
      simpa [mul_assoc, hx] using this
    exact eq_inv_of_mul_eq_one_right this

theorem ultraproduct_inv_mk (f : ∀ i, L i) : (mk U f)⁻¹ = mk U (fun i => (f i)⁻¹) := by
  symm
  apply eq_inv_of_mul_mul_eq
  · rw [← map_mul, ← map_mul]
    congr 1
    funext i
    by_cases h : f i = 0 <;> simp [h]
  · rw [← map_mul, ← map_mul]
    congr 1
    funext i
    by_cases h : f i = 0 <;> simp [h]

theorem ringUltraproduct_algebraMap_mk (c : ∀ i, k i) :
    algebraMap (UP U k) (UP U L) (mk U c) = mk U (fun i => algebraMap (k i) (L i) (c i)) := rfl


theorem bounded_degree_sequences_subfield {g : ℤ}
    (hconst : ∀ i (c : k i), functionDegree₂ (k i) (L i) (algebraMap (k i) (L i) c) = 0)
    (hadd : ∀ i (a b : L i), functionDegree₂ (k i) (L i) (a + b) ≤ functionDegree₂ (k i) (L i) a + functionDegree₂ (k i) (L i) b)
    (hmul : ∀ i (a b : L i), functionDegree₂ (k i) (L i) (a * b) ≤ functionDegree₂ (k i) (L i) a + functionDegree₂ (k i) (L i) b)
    (hinv : ∀ i (a : L i), functionDegree₂ (k i) (L i) a⁻¹ = functionDegree₂ (k i) (L i) a) :
    Std (k := k) (L := L) g → A1 (k := k) (L := L) U := by
  intro _
  have halg : ∀ c : UP U k, algebraMap (UP U k) (UP U L) c ∈ BoundedDegreeClasses (k := k) U := by
    intro c
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact ⟨fun i => algebraMap (k i) (L i) (c i), (ringUltraproduct_algebraMap_mk c).symm, 0,
      Filter.Eventually.of_forall fun i => (hconst i (c i)).le⟩
  have hbin : ∀ (op : ∀ i, L i → L i → L i),
      (∀ i a b, functionDegree₂ (k i) (L i) (op i a b) ≤ functionDegree₂ (k i) (L i) a + functionDegree₂ (k i) (L i) b) →
      ∀ f h : ∀ i, L i, (∃ N : ℕ, ∀ᶠ i in (U : Filter ℕ), functionDegree₂ (k i) (L i) (f i) ≤ N) →
      (∃ N : ℕ, ∀ᶠ i in (U : Filter ℕ), functionDegree₂ (k i) (L i) (h i) ≤ N) →
      ∃ N : ℕ, ∀ᶠ i in (U : Filter ℕ), functionDegree₂ (k i) (L i) (op i (f i) (h i)) ≤ N := by
    rintro op hop f h ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨N + M, ?_⟩
    filter_upwards [hN, hM] with i h1 h2
    exact (hop i _ _).trans (Nat.add_le_add h1 h2)
  refine ⟨{ carrier := BoundedDegreeClasses (k := k) U, mul_mem' := ?_, add_mem' := ?_, algebraMap_mem' := halg, inv_mem' := ?_ }, rfl⟩
  · rintro _ _ ⟨f, rfl, hf⟩ ⟨h, rfl, hh⟩
    exact ⟨f * h, map_mul _ _ _, hbin (fun _ a b => a * b) hmul f h hf hh⟩
  · rintro _ _ ⟨f, rfl, hf⟩ ⟨h, rfl, hh⟩
    exact ⟨f + h, map_add _ _ _, hbin (fun _ a b => a + b) hadd f h hf hh⟩
  · rintro _ ⟨f, rfl, N, hN⟩
    refine ⟨fun i => (f i)⁻¹, (ultraproduct_inv_mk f).symm, N, ?_⟩
    filter_upwards [hN] with i h1
    rw [hinv]; exact h1

end UltralimitFunctionField
end G
end PadicSections
