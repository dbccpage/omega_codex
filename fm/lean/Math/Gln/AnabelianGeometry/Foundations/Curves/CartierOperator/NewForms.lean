import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.ComponentUniqueness

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable {k F E₁ E : Type} [Field k] [Field F] [Algebra k F] [Field E₁] [Algebra k E₁]
  [Algebra F E₁] [IsScalarTower k F E₁] [Field E] [Algebra k E] [Algebra E₁ E]
  [IsScalarTower k E₁ E]

def IsNewFormSum {l : ℕ} (a : ℕ) (c : KummerCyclicCover (k := k) (F := E₁) l E) (θ : KaehlerDifferential k F)
    (ω : KaehlerDifferential k E) : Prop :=
  ∃ G : ℕ → F, (∀ i < l ^ a, l ∣ i → G i = 0) ∧
    ω = ∑ i ∈ Finset.range (l ^ a), c.y ^ i • pull E (pull E₁ (G i • θ))

variable {l a : ℕ} (c : KummerCyclicCover (k := k) (F := E₁) l E) (θ : KaehlerDifferential k F)

theorem isNewFormSum_zero : IsNewFormSum a c θ 0 :=
  ⟨fun _ => 0, fun _ _ _ => rfl, by simp⟩

theorem isNewFormSum_add {ω ω' : KaehlerDifferential k E} (h : IsNewFormSum a c θ ω)
    (h' : IsNewFormSum a c θ ω') : IsNewFormSum a c θ (ω + ω') := by
  obtain ⟨G, hG, rfl⟩ := h
  obtain ⟨G', hG', rfl⟩ := h'
  refine ⟨fun i => G i + G' i, fun i hi hl => by simp [hG i hi hl, hG' i hi hl], ?_⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [add_smul, map_add, map_add, smul_add]

theorem isNewFormSum_smul (x : k) {ω : KaehlerDifferential k E} (h : IsNewFormSum a c θ ω) :
    IsNewFormSum a c θ (x • ω) := by
  obtain ⟨G, hG, rfl⟩ := h
  refine ⟨fun i => algebraMap k F x * G i, fun i hi hl => by simp [hG i hi hl], ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [mul_smul, pull_pull_smul (E₁ := E₁) (E := E) (algebraMap k F x),
    ← IsScalarTower.algebraMap_apply k F E₁, ← IsScalarTower.algebraMap_apply k E₁ E,
    algebraMap_smul, smul_comm]

theorem isNewFormSum_monomial {i : ℕ} (hi : i < l ^ a) (hl : ¬ l ∣ i) (u : F) :
    IsNewFormSum a c θ (c.y ^ i • pull E (pull E₁ (u • θ))) := by
  refine ⟨fun j => if j = i then u else 0, fun j _ hj => ?_, ?_⟩
  · have : j ≠ i := fun h => hl (h ▸ hj)
    simp [this]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_range.2 hi) h

theorem isNewFormSum_sum {ι : Type} (s : Finset ι) (w : ι → KaehlerDifferential k E)
    (h : ∀ x ∈ s, IsNewFormSum a c θ (w x)) : IsNewFormSum a c θ (∑ x ∈ s, w x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isNewFormSum_zero c θ
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact isNewFormSum_add c θ (h x (Finset.mem_insert_self _ _))
      (ih (fun y hy => h y (Finset.mem_insert_of_mem hy)))

end G
end PadicSections

end
