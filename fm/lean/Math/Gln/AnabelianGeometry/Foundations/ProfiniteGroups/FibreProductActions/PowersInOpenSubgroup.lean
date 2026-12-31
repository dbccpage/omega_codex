import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FibreProductActions.TwoActions
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.IntertwiningSteps

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace Nf0SL2C

open Nf0SL2A Nf0SL2B Nf0SL2

variable {G : Type} [Group G]
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
variable {E' : Type} [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']

theorem apply_cjk_eq_of_Cp {π : E →* G} {π' : E' →* G} {be : π.ker ≃ₜ* π'.ker} {e : E} {e' : E'}
    (h : IntertwinesConjugation₂ π π' be e e') (z : π.ker) : be (kernelConjEquiv π e z) = kernelConjEquiv π' e' (be z) := by
  ext; exact h z (kernelConjEquiv π e z) rfl

theorem intertwinesConj_mul {π : E →* G} {π' : E' →* G} {be : π.ker ≃ₜ* π'.ker} {e f : E} {e' f' : E'}
    (h : IntertwinesConjugation₂ π π' be e e') (k : IntertwinesConjugation₂ π π' be f f') : IntertwinesConjugation₂ π π' be (e * f) (e' * f') := by
  intro x y hy
  have hz : (kernelConjEquiv π f x : E) = f * x * f⁻¹ := rfl
  have hy' : (y : E) = e * (kernelConjEquiv π f x : E) * e⁻¹ := by rw [hy, hz]; group
  rw [h _ _ hy', k x _ rfl]; group

theorem intertwinesConj_one {π : E →* G} {π' : E' →* G} (be : π.ker ≃ₜ* π'.ker) : IntertwinesConjugation₂ π π' be 1 1 := by
  intro x y hy
  have : y = x := by ext; simpa using hy
  subst this; simp

theorem intertwinesConj_pow {π : E →* G} {π' : E' →* G} {be : π.ker ≃ₜ* π'.ker} {e : E} {e' : E'}
    (h : IntertwinesConjugation₂ π π' be e e') (k : ℕ) : IntertwinesConjugation₂ π π' be (e ^ k) (e' ^ k) := by
  induction k with
  | zero => simpa using intertwinesConj_one be
  | succ k ih => rw [pow_succ, pow_succ]; exact intertwinesConj_mul ih h

theorem conj_pow_iter {π' : E' →* G} {e' : E'} {y : π'.ker} {q : ℕ}
    (h : ∃ f : π'.ker, e' * (y : E') * e'⁻¹ = (f : E') * ((y : E') ^ q) * (f : E')⁻¹) (k : ℕ) :
    ∃ g : π'.ker, kernelConjEquiv π' (e' ^ k) y = g * y ^ (q ^ k) * g⁻¹ := by
  obtain ⟨f, hf⟩ := h
  have hf' : kernelConjEquiv π' e' y = f * y ^ q * f⁻¹ := by ext; simpa using hf
  induction k with
  | zero => exact ⟨1, by rw [pow_zero, kerConj_one]; simp⟩
  | succ k ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨kernelConjEquiv π' (e' ^ k) f * g, ?_⟩
    rw [pow_succ, kerConj_mul]
    show kernelConjEquiv π' (e' ^ k) (kernelConjEquiv π' e' y) = _
    rw [hf', map_mul, map_mul, map_inv, map_pow, hg, pow_succ, pow_mul, conj_pow]
    group

theorem exists_pow_mem [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (G0 : Subgroup G) (hG0 : IsOpen (G0 : Set G)) (hn : G0.Normal) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ g : G, g ^ m ∈ G0 := by
  haveI := Subgroup.quotient_finite_of_isOpen G0 hG0
  refine ⟨G0.index, Nat.one_le_iff_ne_zero.2 Subgroup.index_ne_zero_of_finite, fun g => ?_⟩
  exact G0.pow_index_mem g

end Nf0SL2C
end G
end PadicSections
