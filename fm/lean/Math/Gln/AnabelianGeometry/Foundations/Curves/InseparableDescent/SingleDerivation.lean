import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InseparableDescent.KernelSubfield
import Gln.AnabelianGeometry.Foundations.Curves.InseparableDescent.PIndependentDegree

noncomputable section

open Classical Polynomial IntermediateField Module

namespace PadicSections.G.AdjoinSingleDerivation

open PadicSections.G.Mv PadicSections.G.DerivationOnSubset PadicSections.G.CommonDerivationKernel PadicSections.G.DerivationExtensionMinpoly PadicSections.G.DegreeAscent

variable {E : Type} [Field E]

theorem mem_adj (S : Subfield E) (T : Set E) (y : E) :
    y ∈ adjoin S T ↔ y ∈ Subfield.closure ((S : Set E) ∪ T) := by
  have : Set.range (algebraMap S E) = (S : Set E) := Subtype.range_coe
  show y ∈ Subfield.closure (Set.range (algebraMap S E) ∪ T) ↔ _
  rw [this]

theorem one_der (p : ℕ) (hp : p.Prime) [CharP E p] (N : Subfield E) (x : E) (hxp : x ^ p ∈ N)
    (hxN : x ∉ N) (hgen : Subfield.closure ((N : Set E) ∪ {x}) = ⊤) :
    ∃ D : E → E, DerOn ⊤ D ∧ (∀ c ∈ N, D c = 0) ∧ D x = 1 := by
  have hcN : CharP N p := (RingHom.charP_iff_charP (algebraMap N E) p).2 inferInstance
  set a : N := ⟨x ^ p, hxp⟩
  have ha : algebraMap N E a = x ^ p := rfl
  have hx : ∀ b : N, algebraMap N E b ≠ x := fun b hb => hxN (hb ▸ b.2)
  have hint : IsIntegral N x := by
    refine ⟨X ^ p - C a, monic_X_pow_sub_C a hp.ne_zero, ?_⟩
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, ha, sub_self]
  have htop : adjoin N ({x} : Set E) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    rw [mem_adj, hgen]
    trivial
  have hgen' : ∀ y : E, ∃ f : N[X], aeval x f = y := by
    intro y
    have hy : y ∈ (adjoin N ({x} : Set E)).toSubalgebra := by rw [htop]; trivial
    rw [adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, Algebra.adjoin_singleton_eq_range_aeval] at hy
    obtain ⟨f, hf⟩ := hy
    exact ⟨f, hf⟩
  obtain ⟨D, hD⟩ := deriv_exists p hp x a ha hx hgen'
  refine ⟨D, ?_, ?_, ?_⟩
  · intro y _ z _
    obtain ⟨f, rfl⟩ := hgen' y
    obtain ⟨g, rfl⟩ := hgen' z
    refine ⟨trivial, ?_, ?_⟩
    · rw [← map_add, hD, hD, hD, derivative_add, map_add]
    · rw [← map_mul, hD, hD, hD, derivative_mul, map_add, map_mul, map_mul]; ring
  · intro c hc
    have := hD (C ⟨c, hc⟩)
    rwa [aeval_C, derivative_C, map_zero] at this
  · have := hD X
    rwa [aeval_X, derivative_X, map_one] at this

end PadicSections.G.AdjoinSingleDerivation
