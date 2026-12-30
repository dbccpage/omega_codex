import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenericPointPairs.FixedResidueField

noncomputable section

open Classical Polynomial

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace SeparablePowerRadicial

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem sep_pow (p : ℕ) [Fact p.Prime] {A : Type} [Field A] [Algebra A Ω] [CharP A p] {a : Ω}
    (ha : IsAlgebraic A a) : ∃ n : ℕ, IsSeparable A (a ^ p ^ n) := by
  have hint : IsIntegral A a := ha.isIntegral
  obtain ⟨n, g, hg, hge⟩ := exists_separable_of_irreducible p (minpoly.irreducible hint)
    (Fact.out : p.Prime).ne_zero
  refine ⟨n, ?_⟩
  have h0 : aeval (a ^ p ^ n) g = 0 := by
    have := minpoly.aeval A a
    rw [← hge, expand_aeval] at this
    exact this
  exact hg.of_dvd (minpoly.dvd A _ h0)

theorem exists_pow_char_pow_mem_of_fixed (hC0 : C0) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) (A : IntermediateField k Ω)
    (hA : Algebra.trdeg k A < Cardinal.aleph0) (a : Ω)
    (ha : ∀ τ : Ω ≃ₐ[k] Ω, (∀ b ∈ A, τ b = b) → τ a = a) : ∃ n : ℕ, a ^ p ^ n ∈ A := by
  have : Fact p.Prime := ⟨hp⟩
  have hC := hC0 p k k Ω hp hU
  obtain ⟨L, hL, hle, halg⟩ := hC.2.2.1 A A hA hA
  rw [sup_idem] at hle halg
  have haL : a ∈ L := (hC.2.1 L hL).2 a (fun τ hτ => ha τ (fun b hb => hτ b (hle hb)))
  have : CharP k p := hU.1
  have : CharP A p := charP_of_injective_algebraMap (algebraMap k A).injective p
  obtain ⟨n, hn⟩ := sep_pow p (halg a haL)
  refine ⟨n, hC.2.2.2 A _ (fun τ hτ => by rw [map_pow, ha τ hτ]) hn⟩

end SeparablePowerRadicial

end PadicSections.G.Mv
