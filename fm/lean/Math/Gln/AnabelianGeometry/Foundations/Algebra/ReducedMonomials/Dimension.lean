import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSetProper.Statements
import Gln.AnabelianGeometry.Foundations.Algebra.ReducedMonomials.Span

namespace PadicSections
namespace G

open Submodule

section
variable {k S : Type} [Field k] [CommRing S] [Algebra k S]

theorem one_mem_reducedMonomialSpan (p n : ℕ) (c : Fin n → S) (hp : 2 ≤ p) :
    (1 : S) ∈ reducedMonomialSpan (k := k) p n c :=
  Submodule.subset_span ⟨fun _ => ⟨0, by omega⟩, by simp⟩

theorem reducedMonomialSpan_mul_le (p n : ℕ) (c : Fin n → S) (hp : 2 ≤ p)
    (hc : ∀ j, c j ^ p ∈ Submodule.span k (Set.range c)) :
    reducedMonomialSpan (k := k) p n c * reducedMonomialSpan (k := k) p n c ≤ reducedMonomialSpan (k := k) p n c := by
  unfold reducedMonomialSpan
  rw [Submodule.span_mul_span]
  rw [Submodule.span_le]
  rintro _ ⟨_, ⟨e, rfl⟩, _, ⟨f, rfl⟩, rfl⟩
  have h := monomial_mem_reducedMonomialSpan (k := k) p n c hp hc (fun i => (e i : ℕ) + (f i : ℕ))
  simp only [pow_add, Finset.prod_mul_distrib] at h
  exact h

theorem span_le_reducedMonomialSpan (p n : ℕ) (c : Fin n → S) (hp : 2 ≤ p)
    (hc : ∀ j, c j ^ p ∈ Submodule.span k (Set.range c)) :
    Submodule.span k (Set.range c) ≤ reducedMonomialSpan (k := k) p n c := by
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have h := monomial_mem_reducedMonomialSpan (k := k) p n c hp hc (Pi.single i 1)
  rwa [prod_pow_pi_single, pow_one] at h

theorem finrank_reducedMonomialSpan (p n : ℕ) (c : Fin n → S) :
    Module.finrank k (reducedMonomialSpan (k := k) p n c) ≤ p ^ n := by
  unfold reducedMonomialSpan
  refine (finrank_range_le_card _).trans ?_
  simp

instance finiteDimensional_reducedMonomialSpan (p n : ℕ) (c : Fin n → S) :
    FiniteDimensional k (reducedMonomialSpan (k := k) p n c) := by
  unfold reducedMonomialSpan
  exact FiniteDimensional.span_of_finite k (Set.finite_range _)

end

end G
end PadicSections
