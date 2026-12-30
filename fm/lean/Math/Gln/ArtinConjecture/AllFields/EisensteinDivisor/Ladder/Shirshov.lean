import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.Shirshov.Trace
namespace ArtinAllFields.EisensteinLadder

theorem shirshov (r N m : ℕ) : ∃ L : ℕ, ∀ w : List (Fin r), L ≤ w.length →
    (∃ u : List (Fin r), u ≠ [] ∧ (List.replicate N u).flatten <:+: w) ∨
    ∃ u : Fin m → List (Fin r), (List.ofFn u).flatten <:+: w ∧
      ∀ π : Equiv.Perm (Fin m), π ≠ 1 → (List.ofFn (u ∘ π)).flatten < (List.ofFn u).flatten :=
  ArtinAllFieldsProofs.ShirshovLemma.shirshov r N m

theorem trace_mem_closure (r N : ℕ) : ∃ L : ℕ, ∀ {R : Type} [CommRing R] (y : Fin r → Matrix (Fin N) (Fin N) R)
    (w : List (Fin r)), (w.map y).prod.trace ∈
      Subring.closure {c | ∃ (v : List (Fin r)) (i : ℕ), v.length ≤ L ∧ i ≤ N ∧ c = (v.map y).prod.charpolyRev.coeff i} :=
  ArtinAllFieldsProofs.ShirshovLemma.trace_mem r N

end ArtinAllFields.EisensteinLadder
