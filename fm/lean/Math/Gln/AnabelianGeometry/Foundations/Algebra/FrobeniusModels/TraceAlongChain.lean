import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace StableImageTrace

open Polynomial

def Chain : Prop :=
  ∀ (R : Type) [CommRing R] [IsLocalRing R] (M : Type) [AddCommGroup M] [Module R M]
    (T : Module.End R M) (F : ℕ → Submodule R M) (N N' : ℕ) (hN : N ≤ N'),
    (∀ m, F m ≤ F (m + 1)) → (∀ m, Module.Free R (F m) ∧ Module.Finite R (F m)) →
    (∀ m, ∃ C : Submodule R M, IsCompl (F m) C) →
    (∀ m, N < m → ∀ x ∈ F m, T x ∈ F (m - 1)) →
    ∀ hst : ∀ m, N ≤ m → ∀ x ∈ F m, T x ∈ F m,
    LinearMap.trace R (F N') (T.restrict (hst N' hN)) =
      LinearMap.trace R (F N) (T.restrict (hst N le_rfl))

def HenselNilpotentIdeal : Prop :=
  ∀ (B : Type) [CommRing B] (I : Ideal B), (∃ n : ℕ, I ^ n = ⊥) → ∀ (F : B[X]) (a : B),
    F.eval a ∈ I → IsUnit (F.derivative.eval a) → ∃! b : B, b - a ∈ I ∧ F.eval b = 0

def LocalizedRingFrobeniusDecomposition : Prop :=
  ∀ (R : Type) [CommRing R] (p f κ : ℕ), p.Prime → 1 ≤ f → (p : R) ^ κ = 0 →
    ∀ Y : Finset R, (∀ a ∈ Y, a ^ (p ^ f) = a ∧ IsUnit a) →
    ∃ si : Localization.Away (X * ∏ a ∈ Y, (X - C a) : R[X]) →+*
        Localization.Away (X * ∏ a ∈ Y, (X - C a) : R[X]),
      si (algebraMap R[X] _ X) = algebraMap R[X] _ X ^ (p ^ f) ∧
      (∀ r : R, si (algebraMap R[X] _ (C r)) = algebraMap R[X] _ (C r)) ∧
      Function.Bijective (fun b : Fin (p ^ f) → Localization.Away (X * ∏ a ∈ Y, (X - C a) : R[X]) =>
        ∑ i, si (b i) * algebraMap R[X] _ X ^ (i : ℕ))

def TraceEqOnStableSummand : Prop :=
  ∀ (R : Type) [CommRing R] [IsLocalRing R] (M : Type) [AddCommGroup M] [Module R M]
    (T : Module.End R M) (G G' : Submodule R M), G' ≤ G →
    Module.Free R G → Module.Finite R G → Module.Free R G' → Module.Finite R G' →
    (∀ x ∈ G, T x ∈ G') → ∀ (hG : ∀ x ∈ G, T x ∈ G) (hG' : ∀ x ∈ G', T x ∈ G'),
    LinearMap.trace R G (T.restrict hG) = LinearMap.trace R G' (T.restrict hG')

end StableImageTrace
end G
end PadicSections
