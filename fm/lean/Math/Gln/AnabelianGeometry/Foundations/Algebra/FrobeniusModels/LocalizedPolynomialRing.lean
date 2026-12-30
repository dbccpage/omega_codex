import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.PsiOperator

noncomputable section

namespace PadicSections
namespace G
namespace StableImageTrace

open Polynomial

abbrev A0 (R : Type) [CommRing R] (Y : Finset R) : Type :=
  Localization.Away (X * ∏ a ∈ Y, (X - C a) : R[X])

abbrev yA (R : Type) [CommRing R] (Y : Finset R) : A0 R Y := algebraMap R[X] (A0 R Y) X

def PoleOrderFiltrationStep (R : Type) [CommRing R] (Y : Finset R) (N : ℕ) : Submodule R (A0 R Y) :=
  Submodule.span R {z | ∃ j : ℕ, j ≤ N * (Y.card + 2) ∧
    z * (algebraMap R[X] (A0 R Y) (X * ∏ a ∈ Y, (X - C a))) ^ N = yA R Y ^ j}

def LocalizedRingTraceFormula : Prop :=
  ∀ (R : Type) [CommRing R] [DecidableEq R] (p f κ : ℕ), p.Prime → 1 ≤ f → (p : R) ^ κ = 0 →
    ∀ (Y μ : Finset R), Y ⊆ μ → μ.card = p ^ f - 1 → (∀ z ∈ μ, z ^ (p ^ f - 1) = 1) →
    (∀ z ∈ μ, ∀ z' ∈ μ, z ≠ z' → IsUnit (z - z')) →
    (∀ i : ℕ, ∑ z ∈ μ, z ^ i = if (p ^ f - 1) ∣ i then ((p ^ f - 1 : ℕ) : R) else 0) →
    ∀ (D : PsiSemilinearData.Dat (A0 R Y) (p ^ f)) [NeZero (p ^ f)], D.si (yA R Y) = yA R Y ^ (p ^ f) →
    (∀ r : R, D.si (algebraMap R[X] (A0 R Y) (C r)) = algebraMap R[X] (A0 R Y) (C r)) →
    D.y = yA R Y →
    ∀ ev : R → (A0 R Y →+* R),
    (∀ z ∈ μ \ Y, ev z (yA R Y) = z ∧ ∀ r : R, ev z (algebraMap R[X] (A0 R Y) (C r)) = r) →
    ∀ b : A0 R Y, ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ Tb : Module.End R (A0 R Y),
    (∀ x, Tb x = PsiSemilinearData.psi D (b * x)) → ∀ hst : ∀ x ∈ PoleOrderFiltrationStep R Y N, Tb x ∈ PoleOrderFiltrationStep R Y N,
    ((p ^ f - 1 : ℕ) : R) * LinearMap.trace R (PoleOrderFiltrationStep R Y N) (Tb.restrict hst) =
      ∑ z ∈ μ \ Y, ev z b

end StableImageTrace
end G
end PadicSections
