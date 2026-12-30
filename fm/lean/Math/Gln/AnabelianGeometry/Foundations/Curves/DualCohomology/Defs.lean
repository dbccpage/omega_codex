import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DualCohomology.FunctionFieldStatements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def GrdInOff (C : Set (HPlace k F)) (G : HDiv k F) (f : F) : Prop :=
  ∀ (V : HPlace k F) (t : F), V ∉ C → IsUnif V t → V.1.valuation f ≤ V.1.valuation t ^ (-(G V))

def GrdInOn (C : Set (HPlace k F)) (G : HDiv k F) (f : F) : Prop :=
  ∀ (V : HPlace k F) (t : F), V ∈ C → IsUnif V t → V.1.valuation f ≤ V.1.valuation t ^ (-(G V))

variable (k) in
def riemannRochAddLocalSubmodule (C : Set (HPlace k F)) (G : HDiv k F) : Submodule k F :=
  Submodule.span k {f | GrdInOff C G f} ⊔ Submodule.span k {f | GrdInOn C G f}

variable (k) in
abbrev DualCohomologyQuotient (C : Set (HPlace k F)) (D : HDiv k F) : Type := F ⧸ riemannRochAddLocalSubmodule k C (-D)

def DualTraceFormula : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (p a : ℕ), p.Prime →
    CharP k p → 1 ≤ a → IsFunField k F →
    ∀ (s : ConstantPreservingAut₃ k F), (∀ c : k, s.σ (algebraMap k F c) = algebraMap k F (c ^ (p ^ a))) →
    (∀ r : ℕ, 1 ≤ r → {P : HPlace k F | (HPlace.push s)^[r] P = P}.Finite) →
    ∀ C : Set (HPlace k F), C.Finite → C.Nonempty → (∀ P, HPlace.push s P ∈ C ↔ P ∈ C) →
    ∀ D S : HDiv k F, (∀ V, S V = 0 ∨ S V = 1) → S ≠ 0 → (∀ V, S V = 0 → D V = 0) →
      (∀ P, S (HPlace.push s P) = S P) → (∀ P, D (HPlace.push s P) = D P) → 0 < D.deg →
    ∀ H : F, H ∈ LSp (((p ^ a - 1 : ℕ) : ℤ) • D - S) → s.σ H = H →
    ∀ [FiniteDimensional k (DualCohomologyQuotient k C D)] (A : DualCohomologyQuotient k C D →ₗ[k] DualCohomologyQuotient k C D),
      (∀ f : F, A (Submodule.Quotient.mk f) = Submodule.Quotient.mk (H * (s.σ.symm f) ^ (p ^ a))) →
      ((LinearMap.charpoly A).reverse : PowerSeries k) = grdZeta s S H

def DualFrobeniusSurjectivity : Prop :=
  ∀ g e : ℕ, ∃ q0 : ℕ, ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (p a : ℕ), p.Prime → CharP k p → PadicSections.V.IsAlgebraicOverFiniteField k → IsFunField k F → IsGenus k F g →
    q0 ≤ p ^ a → ∀ C : Set (HPlace k F), C.Finite → C.Nonempty →
    ∀ D S : HDiv k F, (∀ V, S V = 0 ∨ S V = 1) → S ≠ 0 → (∀ V, S V = 0 → D V = 0) →
      (2 * (g : ℤ) - 2 < (p : ℤ) * D.deg) → 0 < D.deg → D.deg ≤ e → S.deg ≤ e →
      ∀ T : DualCohomologyQuotient k C D →+ DualCohomologyQuotient k C D,
        (∀ (c : k) (ξ : DualCohomologyQuotient k C D), T (c • ξ) = (c ^ (p ^ a)) • T ξ) →
        ∃ h ∈ LSp (((p ^ a - 1 : ℕ) : ℤ) • D - S), ∀ f : F,
          T (Submodule.Quotient.mk f) = Submodule.Quotient.mk (h * f ^ (p ^ a))

end G
end PadicSections
