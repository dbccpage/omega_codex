import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.TrivialDeterminant.Statements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

def regularOffSubalgebra {k F : Type} [Field k] [Field F] [Algebra k F] (S : HDiv k F) : Subalgebra k F where
  carrier := {f | ∀ V : HPlace k F, S V = 0 → f ∈ V.1}
  mul_mem' ha hb V hV := mul_mem (ha V hV) (hb V hV)
  add_mem' ha hb V hV := add_mem (ha V hV) (hb V hV)
  algebraMap_mem' c V _ := V.2.1 c

def AbstractDetTrivial : Prop :=
  ∀ (k V R : Type) [Field k] [AddCommGroup V] [Module k V] [CommRing R] [Module R V]
    (U : ℕ → Submodule k V) [∀ j, FiniteDimensional k (V ⧸ U j)], Antitone U →
    ∀ (Q : ℕ), 2 ≤ Q → ∀ Φ : V →ₗ[k] V, (∀ j, ∀ v ∈ U j, Φ v ∈ U (Q * j + 1)) →
    (∀ (c : k) (r : R) (v : V), c • (r • v) = r • (c • v)) →
    (∀ r : R, ∃ m : ℕ, ∀ j, ∀ v ∈ U (j + m), r • v ∈ U j) →
    ∀ σ : R →+* R, (∀ (r : R) (v : V), Φ (r • v) = σ r • Φ v) →
    ∀ M : ℕ, (∀ i, 1 ≤ i → i ≤ M → ∃ (n : ℕ) (x y : Fin n → R),
      ∑ j, x j * ((⇑σ)^[i] (y j) - y j) = 1) →
    ∀ A : (V ⧸ U 0) →ₗ[k] (V ⧸ U 0), (∀ v, A (Submodule.Quotient.mk v) = Submodule.Quotient.mk (Φ v)) →
      PowerSeries.trunc (M + 1) ((LinearMap.charpoly A).reverse : PowerSeries k) = 1

def LevelsAntitone : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (C : Set (HPlace k F)) (S D : HDiv k F),
    0 ≤ S → ∀ j : ℕ, riemannRochAddLocalSubmodule k C (-(D + ((j + 1 : ℕ) : ℤ) • S)) ≤ riemannRochAddLocalSubmodule k C (-(D + (j : ℤ) • S))

def FrobeniusRaisesLevel : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (p a : ℕ) (s : ConstantPreservingAut₃ k F)
    (C : Set (HPlace k F)), DualTraceFormulaSetting k F p a s C →
    ∀ (S D : HDiv k F) (H : F), CartierTraceAdmissible p a s S D H → ∀ j : ℕ,
      ∀ f ∈ riemannRochAddLocalSubmodule k C (-(D + (j : ℤ) • S)),
        grdFr s (p ^ a) H f ∈ riemannRochAddLocalSubmodule k C (-(D + ((p ^ a * j + 1 : ℕ) : ℤ) • S))

def RegularOffLowersLevelBounded : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F →
    ∀ (C : Set (HPlace k F)) (S D : HDiv k F), (∀ V, S V = 0 ∨ S V = 1) →
    ∀ r ∈ regularOffSubalgebra S, ∃ m : ℕ, ∀ j : ℕ, ∀ f ∈ riemannRochAddLocalSubmodule k C (-(D + ((j + m : ℕ) : ℤ) • S)),
      r * f ∈ riemannRochAddLocalSubmodule k C (-(D + (j : ℤ) • S))

def FrobeniusPreservesRegularOff : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (p a : ℕ) (s : ConstantPreservingAut₃ k F)
    (C : Set (HPlace k F)), DualTraceFormulaSetting k F p a s C →
    ∀ S : HDiv k F, (∀ P, S (HPlace.push s P) = S P) →
      ∀ r ∈ regularOffSubalgebra S, grdFr s (p ^ a) 1 r ∈ regularOffSubalgebra S

def FrobeniusDifferencesSpanTop : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (p a : ℕ) (s : ConstantPreservingAut₃ k F)
    (C : Set (HPlace k F)), DualTraceFormulaSetting k F p a s C →
    ∀ (S D : HDiv k F) (H : F), CartierTraceAdmissible p a s S D H → ∀ i : ℕ, 1 ≤ i →
      (∀ P : HPlace k F, S P = 0 → (HPlace.push s)^[i] P ≠ P) →
      ∃ (n : ℕ) (x y : Fin n → F), (∀ j, x j ∈ regularOffSubalgebra S ∧ y j ∈ regularOffSubalgebra S) ∧
        ∑ j, x j * ((grdFr s (p ^ a) 1)^[i] (y j) - y j) = 1

end G
end PadicSections
