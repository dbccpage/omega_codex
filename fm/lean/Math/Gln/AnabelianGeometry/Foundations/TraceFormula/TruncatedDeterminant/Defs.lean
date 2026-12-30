import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.TrivialDeterminant.LevelStatements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B Polynomial

def truncatedDeterminant (k E : Type) [Field k] [AddCommGroup E] [Module k E] [FiniteDimensional k E] (M : ℕ)
    (B : ℕ → Module.End k E) : Polynomial k :=
  PowerSeries.trunc (M + 1)
    (((1 : Matrix (Fin (Module.finrank k E)) (Fin (Module.finrank k E)) k[X]) +
      ∑ i ∈ Finset.Icc 1 M, (X ^ i : k[X]) •
        (LinearMap.toMatrix (Module.finBasis k E) (Module.finBasis k E) (B i)).map C).det : PowerSeries k)

def operatorSeriesConvolution {k E : Type} [Field k] [AddCommGroup E] [Module k E] (B B' : ℕ → Module.End k E) :
    ℕ → Module.End k E :=
  fun i => B i + B' i + ∑ a ∈ Finset.Ioo 0 i, B a * B' (i - a)

def TruncatedDetReverseCharpoly : Prop :=
  ∀ (k E : Type) [Field k] [AddCommGroup E] [Module k E] [FiniteDimensional k E] (M : ℕ)
    (A : Module.End k E),
    PowerSeries.trunc (M + 1) ((LinearMap.charpoly A).reverse : PowerSeries k) =
      truncatedDeterminant k E M (fun i => if i = 1 then -A else 0)

def TruncatedDetZeroEqOne : Prop :=
  ∀ (k E : Type) [Field k] [AddCommGroup E] [Module k E] [FiniteDimensional k E] (M : ℕ),
    truncatedDeterminant k E M (fun _ => 0) = 1

def TruncatedDetMul : Prop :=
  ∀ (k E : Type) [Field k] [AddCommGroup E] [Module k E] [FiniteDimensional k E] (M : ℕ)
    (B B' : ℕ → Module.End k E),
    truncatedDeterminant k E M (operatorSeriesConvolution B B') =
      PowerSeries.trunc (M + 1) ((truncatedDeterminant k E M B * truncatedDeterminant k E M B' : k[X]) : PowerSeries k)

def TruncatedDetSylvester : Prop :=
  ∀ (k E E' : Type) [Field k] [AddCommGroup E] [Module k E] [FiniteDimensional k E]
    [AddCommGroup E'] [Module k E'] [FiniteDimensional k E'] (M c : ℕ)
    (X : E →ₗ[k] E') (Y : E' →ₗ[k] E),
    truncatedDeterminant k E M (fun i => if i = c then Y ∘ₗ X else 0) =
      truncatedDeterminant k E' M (fun i => if i = c then X ∘ₗ Y else 0)

def TruncatedDetQuotientLevel : Prop :=
  ∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V] (W W' : Submodule k V)
    [FiniteDimensional k (V ⧸ W)] [FiniteDimensional k (V ⧸ W')], W' ≤ W → ∀ (M : ℕ)
    (β : ℕ → V → V) (B : ℕ → Module.End k (V ⧸ W)) (B' : ℕ → Module.End k (V ⧸ W')),
    (∀ i, 1 ≤ i → i ≤ M → ∀ v ∈ W, β i v ∈ W') →
    (∀ i v, B i (Submodule.Quotient.mk v) = Submodule.Quotient.mk (β i v)) →
    (∀ i v, B' i (Submodule.Quotient.mk v) = Submodule.Quotient.mk (β i v)) →
    truncatedDeterminant k (V ⧸ W') M B' = truncatedDeterminant k (V ⧸ W) M B

def TruncatedDetTwistedEqOne : Prop :=
  ∀ (k V R : Type) [Field k] [AddCommGroup V] [Module k V] [CommRing R] [Module R V]
    (U : ℕ → Submodule k V) [∀ j, FiniteDimensional k (V ⧸ U j)], Antitone U →
    ∀ (Q : ℕ), 2 ≤ Q → ∀ Φ : V →ₗ[k] V, (∀ j, ∀ v ∈ U j, Φ v ∈ U (Q * j + 1)) →
    (∀ (c : k) (r : R) (v : V), c • (r • v) = r • (c • v)) →
    (∀ r : R, ∃ m : ℕ, ∀ j, ∀ v ∈ U (j + m), r • v ∈ U j) →
    ∀ σ : R →+* R, (∀ (r : R) (v : V), Φ (r • v) = σ r • Φ v) →
    ∀ M : ℕ, (∀ i, 1 ≤ i → i ≤ M → ∃ (n : ℕ) (x y : Fin n → R),
      ∑ j, x j * ((⇑σ)^[i] (y j) - y j) = 1) →
    ∀ r : ℕ → R, ∃ j0 : ℕ, ∀ j, j0 ≤ j → ∀ B : ℕ → Module.End k (V ⧸ U j),
      (∀ i v, B i (Submodule.Quotient.mk v) = Submodule.Quotient.mk (r i • (⇑Φ)^[i] v)) →
      truncatedDeterminant k (V ⧸ U j) M B = 1

end G
end PadicSections
