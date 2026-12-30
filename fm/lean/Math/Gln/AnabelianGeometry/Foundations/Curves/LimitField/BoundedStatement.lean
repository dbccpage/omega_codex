import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FixedFieldModel.InvariantSpan
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.EventualGenusHypotheses
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.BoundedDegreeField
import Gln.AnabelianGeometry.Foundations.Curves.LimitField.Statement

noncomputable section

namespace PadicSections
namespace G
namespace MarkedCurveModel

open B UltralimitFunctionField

def UltraproductCurveLimitBounded : Prop :=
  ∀ (k N : ℕ → Type) [∀ i, Field (k i)] [∀ i, Field (N i)] [∀ i, Algebra (k i) (N i)] (U : Ultrafilter ℕ),
    (U : Filter ℕ) ≤ Filter.cofinite → ∀ g : ℤ, EventualGenusHypotheses (k := k) (L := N) U g →
  ∀ (S : IntermediateField (UP U k) (UP U N)) (pl : (∀ i, HPlace (k i) (N i)) → HPlace (UP U k) S),
    (S : Set (UP U N)) = BoundedDegreeClasses (k := k) U → A3 S pl → A4 S pl →
  ∀ (l : ℕ), l.Prime → (∀ i, (l : k i) ≠ 0) →
  ∀ (Q : Type) [Group Q] [Fintype Q] (ρi : ∀ i, Q →* (N i ≃ₐ[k i] N i)) (ρs : Q →* (S ≃ₐ[UP U k] S)),
    (∀ q (y : ∀ i, N i) (hy : mk U y ∈ S), ((ρs q ⟨mk U y, hy⟩ : S) : UP U N) = mk U (fun i => ρi i q (y i))) →
  ∀ (Cui : ∀ i, Finset (HPlace (k i) (N i))) (Cus : Finset (HPlace (UP U k) S)) (c : ℕ),
    (∀ᶠ i in (U : Filter ℕ), (Cui i).card = c) → Cus.card = c →
    (∀ P, pl P ∈ Cus ↔ ∀ᶠ i in (U : Filter ℕ), P i ∈ Cui i) →
  ∀ j e : ℕ, (∃ Bd : ℕ, ∀ᶠ i in (U : Filter ℕ), (torsionSupport (↑(Cui i) : Set (HPlace (k i) (N i))) (l ^ j)).Finite ∧
      (torsionSupport (↑(Cui i) : Set (HPlace (k i) (N i))) (l ^ j)).ncard ≤ Bd) →
    (∀ P, pl P ∈ torsionSupport (Cus : Set _) (l ^ j) ↔ ∀ᶠ i in (U : Filter ℕ), P i ∈ torsionSupport (Cui i : Set _) (l ^ j)) ∧
    (∀ᶠ i in (U : Filter ℕ), (torsionSupportFinset (Cui i) (l ^ j)).card = (torsionSupportFinset Cus (l ^ j)).card) ∧
    ∀ B : ℕ, (torsionSupportFinset Cus (l ^ j)).card ≤ B →
      (∀ d, (frameChowForm Cus (torsionSupportFinset Cus (l ^ j)) e ρs B).coeff d =
        mk U (fun i => (frameChowForm (Cui i) (torsionSupportFinset (Cui i) (l ^ j)) e (ρi i) B).coeff d)) ∧
      ∀ mu i₀, ((intFrameAveragedElement Cus (torsionSupportFinset Cus (l ^ j)) e ρs B mu i₀ : S) : UP U N) =
        mk U (fun i => intFrameAveragedElement (Cui i) (torsionSupportFinset (Cui i) (l ^ j)) e (ρi i) B mu i₀)

end MarkedCurveModel
end G
end PadicSections
