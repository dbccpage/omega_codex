import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.BoundedElements.PolynomialRing

noncomputable section

namespace PadicSections.G.StandardBoundingSetNorthcott

open PadicSections.G.NorthcottReduction PadicSections.G.BoundedPolynomialFiniteness

open Classical in
def standardBoundingSet (p d : ℕ) (k : Type) [Field k] [Algebra (MvRatFuncZMod p d) k] (E : ℕ) : Finset k :=
  insert 1 ((Finset.univ : Finset (Fin d)).image
    (fun j => mvPolynomialToExtensionField p d k (MvPolynomial.X j) ^ E))

def ScalingToStandardBoundingSet : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (d : ℕ) (k : Type) [Field k] [Algebra (MvRatFuncZMod p d) k]
    [IsAlgClosure (MvRatFuncZMod p d) k] (S : Finset k), ∃ c : Ap p d, c ≠ 0 ∧ ∃ E : ℕ, ∀ y : k,
    (∀ w : ValuationSubring k, ∃ γ ∈ S, w.valuation y ≤ w.valuation γ) →
    ∀ w : ValuationSubring k, ∃ γ ∈ standardBoundingSet p d k E,
      w.valuation (mvPolynomialToExtensionField p d k c * y) ≤ w.valuation γ

def StandardBoundingSetBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (d : ℕ) (k : Type) [Field k] [Algebra (MvRatFuncZMod p d) k]
    [IsAlgClosure (MvRatFuncZMod p d) k] (E δ : ℕ), ∃ D : ℕ, ∀ t : k,
    (minpoly (MvRatFuncZMod p d) t).natDegree ≤ δ → (∃ y₀ y₁ : k, y₀ ≠ 0 ∧ t * y₀ = y₁ ∧
      ∀ w : ValuationSubring k, (∃ γ ∈ standardBoundingSet p d k E, w.valuation y₀ ≤ w.valuation γ) ∧
        ∃ γ ∈ standardBoundingSet p d k E, w.valuation y₁ ≤ w.valuation γ) →
    ∃ P : Polynomial (Ap p d), P ≠ 0 ∧ P.natDegree ≤ δ ∧ (∀ j, (P.coeff j).totalDegree ≤ D) ∧
      P.eval₂ (mvPolynomialToExtensionField p d k) t = 0

theorem rootOfBoundedPolynomial_of (hs : ScalingToStandardBoundingSet) (ht : StandardBoundingSetBound) : RootOfBoundedPolynomial := by
  intro p _ d k _ _ _ S δ
  obtain ⟨c, hc, E, hE⟩ := hs p d k S
  obtain ⟨D, hD⟩ := ht p d k E δ
  refine ⟨D, fun t hdeg hy => hD t hdeg ?_⟩
  obtain ⟨y₀, y₁, h0, h01, hw⟩ := hy
  have hc' : mvPolynomialToExtensionField p d k c ≠ 0 := by
    intro h; apply hc; apply mvPolynomialToExtensionField_inj p d k; rw [h, map_zero]
  refine ⟨mvPolynomialToExtensionField p d k c * y₀, mvPolynomialToExtensionField p d k c * y₁, mul_ne_zero hc' h0, ?_, ?_⟩
  · rw [← h01]; ring
  · intro w
    exact ⟨hE y₀ (fun w => (hw w).1) w, hE y₁ (fun w => (hw w).2) w⟩

theorem northcottRationalFunctionField_of_boundingSet (hs : ScalingToStandardBoundingSet) (ht : StandardBoundingSetBound) : NorthcottRationalFunctionField := northcottRationalFunctionField_of_root (rootOfBoundedPolynomial_of hs ht)

end PadicSections.G.StandardBoundingSetNorthcott
