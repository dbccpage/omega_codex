import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenWeights


noncomputable section

namespace ProPGrothendieck
open NormedSpace

section
variable (p : ℕ) [Fact p.Prime] {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [Algebra (PadicAlgCl p) Ω] {d : ℕ} (ρ : (Ω ≃ₐ[F] Ω) →* GL (Fin d) ℤ_[p]) (V : ValuationSubring Ω)

def SenAtEveryPrime (Θ : Matrix (Fin d) (Fin d) ℂ_[p]) : Prop := HasBasisRelationNearIdentity p ρ V fun c P P' => ∀ l : ℤ_[p], ‖l‖ < (p : ℝ)⁻¹ → exp (zC p l) = c → P' = exp (zC p l • Θ) * P

end

def ForAllCurveRepresentationsUnramifiedOutsideAtEveryPrime (T : ∀ (p : ℕ) [Fact p.Prime] (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] [Algebra (PadicAlgCl p) Ω] (d : ℕ),
    ((Ω ≃ₐ[F] Ω) →* GL (Fin d) ℤ_[p]) → Set (ValuationSubring Ω) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F Ω : Type) [Field F] [Field Ω] [Algebra ℚ_[p] F] [Algebra F Ω] [Algebra ℚ_[p] Ω] [Algebra (PadicAlgCl p) Ω] [IsScalarTower ℚ_[p] F Ω]
    [IsScalarTower ℚ_[p] (PadicAlgCl p) Ω] [IsAlgClosure F Ω] (D : Set (ValuationSubring F)) (d : ℕ) (ρ : (Ω ≃ₐ[F] Ω) →* GL (Fin d) ℤ_[p]),
    2 ≤ p → (⊤ : IntermediateField ℚ_[p] F).FG → Algebra.trdeg ℚ_[p] F = 1 → D.Finite → Continuous ρ →
    (∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → V.comap (algebraMap F Ω) ∉ D → ∀ s : Ω ≃ₐ[F] Ω, (∀ y ∈ V, V.valuation (s y - y) < 1) → ρ s = 1) →
    T p F Ω d ρ {V | IsPlaceTrivialOnConstants ℚ_[p] V ∧ V.comap (algebraMap F Ω) ∉ D}

def SenPolynomialConstantAtEveryPrime : Prop := ForAllCurveRepresentationsUnramifiedOutsideAtEveryPrime fun p _ _ _ _ _ _ _ _ ρ O => ∀ V ∈ O, (∃! Θ, SenAtEveryPrime p ρ V Θ) ∧ ∀ W ∈ O, (∀ Θ Ξ, SenAtEveryPrime p ρ V Θ → SenAtEveryPrime p ρ W Ξ → Θ.charpoly = Ξ.charpoly) ∧ ∀ w, IsHodgeTateWithWeights p ρ V w → IsHodgeTateWithWeights p ρ W w

def ExistsDistinctHodgeTateWeightsInfiniteOrderAtEveryPrime : Prop := ∀ q : ℕ, q.Prime → 2 ≤ q → ¬ ForAllCurveRepresentationsUnramifiedOutsideAtEveryPrime fun p _ _ Ω _ _ _ _ _ ρ O => p = q → ∀ V ∈ O, ∀ w i j, IsHodgeTateWithWeights p ρ V w → w i ≠ w j →
  ∀ s, (∀ a : PadicAlgCl p, s (algebraMap _ Ω a) = algebraMap _ Ω a) → IsOfFinOrder (ρ s)

end ProPGrothendieck
