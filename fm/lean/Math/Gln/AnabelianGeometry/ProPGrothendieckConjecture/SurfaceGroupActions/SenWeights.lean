import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Statement

noncomputable section
namespace ProPGrothendieck
open NormedSpace
section
variable (p : ℕ) [Fact p.Prime] {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [Algebra (PadicAlgCl p) Ω] {d : ℕ} (ρ : (Ω ≃ₐ[F] Ω) →* GL (Fin d) ℤ_[p]) (V : ValuationSubring Ω)
def zC : ℤ_[p] →+* ℂ_[p] := (algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom
def HasBasisRelationNearIdentity (T : ℂ_[p] → Matrix (Fin d) (Fin d) ℂ_[p] → Matrix (Fin d) (Fin d) ℂ_[p] → Prop) : Prop :=
  ∃ (P : GL (Fin d) ℂ_[p]) (U : OpenSubgroup (Ω ≃ₐ[F] Ω)), ∀ s ∈ U, (∀ y, s y ∈ V ↔ y ∈ V) → ∀ σ : ℂ_[p] →+* ℂ_[p], Continuous σ →
    (∀ a b : PadicAlgCl p, s (algebraMap _ Ω a) = algebraMap _ Ω b → σ a = b) →
    T (zC p (cyclotomicCharacter Ω p s.toRingEquiv : ℤ_[p]ˣ)) P ((ρ s).1.map (zC p) * P.1.map σ)
def Sen (Θ : Matrix (Fin d) (Fin d) ℂ_[p]) : Prop := HasBasisRelationNearIdentity p ρ V fun c P P' => ∀ l : ℤ_[p], ‖l‖ < 1 → exp (zC p l) = c → P' = exp (zC p l • Θ) * P
def IsHodgeTateWithWeights (w : Fin d → ℤ) : Prop := HasBasisRelationNearIdentity p ρ V fun c P P' => P' = P * Matrix.diagonal fun i => c ^ w i
end
def AWs (T : ∀ (p : ℕ) [Fact p.Prime] (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] [Algebra (PadicAlgCl p) Ω] (d : ℕ),
    ((Ω ≃ₐ[F] Ω) →* GL (Fin d) ℤ_[p]) → Set (ValuationSubring Ω) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F Ω : Type) [Field F] [Field Ω] [Algebra ℚ_[p] F] [Algebra F Ω] [Algebra ℚ_[p] Ω] [Algebra (PadicAlgCl p) Ω] [IsScalarTower ℚ_[p] F Ω]
    [IsScalarTower ℚ_[p] (PadicAlgCl p) Ω] [IsAlgClosure F Ω] (D : Set (ValuationSubring F)) (d : ℕ) (ρ : (Ω ≃ₐ[F] Ω) →* GL (Fin d) ℤ_[p]),
    p ≠ 2 → (⊤ : IntermediateField ℚ_[p] F).FG → Algebra.trdeg ℚ_[p] F = 1 → D.Finite → Continuous ρ →
    (∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → V.comap (algebraMap F Ω) ∉ D → ∀ s : Ω ≃ₐ[F] Ω, (∀ y ∈ V, V.valuation (s y - y) < 1) → ρ s = 1) →
    T p F Ω d ρ {V | IsPlaceTrivialOnConstants ℚ_[p] V ∧ V.comap (algebraMap F Ω) ∉ D}
def SenPolynomialConstant : Prop := AWs fun p _ _ _ _ _ _ _ _ ρ O => ∀ V ∈ O, (∃! Θ, Sen p ρ V Θ) ∧ ∀ W ∈ O, (∀ Θ Ξ, Sen p ρ V Θ → Sen p ρ W Ξ → Θ.charpoly = Ξ.charpoly) ∧ ∀ w, IsHodgeTateWithWeights p ρ V w → IsHodgeTateWithWeights p ρ W w
def MWs : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ AWs fun p _ _ Ω _ _ _ _ _ ρ O => p = q → ∀ V ∈ O, ∀ w i j, IsHodgeTateWithWeights p ρ V w → w i ≠ w j →
  ∀ s, (∀ a : PadicAlgCl p, s (algebraMap _ Ω a) = algebraMap _ Ω a) → IsOfFinOrder (ρ s)
end ProPGrothendieck
