import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Statements.PolynomialFunctions

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open ProPGrothendieck.SurfaceActionLimitTower
def SurjectionGeometricOnHomology : Prop := ForAllMapsToUnipotentCompletion fun _ i _ _ g _ => i → g
def ForAllMapsToPuncturedLine (T : ℕ → Prop → Prop → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Ω P Q : Type) [Field Ω] [Algebra ℚ_[p] Ω] [Algebra (PadicAlgCl p) Ω] [IsScalarTower ℚ_[p] (PadicAlgCl p) Ω] [IsAlgClosed Ω]
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
    (M M' : IntermediateField (PadicAlgCl p) Ω) C C' (h : Ge M →* P) (h' : Ge M' →* Q) (φ : P → MetabelianPolynomialFunctions (PadicAlgCl p) Q →ₐ[PadicAlgCl p] PadicAlgCl p) (R : ((P →* Q) → Prop) → Prop),
    p ≠ 2 → IsProPCurveGroup p C h → IsProPCurveGroup p C' h' → (∃ t, M' = IntermediateField.adjoin (PadicAlgCl p) {t}) →
    (∃ l : Fin 6 → MetabelianPolynomialFunctions (PadicAlgCl p) Q, LinearIndependent (PadicAlgCl p) l ∧ ∀ i, Ad' (l i)) →
    (∀ x y, IsUnipotentPointProduct (φ x) (φ y) (φ (x * y))) → (∀ f, Continuous (φ · f)) → (∀ l, Ad' l → (∀ x, φ x l = 0) → l = 0) →
    (∀ m : P → PadicAlgCl p, Continuous m → (∀ x y, m (x * y) = m x + m y) → ∃ l, Ad' l ∧ ∀ x, φ x l = m x) →
    (∀ S, R S ↔ ∃! f : M' →ₐ[PadicAlgCl p] M, ∃ (θ : Ω ≃ₐ[PadicAlgCl p] Ω) (ψ : P →* Q), (∀ z : M', θ z = f z) ∧ (∀ (u : Ge M) (u' : Ge M'), (∀ x, u.1 (θ x) = θ (u'.1 x)) → ψ (h u) = h' u') ∧ S ψ) →
    T p (∃ S : Finset Ω, ∀ (s : Ω ≃ₐ[ℚ_[p]] Ω) (κ : MulAut P) (κ' : MulAut Q), (∀ x ∈ S, s x = x) → (∀ u : Ge M, ∃ v : Ge M, (∀ x, v.1 (s x) = s (u.1 x)) ∧ h v = κ (h u)) →
        (∀ u : Ge M', ∃ v : Ge M', (∀ x, v.1 (s x) = s (u.1 x)) ∧ h' v = κ' (h' u)) → ∃ γ, ∀ x, ∃ w d, (∀ f f', f'.1 = f.1 ∘ κ' → w f = φ x f') ∧ IsUnipotentPointProduct (φ (κ x)) γ d ∧ IsUnipotentPointProduct γ w d)
      (R fun ψ => ∀ l, Ad' l → ∀ x, φ x l = l.1 (ψ x))
def PuncturedLineMapsGeometric : Prop := ForAllMapsToPuncturedLine fun _ i g => i → g
def PuncturedLineExamples₃ : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 → (¬ ForAllMapsToPuncturedLine fun p i _ => p = q → ¬ i) ∧ ¬ ForAllMapsToPuncturedLine fun p _ g => p = q → g
def NonhyperellipticGaloisAction : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω Q : Type) [Field Ω] [Algebra ℚ_[p] Ω] [Algebra (PadicAlgCl p) Ω] [IsScalarTower ℚ_[p] (PadicAlgCl p) Ω] [IsAlgClosed Ω]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] (M : IntermediateField (PadicAlgCl p) Ω) (h : Ge M →* Q) (S : Finset Ω),
    p ≠ 2 → IsProPCurveGroup p ∅ h → (∀ t : M, Module.finrank (IntermediateField.adjoin (PadicAlgCl p) {t}) M ≠ 2) → (∃ l : Fin 12 → MetabelianPolynomialFunctions (PadicAlgCl p) Q, LinearIndependent (PadicAlgCl p) l ∧ ∀ i, Ad' (l i)) →
    ∃ (ψ : Q →* ℂ_[p]) (r : ℕ) (c : Fin r → Q → ℂ_[p]), IsLocallyConstant ψ ∧ 10 ≤ r ∧
      (∀ d : Q → ℂ_[p], (Continuous d ∧ ∀ x y, d (x * y) = d x + ψ x * d y) ↔ ∃! a : (Fin r → ℂ_[p]) × ℂ_[p], ∀ x, d x = ∑ i, a.1 i * c i x + a.2 * (ψ x - 1)) ∧
      ∀ (f : MvPolynomial (Fin r × Fin r) ℂ_[p]) n, f.IsHomogeneous n → (∀ (s : Ω ≃ₐ[ℚ_[p]] Ω) (κ : MulAut Q) (ρ : Fin r × Fin r → ℂ_[p]), (∀ x ∈ S, s x = x) →
        (∀ u : Ge M, ∃ v : Ge M, (∀ x, v.1 (s x) = s (u.1 x)) ∧ h v = κ (h u)) → (∀ x, κ x * x⁻¹ ∈ (commutator Q).topologicalClosure) →
        (∀ j, ∃ b, ∀ x, c j (κ x) = ∑ i, ρ (i, j) * c i x + b * (ψ x - 1)) → MvPolynomial.eval ρ f = 0) → f = 0
end ProPGrothendieck.HyperbolicCurves
