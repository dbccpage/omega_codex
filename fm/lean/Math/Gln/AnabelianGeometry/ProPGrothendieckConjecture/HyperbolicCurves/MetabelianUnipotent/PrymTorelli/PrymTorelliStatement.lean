import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Statements.PolynomialFunctions

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves.PrymTorelli
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (ψ : Q →* ℂ_[p])
def IsContinuousTwistedCocycle₃ (c : Q → ℂ_[p]) : Prop := Continuous c ∧ ∀ x y, c (x * y) = c x + ψ x * c y
def IsTwistedCoboundary₂ (c : Q → ℂ_[p]) : Prop := ∃ b, ∀ x, c x = b * (ψ x - 1)
def IsPrimePowerTorsionCharacter : Prop := Continuous ψ ∧ ∃ n, ψ ^ p ^ n = 1
end
def ForAllCurvePairsWithCharacters (T : ℕ → (_ _ _ : Prop) → Prop) : Prop := ∀ (p g : ℕ) [Fact p.Prime] (Ω P Q : Type) [Field Ω] [Algebra ℚ_[p] Ω] [Algebra (PadicAlgCl p) Ω] [IsScalarTower ℚ_[p] (PadicAlgCl p) Ω] [IsAlgClosed Ω]
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] (M M' : IntermediateField (PadicAlgCl p) Ω) (h : Ge M →* P) (h' : Ge M' →* Q)
  (a b : Fin g → P) (a' b' : Fin g → Q) (S : Set (Q →* ℂ_[p])), p ≠ 2 → IsProPCurveGroup p ∅ h → IsProPCurveGroup p ∅ h' → IsProPSurfaceGroup p a b → IsProPSurfaceGroup p a' b' → 6 ≤ g → (∀ t : M', Module.finrank (IntermediateField.adjoin (PadicAlgCl p) {t}) M' ≠ 2) → (∀ ψ ∈ S, IsPrimePowerTorsionCharacter ψ) →
  T p (∀ F : Finset (Q × ℂ_[p]), (∀ z ∈ F, ∃ l, IsContinuousTwistedCocycle₃ (1 : Q →* ℂ_[p]) l ∧ l z.1 ≠ 0) → ∃ ψ ∈ S, ∀ z ∈ F, ψ z.1 ≠ z.2)
    (∀ ψ ∈ S, ∃ (ψ₀ : P →* ℂ_[p]) (β : (Q → ℂ_[p]) →ₗ[ℂ_[p]] P → ℂ_[p]) (F : Finset Ω), IsPrimePowerTorsionCharacter ψ₀ ∧ ∀ c, IsContinuousTwistedCocycle₃ ψ c → IsContinuousTwistedCocycle₃ ψ₀ (β c) ∧ (IsTwistedCoboundary₂ ψ₀ (β c) ↔ IsTwistedCoboundary₂ ψ c) ∧ ∀ (s : Ω ≃ₐ[ℚ_[p]] Ω) (μ : MulAut P) (κ : MulAut Q), (∀ x ∈ F, s x = x) →
      (∀ u : Ge M, ∃ v : Ge M, (∀ x, v.1 (s x) = s (u.1 x)) ∧ h v = μ (h u)) → (∀ u : Ge M', ∃ v : Ge M', (∀ x, v.1 (s x) = s (u.1 x)) ∧ h' v = κ (h' u)) → IsTwistedCoboundary₂ ψ₀ (β (c ∘ κ) - β c ∘ μ))
    (Nonempty (M' ≃ₐ[PadicAlgCl p] M))
def GaloisPrymTorelliTheorem : Prop := ForAllCurvePairsWithCharacters fun _ d e i => d → e → i
def PrymTorelliHypothesesOccur : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ ForAllCurvePairsWithCharacters fun p d e _ => p = q → d → ¬ e
end ProPGrothendieck.HyperbolicCurves.PrymTorelli
