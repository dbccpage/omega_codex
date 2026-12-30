import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.LocalWeights
import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.KirillovWitnesses
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.SplitWeightDensity
open ArtinGalois.EllipticWhittakerLocal

def splitCentreMaximalCompactIndicator {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G)
    {n : ℕ} (t : Q.x.G n) (s : Matrix (Fin n) (Fin n) Q.x.K) : ℂ :=
  if ∃ z : Q.x.Kˣ, (∀ i j, ‖((z : Q.x.K)⁻¹ • ((t⁻¹ : Q.x.G n).val * s * t.val)) i j‖ ≤ 1) ∧
      ‖((z : Q.x.K)⁻¹ • ((t⁻¹ : Q.x.G n).val * s * t.val)).det‖ = 1 then 1 else 0

def SplitDistributionFormula : Prop := ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k]
  [Algebra F k] (G : Glob F k) (Q : QS G) (t : Q.x.G (m + 1)), t.val.IsDiag →
  (∀ a b : Fin (m + 1), b.val = a.val + 1 →
    (∀ y : Q.x.K, ‖y‖ ≤ 1 → Q.D.ψ (t.val a a * (t.val b b)⁻¹ * y) = 1) ∧
    ∃ y : Q.x.K, ‖y‖ ≤ Q.x.q ∧ Q.D.ψ (t.val a a * (t.val b b)⁻¹ * y) ≠ 1) →
  ∃ a₀ κ : ℂ, κ ≠ 0 ∧ Q.SplitWhittakerOfTestFunction (splitCentreMaximalCompactIndicator Q t) 1 1 = κ ∧
    ∀ (c : ℂ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), c ≠ 0 → (∀ s, (Q.x.q : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) < ‖s.det‖ → ‖s.det‖ ≤ 1 → Φ s = c * splitCentreMaximalCompactIndicator Q t s) →
    ∀ (φ : RamanujanSelberg.G k (m + 1) → ℂ) (a : Multiset ℂ) (σ₁ : LocalCorrespondence.Irr Q.x (m + 1)), RamanujanSelberg.Sat Q.w φ a → ArtinGalois.Aut.Loc Q.w φ σ₁ →
      (∃ σ₂ : LocalCorrespondence.Irr Q.x (m + 1), σ₁.IsDual σ₂) ∧ ∀ σ₂ : LocalCorrespondence.Irr Q.x (m + 1), σ₁.IsDual σ₂ →
        ∃ ρ : ℝ, C⁻¹ ≤ ρ ∧ ρ ≤ C ∧ Q.Bv Φ σ₁ σ₂ (c * a₀ * ρ) ∧ ∀ b : ℂ, Q.Bv Φ σ₁ σ₂ b → b = c * a₀ * ρ

def SplitWeightOfDistributionFormula : Prop := SplitDistributionFormula → ArtinGalois.AutomorphicHeckeAnalysis.Uw.LocExM → ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedLocalWeights.SplitLocalWeightFormula
end ArtinGalois.AutomorphicHeckeAnalysis.SplitWeightDensity
