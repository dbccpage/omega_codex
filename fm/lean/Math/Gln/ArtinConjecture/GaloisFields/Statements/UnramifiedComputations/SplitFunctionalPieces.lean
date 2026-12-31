import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.SplitFunctionalHypotheses
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.SplitDistributionPieces
open ArtinGalois.EllipticWhittakerLocal

def rhoP (q : ℝ) (α : Multiset ℂ) : ℂ := ((α ×ˢ α).map fun p : ℂ × ℂ => 1 - p.1 * conj p.2 / (q : ℂ)).prod

def Cond {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G)
    {m : ℕ} (t : Q.x.G (m + 1)) : Prop :=
  ∀ a b : Fin (m + 1), b.val = a.val + 1 →
    (∀ y : Q.x.K, ‖y‖ ≤ 1 → Q.D.ψ (t.val a a * (t.val b b)⁻¹ * y) = 1) ∧
    ∃ y : Q.x.K, ‖y‖ ≤ Q.x.q ∧ Q.D.ψ (t.val a a * (t.val b b)⁻¹ * y) ≠ 1

def KappaNe : Prop := ∀ (m : ℕ) (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  (G : Glob F k) (Q : QS G) (t : Q.x.G (m + 1)), t.val.IsDiag → Cond Q t →
  Q.SplitWhittakerOfTestFunction (ArtinGalois.AutomorphicHeckeAnalysis.SplitWeightDensity.splitCentreMaximalCompactIndicator Q t) 1 1 ≠ 0

def DualEx : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (w : RamanujanSelberg.Pl k) (φ : RamanujanSelberg.G k n → ℂ)
  (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n), ArtinGalois.Aut.Loc w φ σ → ∃ σ₂ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n, σ.IsDual σ₂

def SatBd : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (w : RamanujanSelberg.Pl k) (φ : RamanujanSelberg.G k n → ℂ)
  (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n) (v : σ.V), v ≠ 0 → (∀ g ∈ RamanujanSelberg.KO (LocalCorrespondence.lf w).v n, σ.π g v = v) → ArtinGalois.Aut.Loc w φ σ →
  ∃ α : Multiset ℂ, ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedSplitDistribution.HasLocalSatakeParameters σ v α ∧ ∀ a ∈ α, ‖a‖ ≤ ((LocalCorrespondence.lf w).q : ℝ) ^ (1 / 2 - 1 / ((n : ℝ) ^ 2 + 1))

def RhoBd : Prop := ∀ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (q : ℝ) (α : Multiset ℂ), 2 ≤ q → α.card = N →
  (∀ a ∈ α, ‖a‖ ≤ q ^ (1 / 2 - 1 / ((N : ℝ) ^ 2 + 1))) →
  (rhoP q α).im = 0 ∧ C⁻¹ ≤ (rhoP q α).re ∧ (rhoP q α).re ≤ C

def HeckeUnitDistributionFormula : Prop := ∀ (m : ℕ) (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  (G : Glob F k) (Q : QS G) (t : Q.x.G (m + 1)), t.val.IsDiag → Cond Q t →
  ∃ A : ℂ, ∀ (φ : RamanujanSelberg.G k (m + 1) → ℂ) (σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)) (v : σ₁.V) (α : Multiset ℂ), v ≠ 0 →
    ArtinGalois.Aut.Loc Q.w φ σ₁ → σ₁.IsDual σ₂ → ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedSplitDistribution.HasLocalSatakeParameters σ₁ v α →
    Q.Bv (ArtinGalois.AutomorphicHeckeAnalysis.SplitWeightDensity.splitCentreMaximalCompactIndicator Q t) σ₁ σ₂ (A * rhoP (Q.x.q : ℝ) α) ∧
    ∀ b : ℂ, Q.Bv (ArtinGalois.AutomorphicHeckeAnalysis.SplitWeightDensity.splitCentreMaximalCompactIndicator Q t) σ₁ σ₂ b → b = A * rhoP (Q.x.q : ℝ) α

def SplitDistributionUnramifiedOfPieces : Prop := KappaNe → DualEx → SatBd → RhoBd → HeckeUnitDistributionFormula → ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedSplitDistribution.SplitDistributionUnramified
end ArtinGalois.AutomorphicHeckeAnalysis.SplitDistributionPieces
