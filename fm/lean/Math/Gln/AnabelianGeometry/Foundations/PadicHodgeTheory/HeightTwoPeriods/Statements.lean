import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.HeightTwoPeriods
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory

def PeriodFrobeniusEigenvalue : Prop := ∀ (l f : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) ρ (R K : Type) [NormedCommRing R] [NormedCommRing K]
    (P : HeightTwoPeriodRing k ρ f R) (D : PolarGapData 0 (IntegerSubring₃ k)) (C : PolarGapLaurentChart D ℂ_[l] K) [Module ℚ_[l] (C.toCe.Z l)] (V : Cv P C) (lam : ℂ_[l]) (ε : ℤˣ),
  D.Γ = {(0, 0)} → lam ∈ k.1 → lam ^ l ^ 2 = lam → (∀ p i, (D.a p 0 i : ℂ_[l]) ∈ Subring.closure {lam}) →
  C.LiftsCoefficientMap C (· ^ l ^ 2) ρ (((ε : ℤ) * l) • AddMonoidHom.id (C.toCe.Z l)) →
  ∀ x, ∃ h : V.lg (0, 0) x ∈ P.R₀, P.φ ⟨_, h⟩ = (ε : ℤ) • l • (⟨_, h⟩ : P.R₀)

def OriginPeriodInjective : Prop := ∀ (l f : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) ρ (R K : Type) [NormedCommRing R] [NormedCommRing K]
    (P : HeightTwoPeriodRing k ρ f R) (D : PolarGapData 0 (IntegerSubring₃ k)) (C : PolarGapLaurentChart D ℂ_[l] K) [Module ℚ_[l] (C.toCe.Z l)] (V : Cv P C) (lam : ℂ_[l]) (ε : ℤˣ),
  D.Γ = {(0, 0)} → lam ∈ k.1 → lam ^ l ^ 2 = lam → (∀ p i, (D.a p 0 i : ℂ_[l]) ∈ Subring.closure {lam}) →
  C.LiftsCoefficientMap C (· ^ l ^ 2) ρ (((ε : ℤ) * l) • AddMonoidHom.id (C.toCe.Z l)) →
  ∀ x, V.lg (0, 0) x = 0 → x = 0

end PadicSections.G.LocalCurveModels
