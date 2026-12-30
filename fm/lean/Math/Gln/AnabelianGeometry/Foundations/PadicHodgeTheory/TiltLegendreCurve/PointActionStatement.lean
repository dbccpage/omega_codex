import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltLegendreCurve.LiftExistence
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

def LegendrePointMap₂ {B : Type} [Field B] {t : B} (T : B →+* B) (ht : T t = t) (h2 : (2 : B) ≠ 0) (h0 : t ≠ 0)
    (h1 : t ≠ 1) : Pt t → Pt t
  | .zero => 0
  | .some x y h => .some (T x) (T y) (legendre_nonsingular_of_equation₂ h2 h0 h1 (by
      have e := legendre_equation_of_coords₂ (⟨h, rfl⟩ : HasAffineCoordinates₂ (WeierstrassCurve.Affine.Point.some x y h) x y)
      have := congrArg T e
      simp only [map_pow, map_mul, map_sub, map_one, ht] at this
      exact this))

def TiltOfTwistedPowerIsRingHom : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ B : Type) [Field Ω] [Field κ] [NormedField B] [Algebra κ B]
    (b : ConstantFieldWithResidueMap l Ω κ) (ρ : ℝ) (sh : B → ℂ_[l]) (fl : ℂ_[l] → B), NormedTilt b ρ B sh fl → CharP B l → (l : ℝ)⁻¹ ≤ ρ → ρ < 1 →
  ∀ (σ : Au l) (m : ℕ), (∀ z, ‖σ z‖ = ‖z‖) → ∃ T : B →+* B, (∀ x, ‖T x‖ = ‖x‖) ∧
    ∀ x, ‖x‖ ≤ 1 → ‖T x - fl (σ (sh x) ^ l ^ m)‖ ≤ ρ

def PointMapCommutesWithRationalMap : Prop := ∀ (l : ℕ) [Fact l.Prime] (κ B : Type) [Field κ] [Field B] [Algebra κ B] (a : κ) (ε : ℤˣ),
  l ≠ 2 → CharP κ l → IsAlgClosed κ → PadicSections.V.IsAlgebraicOverFiniteField κ → IsAlgClosed B → IsSupersingularParameter l ε a →
  ∀ (T : B →+* B) (ht : T (algebraMap κ B a) = algebraMap κ B a) (h2 : (2 : B) ≠ 0) (h0 : algebraMap κ B a ≠ 0)
    (h1 : algebraMap κ B a ≠ 1), (∀ c : κ, c ^ l ^ 2 = c → T (algebraMap κ B c) = algebraMap κ B c) →
  ∀ I' : AddMonoid.End (Pt (algebraMap κ B a)), IsRationalEndomorphism (algebraMap κ B a) (Set.range (algebraMap κ B)) I' →
    ∀ p, I' (LegendrePointMap₂ T ht h2 h0 h1 p) = LegendrePointMap₂ T ht h2 h0 h1 (I' p)

end PadicSections.G.LocalCurveModels
