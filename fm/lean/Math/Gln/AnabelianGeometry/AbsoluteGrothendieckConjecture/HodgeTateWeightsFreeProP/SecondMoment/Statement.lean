import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.Statement

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.D

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.B

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def fourierInversionCoeffBound : Prop :=
  ∀ (d n : ℕ) (f : MvPowerSeries (Fin d) ℂ_[p]) (P : ℝ),
    f ∈ tateAlgebraEqualRadius ℂ_[p] d (torsionPointRadius p n) → polyradiusGaussNorm (fun _ => torsionPointRadius p n) f ≤ P →
    ∀ a : Fin d → ℕ,
      ‖((p : ℂ_[p]) ^ (n * d))⁻¹ *
          ∑ ζ ∈ Fintype.piFinset (fun _ : Fin d => Polynomial.nthRootsFinset (p ^ n) (1 : ℂ_[p])),
            evalCpPowerSeries p (fun k => ζ k - 1) f * ∏ k, (ζ k ^ a k)⁻¹‖ ≤ (p : ℝ) ^ d * P

def secondMomentBound : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (x y : F) (ρ : H0 →* MulAut F),
    p ≠ 2 → isMarkedHodgeTateFreeProPAction p H0 F x y ρ →
    ∀ (V : Subgroup F) (H : Subgroup (padicInertiaSubgroup p)) (d : ℕ) (g : Fin d → V),
      IsOpen (V : Set F) → IsOpen (H : Set (padicInertiaSubgroup p)) → H ≤ H0 → actionPreservesSubgroup p ρ H V →
      IsFreeProPBasis p V d g →
      ∃ c : ℝ, ∀ (n : ℕ) (v : V), ‖weightQuadraticFourier p ρ V n v‖ ≤ (p : ℝ) ^ (2 * (n : ℝ) + c)

def secondMomentEquivariance : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (x y : F) (ρ : H0 →* MulAut F),
    p ≠ 2 → isMarkedHodgeTateFreeProPAction p H0 F x y ρ →
    ∀ (V : Subgroup F) (H : Subgroup (padicInertiaSubgroup p)) (hK : actionPreservesSubgroup p ρ H V),
      IsOpen (V : Set F) → H ≤ H0 →
      ∀ (n k : ℕ) (σ : H0) (hσ : (σ : padicInertiaSubgroup p) ∈ H) (τ : padicInertiaSubgroup p) (v : V),
        (p : ℤ_[p]) ^ n ∣ inertiaCyclotomicCharVal p τ - (k : ℤ_[p]) * inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p) →
        weightQuadraticFourier p ρ V n ((⟨ρ σ (v : F), (hK σ hσ (v : F)).2 v.2⟩ : V) ^ k) =
          τ • weightQuadraticFourier p ρ V n v

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.D
