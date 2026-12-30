import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.JacobiSumWeights.MetabelianRigidity.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.RankOne.Statement
import Gln.AnabelianGeometry.TameKummerData.MarkedActions.PowerSubstitution

namespace AbsoluteGrothendieck.JacobiSumWeightsMetabelianRigidity.B

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.JacobiSumWeightsMetabelianRigidity

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def shiftedEval (ξ : Fin 2 → ℂ_[p]) (r : padicIntPowerSeriesTwo p) : ℂ_[p] :=
  ∑' k : Fin 2 →₀ ℕ, (rankOneBaseCp p).ι (MvPowerSeries.coeff k r) * (ξ 0 - 1) ^ (k 0) * (ξ 1 - 1) ^ (k 1)

def characterGeneratorValues {F : Type} [Group F] (x y : F) (ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ) : Fin 2 → ℂ_[p] :=
  ![((ψ (toTopSubgroup x) : ℂ_[p]ˣ) : ℂ_[p]), ((ψ (toTopSubgroup y) : ℂ_[p]ˣ) : ℂ_[p])]

def lineFactorCocycleRelation {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    (x y : F) (ρ ρ' : H0 →* MulAut F) (μ : H0 → padicIntPowerSeriesTwo p) : Prop :=
  ∀ ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ, IsPPowerOrderChar p ⊤ ψ → isOffWalls p x y ψ →
    ∀ φ H c φ' H' c', isCrossedHomLine p ρ ψ φ H c → isCrossedHomLine p ρ' ψ φ' H' c' →
      ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ∃ G0 : Subgroup (padicInertiaSubgroup p), IsOpen (G0 : Set (padicInertiaSubgroup p)) ∧
        G0 ≤ H ⊓ H' ∧ ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ G0 →
          ∃ ω : ℂ_[p], (∃ n : ℕ, ω ^ (p ^ n) = 1) ∧
            c σ = ω * shiftedEval p (characterGeneratorValues p x y ψ) (μ σ) ^ e * c' σ

def scalarCocycleLineFactorRatio : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (x y : F)
    (ρ ρ' : H0 →* MulAut F) (Φ : F → TameKummerData.NoncommPadicPowerSeries p (Fin 2))
    (γ γ' : H0 → F) (ρJ ρJ' : H0 → TameKummerData.twoFiniteCusps.End' p) (D : TameKummerData.G5Data (padicIntPowerSeriesTwo p))
    (μ : H0 → padicIntPowerSeriesTwo p),
    p ≠ 2 → isMarkedHodgeTateFreeProPAction p H0 F x y ρ → isMarkedHodgeTateFreeProPAction p H0 F x y ρ' → isMagnusModelIso p x y Φ →
    (D.T0 : padicIntPowerSeriesTwo p) = 1 + MvPowerSeries.X 0 → (D.T1 : padicIntPowerSeriesTwo p) = 1 + MvPowerSeries.X 1 →
    TameKummerData.twoFiniteCusps.Marked (cyclotomicCharRestrict p H0) ⊤ ρJ → TameKummerData.twoFiniteCusps.Marked (cyclotomicCharRestrict p H0) ⊤ ρJ' →
    (∀ σ u, ρJ σ (Φ u) = Φ (γ σ * ρ σ u * (γ σ)⁻¹)) →
    (∀ σ u, ρJ' σ (Φ u) = Φ (γ' σ * ρ' σ u * (γ' σ)⁻¹)) →
    TameKummerData.S6Close TameKummerData.twoFiniteCusps ⊤ ρJ ρJ' → (∀ σ, TameKummerData.aMuIs D ρJ ρJ' σ (μ σ)) →
      lineFactorCocycleRelation p x y ρ ρ' μ

def senFinitenessSameWeights : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (x y : F)
    (ρ ρ' : H0 →* MulAut F) (ζ : ℕ → ℂ_[p]) (h : ℤ_[p]ˣ) (D : TameKummerData.G5Data (padicIntPowerSeriesTwo p))
    (μ : H0 → padicIntPowerSeriesTwo p),
    p ≠ 2 → isMarkedHodgeTateFreeProPAction p H0 F x y ρ → isMarkedHodgeTateFreeProPAction p H0 F x y ρ' → isCompatiblePrimitiveRootSystem₂ p ζ →
    hasJacobiSumWeights p ρ x y ζ h → hasJacobiSumWeights p ρ' x y ζ h →
    (D.T0 : padicIntPowerSeriesTwo p) = 1 + MvPowerSeries.X 0 → (D.T1 : padicIntPowerSeriesTwo p) = 1 + MvPowerSeries.X 1 →
    (∀ σ, D.NN (μ σ)) →
    (∀ s t, μ (s * t) = μ s * TameKummerData.padicIntPowerSubst ((cyclotomicCharRestrict p H0 s : ℤ_[p]ˣ) : ℤ_[p]) (μ t)) →
    lineFactorCocycleRelation p x y ρ ρ' μ →
    ∀ m : ℕ, ∃ S : Finset (TameKummerData.PadicBivariateSeries p), ∀ s : H0,
      ‖(((cyclotomicCharRestrict p H0 s : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ)) →
      ∃ t ∈ S, TameKummerData.InJ p m (MvPowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (μ s) - t)

def torsionVanishingIdealMem : Prop :=
  ∀ (m : ℕ) (r : padicIntPowerSeriesTwo p), (∀ ξ : Fin 2 → ℂ_[p], (∀ i, ξ i ^ (p ^ m) = 1) → shiftedEval p ξ r = 0) →
    TameKummerData.InJ p m (MvPowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) r)

def lineWeightUnique : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (x y : F) (ρ : H0 →* MulAut F)
    (ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ),
    p ≠ 2 → isMarkedHodgeTateFreeProPAction p H0 F x y ρ → IsPPowerOrderChar p ⊤ ψ → ψ ≠ 1 → ∀ w w' : ℤ,
      HasCohomologyWeights p ρ ⊤ ψ 1 ![w] → HasCohomologyWeights p ρ ⊤ ψ 1 ![w'] → w = w'

def torsionPointEvalInvariance : Prop :=
  ∀ (m : ℕ) (ξ : Fin 2 → ℂ_[p]), (∀ i, ξ i ^ (p ^ m) = 1) →
    (∀ r s : padicIntPowerSeriesTwo p, shiftedEval p ξ (r - s) = shiftedEval p ξ r - shiftedEval p ξ s) ∧
    (∀ r s : padicIntPowerSeriesTwo p, shiftedEval p ξ (r * s) = shiftedEval p ξ r * shiftedEval p ξ s) ∧
    (∀ (c : ℤ_[p]) (r : padicIntPowerSeriesTwo p), (p : ℤ_[p]) ^ m ∣ c - 1 →
      shiftedEval p ξ (TameKummerData.padicIntPowerSubst c r) = shiftedEval p ξ r) ∧
    ∀ (D : TameKummerData.G5Data (padicIntPowerSeriesTwo p)) (r : padicIntPowerSeriesTwo p),
      (D.T0 : padicIntPowerSeriesTwo p) = 1 + MvPowerSeries.X 0 → (D.T1 : padicIntPowerSeriesTwo p) = 1 + MvPowerSeries.X 1 →
      D.NN r → (ξ 0 = 1 ∨ ξ 1 = 1 ∨ ξ 0 * ξ 1 = 1) → shiftedEval p ξ r = 1

def senFinitenessAtTorsionPoint : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (x y : F)
    (ρ ρ' : H0 →* MulAut F) (ζ : ℕ → ℂ_[p]) (h : ℤ_[p]ˣ) (D : TameKummerData.G5Data (padicIntPowerSeriesTwo p))
    (μ : H0 → padicIntPowerSeriesTwo p),
    p ≠ 2 → isMarkedHodgeTateFreeProPAction p H0 F x y ρ → isMarkedHodgeTateFreeProPAction p H0 F x y ρ' → isCompatiblePrimitiveRootSystem₂ p ζ →
    hasJacobiSumWeights p ρ x y ζ h → hasJacobiSumWeights p ρ' x y ζ h →
    (D.T0 : padicIntPowerSeriesTwo p) = 1 + MvPowerSeries.X 0 → (D.T1 : padicIntPowerSeriesTwo p) = 1 + MvPowerSeries.X 1 →
    (∀ σ, D.NN (μ σ)) →
    (∀ s t, μ (s * t) = μ s * TameKummerData.padicIntPowerSubst ((cyclotomicCharRestrict p H0 s : ℤ_[p]ˣ) : ℤ_[p]) (μ t)) →
    lineFactorCocycleRelation p x y ρ ρ' μ →
    ∀ (m : ℕ) (ξ : Fin 2 → ℂ_[p]), (∀ i, ξ i ^ (p ^ m) = 1) →
      Set.Finite {v : ℂ_[p] | ∃ s : H0,
        ‖(((cyclotomicCharRestrict p H0 s : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ)) ∧
        shiftedEval p ξ (μ s) = v}

end

end AbsoluteGrothendieck.JacobiSumWeightsMetabelianRigidity.B
