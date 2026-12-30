import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Statements.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LeafTheorem.LatticeCase
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.LeafBundle.Main

namespace AbsoluteGrothendieck.GaussPointSenTheory.PulledCocycle

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology

noncomputable section

def pulledCocycleIntegral : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (d e : ℕ)
    (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G)
    (O : baseLyingOverHodgeTateDatum d e act c up S) (L : LeafData S) (Y : leafFunctionData S L),
    isHodgeTateDatum p d e act c up → W4Norm S → S.sDom → S.taAreMonomialVariables →
    ∀ (R : ℕ) (H0 : Subgroup (padicInertiaSubgroup p))
      (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))),
    hasGaloisHodgeTateJetsCocycle p (d + 1 + e) R act H0 U →
    ∀ σ ∈ H0.comap O.res, ∀ i j, (U (O.res σ)).map (leafPullback₂ O Y) i j ∈ S.integralPowerSeries

def pulledCocycleAtOne : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (d e : ℕ)
    (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G)
    (O : baseLyingOverHodgeTateDatum d e act c up S) (L : LeafData S) (Y : leafFunctionData S L),
    isHodgeTateDatum p d e act c up → W4Norm S → S.sDom → S.taAreMonomialVariables →
    ∀ (R : ℕ) (H0 : Subgroup (padicInertiaSubgroup p))
      (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))),
    hasGaloisHodgeTateJetsCocycle p (d + 1 + e) R act H0 U →
    (U (O.res 1)).map (leafPullback₂ O Y) = 1

def pulledCocycleMul : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (d e : ℕ)
    (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G)
    (O : baseLyingOverHodgeTateDatum d e act c up S) (L : LeafData S) (Y : leafFunctionData S L),
    isHodgeTateDatum p d e act c up → W4Norm S → S.sDom → S.taAreMonomialVariables →
    ∀ (R : ℕ) (H0 : Subgroup (padicInertiaSubgroup p))
      (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))),
    hasGaloisHodgeTateJetsCocycle p (d + 1 + e) R act H0 U →
    ∀ σ ∈ H0.comap O.res, ∀ τ ∈ H0.comap O.res,
      (U (O.res (σ * τ))).map (leafPullback₂ O Y) =
        (U (O.res σ)).map (leafPullback₂ O Y) * ((U (O.res τ)).map (leafPullback₂ O Y)).map (Y.act σ)

def pulledCocycleContinuous : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (d e : ℕ)
    (act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e)))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (F : completeAlgClosedFieldWithAction p) (S : W4Base p F.Cp F.G)
    (O : baseLyingOverHodgeTateDatum d e act c up S) (L : LeafData S) (Y : leafFunctionData S L),
    isHodgeTateDatum p d e act c up → W4Norm S → S.sDom → S.taAreMonomialVariables →
    ∀ (R : ℕ) (H0 : Subgroup (padicInertiaSubgroup p))
      (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))),
    hasGaloisHodgeTateJetsCocycle p (d + 1 + e) R act H0 U →
    ∀ r ∈ admissibleNormRadii F.Cp p, ∀ ε : ℝ, 0 < ε → ∀ᶠ σ in 𝓝 (1 : F.G), σ ∈ H0.comap O.res →
      ∀ i j, polyradiusGaussNorm (fun _ : Fin S.g => r)
        ((U (O.res σ)).map (leafPullback₂ O Y) i j - (1 : Matrix (Fin R) (Fin R) S.PS) i j) ≤ ε

theorem gaussPointTheorem_of_tateBound_senOperator_jet (hB : ExistsGaussPointBase) (hT : tateBoundOnBasesOver) (hO1A : ExistsSenOperatorOnPowerSeries)
    (hO1 : SenOperatorOnGaussLeaf) (hJ : JetConditionOnGaussLeaf) (hUi : pulledCocycleIntegral) (hU1 : pulledCocycleAtOne)
    (hUm : pulledCocycleMul) (hUc : pulledCocycleContinuous) : GaussPointTheorem := by
  intro p _ hp3 d e act c up hHT hNo
  refine ⟨hB p hp3 d e act c up hHT hNo, fun F S O hW hD hTa => ?_⟩
  have hTS : openSubgroupLatticeActionStatement S := hT p hp3 d e act c up F S O
  refine ⟨hTS, fun L Y C0 hC0 => ⟨fun N =>
    AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafTheorem.top_LB p F.Cp F.G S hW hD hTa L Y (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.SingleRepresentationInvariance.latticeTateCondition_of_tateCondition S hTS) N, ?_⟩⟩
  intro R H0 U hG
  obtain ⟨H1, T0, n1, c', hSen⟩ := hO1A p hp3 d e act c up hHT R H0 U hG
  have hle : H1 ≤ H0 := hSen.2.1
  obtain ⟨hHo, hTm, hTs, n2, c'', hn2, hTb⟩ :=
    hO1 p hp3 d e act c up F S O L Y hHT hW hD hTa R H0 H1 U T0 n1 c' hG hSen
  obtain ⟨n5, -, hJ5⟩ :=
    hJ p hp3 d e act c up F S O L Y hHT hW hD hTa R H0 H1 U T0 n1 c' hG hSen
  let D : senModuleData S L Y :=
    { R := R
      H := H1.comap O.res
      H_open := hHo
      T := T0.map (leafPullbackCp O Y)
      T_mem := hTm
      U := fun σ => (U (O.res σ)).map (leafPullback₂ O Y)
      U_int := fun σ hσ i j =>
        hUi p hp3 d e act c up F S O L Y hHT hW hD hTa R H0 U hG σ (hle hσ) i j
      U_one := hU1 p hp3 d e act c up F S O L Y hHT hW hD hTa R H0 U hG
      U_mul := fun σ hσ τ hτ =>
        hUm p hp3 d e act c up F S O L Y hHT hW hD hTa R H0 U hG σ (hle hσ) τ (hle hτ)
      U_cont := by
        intro r hr ε hε
        filter_upwards [hUc p hp3 d e act c up F S O L Y hHT hW hD hTa R H0 U hG r hr ε hε]
          with σ hσ hσH
        exact hσ (hle hσH)
      U_sen := hTs
      n1 := max n2 n5
      n1_le := hn2.trans (le_max_left _ _)
      c := c''
      T_bound := fun n hn i j => hTb n (le_of_max_le_left hn) i j
      J := fun n hn χ hχ => hJ5 n (le_of_max_le_right hn) χ hχ
      C0 := C0
      dA_snorm_le := fun n hn x hx => hC0 n (hn2.trans ((le_max_left _ _).trans hn)) x hx }
  obtain ⟨C, C', N, hR, hL⟩ := AbsoluteGrothendieck.SenModuleBundle.SenLeafBundle₂.senModule_leafTheorem p F.Cp F.G S hW hD hTa L Y
    (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.SingleRepresentationInvariance.latticeTateCondition_of_tateCondition S hTS) D
  exact ⟨D, ⟨rfl, H1, T0, n1, c', hSen, rfl, fun σ _ i j => rfl, fun i j => rfl⟩, C, C', N, hR, hL⟩

theorem gaussPointTheoremOfLeafInput_of_gaussPointTheorem (h : GaussPointTheorem) : GaussPointTheoremOfLeafInput := by
  intro p _ hp3 d e act c up hHT hNo
  obtain ⟨hex, hall⟩ := h p hp3 d e act c up hHT hNo
  refine ⟨hex, fun F S O hW hD hTa => ?_⟩
  obtain ⟨hTS, hL⟩ := hall F S O hW hD hTa
  exact ⟨hTS, fun ⟨L, Y, C0, hC0⟩ => ⟨L, Y, C0, hC0, hL L Y C0 hC0⟩⟩

end

end AbsoluteGrothendieck.GaussPointSenTheory.PulledCocycle
