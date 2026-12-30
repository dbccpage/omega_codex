import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.InductionInStages.BlockLieDerivative
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.CellBounds.Main

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.LeviFunctionalBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.JacquetFunctionals GeneralLinearForms.Proofs₂.JacquetIntegralConvergence GeneralLinearForms.Proofs₂.SmoothFunctionsOfMatrixEntries

variable {n₁ n₂ : ℕ}

def ph (μ : Measure ℝ) (L₂ : List CharacterEntry) (G : GL (Fin (n₁ + n₂)) ℝ → ℂ) (b : GL (Fin n₂) ℝ) (m : GL (Fin n₁) ℝ) : ℂ :=
  P2 μ L₂ G (bl m 1 * bl 1 b) * mp m.val.det (-(n₂ : ℂ) / 2)

def pt (p : Fin n₁ × Fin n₁ × Bool) : Fin (n₁ + n₂) × Fin (n₁ + n₂) × Bool := (Fin.castAdd n₂ p.1, Fin.castAdd n₂ p.2.1, p.2.2)

def cp (n₂ : ℕ) (p : Fin n₁ × Fin n₁ × Bool) : ℂ := cX (-(n₂ : ℂ) / 2) (single p.1 p.2.1 (if p.2.2 then RCLike.I else 1))

def FirstBlockCoefficientSum (n₁ n₂ : ℕ) : ℝ := ∑ p : Fin n₁ × Fin n₁ × Bool, ‖cp n₂ p‖

theorem norm_cp_le_firstBlockCoefficientSum (p : Fin n₁ × Fin n₁ × Bool) : ‖cp n₂ p‖ ≤ FirstBlockCoefficientSum n₁ n₂ :=
  Finset.single_le_sum (f := fun p : Fin n₁ × Fin n₁ × Bool => ‖cp n₂ p‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ p)

theorem cc_nn : 0 ≤ FirstBlockCoefficientSum n₁ n₂ := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem P2_lin (μ : Measure ℝ) (L₂ : List CharacterEntry) (c : ℂ) (G G' : GL (Fin (n₁ + n₂)) ℝ → ℂ) (g : GL (Fin (n₁ + n₂)) ℝ) :
    P2 μ L₂ (c • G + G') g = c * P2 μ L₂ G g + P2 μ L₂ G' g := by
  unfold ArchimedeanRankinSelberg.P2
  rw [← smul_eq_mul, ← map_smul, ← map_add]
  congr 1
  funext m
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem blockDerivativeWord_aux (hp : ConcatenatedPartialIntegralSmooth) (μ : Measure ℝ) (hμ : IsSelfDualMeasure μ) (L₁ L₂ : List CharacterEntry) (h₁ : L₁.length = n₁) (h₂ : L₂.length = n₂)
    {G : GL (Fin (n₁ + n₂)) ℝ → ℂ} (hG : G ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n₁ + n₂) (L₁ ++ L₂)) (b : GL (Fin n₂) ℝ) (p : Fin n₁ × Fin n₁ × Bool) :
    fld p (ph μ L₂ G b) = ph μ L₂ (cp n₂ p • G + fld (pt p) G) b := by
  obtain ⟨a1, a2, -⟩ := hp μ hμ n₁ n₂ L₁ L₂ h₁ h₂ G hG
  funext m
  have := liD a1 b (-(n₂ : ℂ) / 2) (single p.1 p.2.1 (if p.2.2 then RCLike.I else 1)) m
  rw [a2, Xt_single_eq_single_castAdd] at this
  show li (single p.1 p.2.1 (if p.2.2 then RCLike.I else 1)) (fun m : GL (Fin n₁) ℝ => P2 μ L₂ G (bl m 1 * bl 1 b) * mp m.val.det (-(n₂ : ℂ) / 2)) m = _
  rw [this]
  unfold ph
  rw [P2_lin]
  show _ = (cp n₂ p * _ + P2 μ L₂ (li (single (Fin.castAdd n₂ p.1) (Fin.castAdd n₂ p.2.1) (if p.2.2 then RCLike.I else 1)) G) _) * _
  unfold cp
  ring

theorem word (k1b : LieDerivativeRules) (k1d : InducedSpaceStability) (hp : ConcatenatedPartialIntegralSmooth) (μ : Measure ℝ) (hμ : IsSelfDualMeasure μ) (L₁ L₂ : List CharacterEntry) (h₁ : L₁.length = n₁) (h₂ : L₂.length = n₂)
    (b : GL (Fin n₂) ℝ) (w : List (Fin n₁ × Fin n₁ × Bool)) : ∀ G ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n₁ + n₂) (L₁ ++ L₂), ∃ G' ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n₁ + n₂) (L₁ ++ L₂),
      wordDerivative w (ph μ L₂ G b) = ph μ L₂ G' b ∧ ∀ N B, PBk (N + w.length) G B → PBk N G' ((1 + FirstBlockCoefficientSum n₁ n₂) ^ w.length * B) := by
  induction w with
  | nil => exact fun G hG => ⟨G, hG, rfl, fun N B h => by simpa using h⟩
  | cons p w ih =>
    intro G hG
    obtain ⟨G', hG', e, hb⟩ := ih G hG
    have hf : fld (pt p) G' ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n₁ + n₂) (L₁ ++ L₂) := (k1d ℝ _ _ G' G' hG' hG').2.1 _
    refine ⟨cp n₂ p • G' + fld (pt p) G', (k1d ℝ _ _ G' _ hG' hf).1 _, ?_, fun N B h v hv x hx => ?_⟩
    · show fld p (wordDerivative w (ph μ L₂ G b)) = _
      rw [e, blockDerivativeWord_aux hp μ hμ L₁ L₂ h₁ h₂ hG' b p]
    · have hM := hb (N + 1) B (by rw [List.length_cons] at h; rwa [show N + 1 + w.length = N + (w.length + 1) by ring])
      rw [GeneralLinearForms.Proofs₂.CellWordDerivatives.wordDeriv_smul_add k1b k1d hG' hf, ← GeneralLinearForms.Proofs₂.CellWordDerivatives.wordDeriv_concat]
      have b1 := hM v (by omega) x hx
      have b2 := hM (v ++ [pt p]) (by simp; omega) x hx
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, List.length_cons]
      calc _ ≤ ‖cp n₂ p‖ * ‖wordDerivative v G' x‖ + ‖wordDerivative (v ++ [pt p]) G' x‖ := by rw [← norm_mul]; exact norm_add_le _ _
        _ ≤ FirstBlockCoefficientSum n₁ n₂ * ((1 + FirstBlockCoefficientSum n₁ n₂) ^ w.length * B) + (1 + FirstBlockCoefficientSum n₁ n₂) ^ w.length * B :=
          add_le_add (mul_le_mul (norm_cp_le_firstBlockCoefficientSum p) b1 (norm_nonneg _) cc_nn) b2
        _ = _ := by ring

end GeneralLinearForms.Proofs₂.LeviFunctionalBound
