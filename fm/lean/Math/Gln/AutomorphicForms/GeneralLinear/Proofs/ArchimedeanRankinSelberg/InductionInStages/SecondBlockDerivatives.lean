import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.InductionInStages.PartialSeminormBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Uniqueness.TranslatedFamilyContinuity
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.InducedSpaceStability

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SecondBlockRestriction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.Proofs₂.LeviFunctionalBound GeneralLinearForms.Proofs₂.JacquetIntegralConvergence GeneralLinearForms.Proofs₂.SmoothFunctionsOfMatrixEntries

variable {n₁ n₂ : ℕ}

def BottomRightBlockEmbedding (X : Matrix (Fin n₂) (Fin n₂) ℝ) : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℝ := reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 0 0 X)

theorem bottomRightBlockEmbedding_single (a b : Fin n₂) (c : ℝ) : (BottomRightBlockEmbedding (single a b c) : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℝ) = single (Fin.natAdd n₁ a) (Fin.natAdd n₁ b) c := by
  ext x y
  induction x using Fin.addCases with
  | right x => induction y using Fin.addCases with
    | right y => simp [BottomRightBlockEmbedding, Matrix.single_apply, Fin.ext_iff]
    | left y =>
      simp only [BottomRightBlockEmbedding, Matrix.single_apply]; rw [if_neg]; · simp
      rintro ⟨-, h⟩; have := congrArg Fin.val h; simp at this; omega
  | left x =>
    simp only [BottomRightBlockEmbedding, Matrix.single_apply]; rw [if_neg]
    · induction y using Fin.addCases with
      | left y => simp
      | right y => simp
    rintro ⟨h, -⟩; have := congrArg Fin.val h; simp at this; omega

theorem hasDerivAt_bl_ex_right (X : Matrix (Fin n₂) (Fin n₂) ℝ) : HasDerivAt (fun t : ℝ => vl (bl (1 : GL (Fin n₁) ℝ) (SmoothFunctionsOfMatrixEntries.ex X t))) (uv (BottomRightBlockEmbedding X)) 0 := by
  refine hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun b => ?_
  induction a using Fin.addCases with
  | right x => induction b using Fin.addCases with
    | right y =>
      have hx : (BottomRightBlockEmbedding X : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℝ) (Fin.natAdd n₁ x) (Fin.natAdd n₁ y) = X x y := by simp [BottomRightBlockEmbedding]
      show HasDerivAt (fun t : ℝ => (bl (1 : GL (Fin n₁) ℝ) (SmoothFunctionsOfMatrixEntries.ex X t)).val (Fin.natAdd n₁ x) (Fin.natAdd n₁ y)) (BottomRightBlockEmbedding X (Fin.natAdd n₁ x) (Fin.natAdd n₁ y)) 0
      simp only [blockDiag_natAdd_natAdd₃, hx]
      exact exp_entry X x y
    | left y => simpa [vl, uv, blockDiag_natAdd_castAdd₃, BottomRightBlockEmbedding] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  | left x => induction b using Fin.addCases with
    | right y => simpa [vl, uv, blockDiag_castAdd_natAdd, BottomRightBlockEmbedding] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    | left y => simpa [vl, uv, blockDiag_castAdd_castAdd₃, BottomRightBlockEmbedding] using hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin n₁) (Fin n₁) ℝ) x y)

theorem qD' {Q : GL (Fin (n₁ + n₂)) ℝ → ℂ} (hQ : Sm Q) (X : Matrix (Fin n₂) (Fin n₂) ℝ) (m : GL (Fin n₂) ℝ) :
    HasDerivAt (fun t : ℝ => Q (bl (1 : GL (Fin n₁) ℝ) (m * SmoothFunctionsOfMatrixEntries.ex X t))) (li (BottomRightBlockEmbedding X) Q (bl 1 m)) 0 := by
  obtain ⟨Φ, H⟩ := rep_one hQ
  have e : ∀ t : ℝ, bl (1 : GL (Fin n₁) ℝ) (m * SmoothFunctionsOfMatrixEntries.ex X t) = bl 1 m * bl 1 (SmoothFunctionsOfMatrixEntries.ex X t) := fun t => by simp [blockDiag_mul₃]
  have hz : HasDerivAt (fun t : ℝ => vl (bl (1 : GL (Fin n₁) ℝ) m * bl (1 : GL (Fin n₁) ℝ) (SmoothFunctionsOfMatrixEntries.ex X t))) (uv ((bl (1 : GL (Fin n₁) ℝ) m).val * BottomRightBlockEmbedding X)) 0 := by
    have h := (mulL (bl (1 : GL (Fin n₁) ℝ) m).val 1).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_bl_ex_right (n₁ := n₁) X)
    have e1 : (fun t : ℝ => vl (bl (1 : GL (Fin n₁) ℝ) m * bl (1 : GL (Fin n₁) ℝ) (SmoothFunctionsOfMatrixEntries.ex X t))) = (mulL (bl (1 : GL (Fin n₁) ℝ) m).val 1) ∘ fun t : ℝ => vl (bl (1 : GL (Fin n₁) ℝ) (SmoothFunctionsOfMatrixEntries.ex X t)) := by
      funext t
      show uv ((bl (1 : GL (Fin n₁) ℝ) m).val * (bl (1 : GL (Fin n₁) ℝ) (SmoothFunctionsOfMatrixEntries.ex X t)).val) = uv ((bl (1 : GL (Fin n₁) ℝ) m).val * (bl (1 : GL (Fin n₁) ℝ) (SmoothFunctionsOfMatrixEntries.ex X t)).val * 1)
      rw [Matrix.mul_one]
    have e2 : uv ((bl (1 : GL (Fin n₁) ℝ) m).val * BottomRightBlockEmbedding X) = mulL (bl (1 : GL (Fin n₁) ℝ) m).val 1 (uv (BottomRightBlockEmbedding X)) := by
      show uv ((bl (1 : GL (Fin n₁) ℝ) m).val * BottomRightBlockEmbedding X) = uv ((bl (1 : GL (Fin n₁) ℝ) m).val * BottomRightBlockEmbedding X * 1)
      rw [Matrix.mul_one]
    rw [e1, e2]; exact h
  have := H.chain hz
  simp only [e, H.lieDerivative_eq_fderiv_of_rep]
  rw [ex_zero, show bl (1 : GL (Fin n₁) ℝ) (1 : GL (Fin n₂) ℝ) = 1 by apply Units.ext; simp [bl], mul_one] at this
  exact this

def r0 (n₁ : ℕ) (G : GL (Fin (n₁ + n₂)) ℝ → ℂ) (m : GL (Fin n₂) ℝ) : ℂ := G (bl (1 : GL (Fin n₁) ℝ) m) * mp m.val.det ((n₁ : ℂ) / 2)

theorem lieDeriv_secondBlock_eq {Q : GL (Fin (n₁ + n₂)) ℝ → ℂ} (hQ : Sm Q) (X : Matrix (Fin n₂) (Fin n₂) ℝ) (m : GL (Fin n₂) ℝ) :
    li X (r0 n₁ Q) m = li (BottomRightBlockEmbedding X) Q (bl 1 m) * mp m.val.det ((n₁ : ℂ) / 2) + cX ((n₁ : ℂ) / 2) X * (Q (bl 1 m) * mp m.val.det ((n₁ : ℂ) / 2)) := by
  have h := ((qD' hQ X m).mul (cD ((n₁ : ℂ) / 2) X m)).deriv
  simp only [ex_zero, mul_one] at h
  show deriv (fun t : ℝ => Q (bl 1 (m * SmoothFunctionsOfMatrixEntries.ex X t)) * mp (m * SmoothFunctionsOfMatrixEntries.ex X t).val.det ((n₁ : ℂ) / 2)) 0 = _
  rw [show (fun t : ℝ => Q (bl (1 : GL (Fin n₁) ℝ) (m * SmoothFunctionsOfMatrixEntries.ex X t)) * mp (m * SmoothFunctionsOfMatrixEntries.ex X t).val.det ((n₁ : ℂ) / 2)) =
    (fun t : ℝ => Q (bl (1 : GL (Fin n₁) ℝ) (m * SmoothFunctionsOfMatrixEntries.ex X t))) * fun t : ℝ => mp (m * SmoothFunctionsOfMatrixEntries.ex X t).val.det ((n₁ : ℂ) / 2) from rfl, h]
  ring

def pb (n₁ : ℕ) (p : Fin n₂ × Fin n₂ × Bool) : Fin (n₁ + n₂) × Fin (n₁ + n₂) × Bool := (Fin.natAdd n₁ p.1, Fin.natAdd n₁ p.2.1, p.2.2)
def cq (n₁ : ℕ) (p : Fin n₂ × Fin n₂ × Bool) : ℂ := cX ((n₁ : ℂ) / 2) (single p.1 p.2.1 (if p.2.2 then RCLike.I else 1))
def SecondBlockCoefficientSum (n₁ n₂ : ℕ) : ℝ := ∑ p : Fin n₂ × Fin n₂ × Bool, ‖cq n₁ p‖

theorem norm_cq_le_secondBlockCoefficientSum (p : Fin n₂ × Fin n₂ × Bool) : ‖cq n₁ p‖ ≤ SecondBlockCoefficientSum n₁ n₂ :=
  Finset.single_le_sum (f := fun p : Fin n₂ × Fin n₂ × Bool => ‖cq n₁ p‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ p)

theorem Cq_nonneg : 0 ≤ SecondBlockCoefficientSum n₁ n₂ := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem fld_r0 {G : GL (Fin (n₁ + n₂)) ℝ → ℂ} (hG : Sm G) (p : Fin n₂ × Fin n₂ × Bool) :
    fld p (r0 n₁ G) = r0 n₁ (cq n₁ p • G + fld (pb n₁ p) G) := by
  funext m
  have := lieDeriv_secondBlock_eq hG (single p.1 p.2.1 (if p.2.2 then RCLike.I else 1)) m
  rw [bottomRightBlockEmbedding_single] at this
  show li (single p.1 p.2.1 (if p.2.2 then RCLike.I else 1)) (r0 n₁ G) m = _
  rw [this]
  show _ = (cq n₁ p * G _ + li (single (Fin.natAdd n₁ p.1) (Fin.natAdd n₁ p.2.1) (if p.2.2 then RCLike.I else 1)) G _) * _
  unfold cq
  ring

theorem word (k1b : LieDerivativeRules) (k1d : InducedSpaceStability) (L : List CharacterEntry) (w : List (Fin n₂ × Fin n₂ × Bool)) :
    ∀ G ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n₁ + n₂) L, ∃ G' ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n₁ + n₂) L,
      wordDerivative w (r0 n₁ G) = r0 n₁ G' ∧ ∀ N B, PBk (N + w.length) G B → PBk N G' ((1 + SecondBlockCoefficientSum n₁ n₂) ^ w.length * B) := by
  induction w with
  | nil => exact fun G hG => ⟨G, hG, rfl, fun N B h => by simpa using h⟩
  | cons p w ih =>
    intro G hG
    obtain ⟨G', hG', e, hb⟩ := ih G hG
    have hf : fld (pb n₁ p) G' ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n₁ + n₂) L := (k1d ℝ _ _ G' G' hG' hG').2.1 _
    refine ⟨cq n₁ p • G' + fld (pb n₁ p) G', (k1d ℝ _ _ G' _ hG' hf).1 _, ?_, fun N B h v hv x hx => ?_⟩
    · show fld p (wordDerivative w (r0 n₁ G)) = _
      rw [e, fld_r0 hG'.1 p]
    · have hM := hb (N + 1) B (by rw [List.length_cons] at h; rwa [show N + 1 + w.length = N + (w.length + 1) by ring])
      rw [GeneralLinearForms.Proofs₂.CellWordDerivatives.wordDeriv_smul_add k1b k1d hG' hf, ← GeneralLinearForms.Proofs₂.CellWordDerivatives.wordDeriv_concat]
      have b1 := hM v (by omega) x hx
      have b2 := hM (v ++ [pb n₁ p]) (by simp; omega) x hx
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, List.length_cons]
      calc _ ≤ ‖cq n₁ p‖ * ‖wordDerivative v G' x‖ + ‖wordDerivative (v ++ [pb n₁ p]) G' x‖ := by rw [← norm_mul]; exact norm_add_le _ _
        _ ≤ SecondBlockCoefficientSum n₁ n₂ * ((1 + SecondBlockCoefficientSum n₁ n₂) ^ w.length * B) + (1 + SecondBlockCoefficientSum n₁ n₂) ^ w.length * B :=
          add_le_add (mul_le_mul (norm_cq_le_secondBlockCoefficientSum p) b1 (norm_nonneg _) Cq_nonneg) b2
        _ = _ := by ring

end GeneralLinearForms.Proofs₂.SecondBlockRestriction
