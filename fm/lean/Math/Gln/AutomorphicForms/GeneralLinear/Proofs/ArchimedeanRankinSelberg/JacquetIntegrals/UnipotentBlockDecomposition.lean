import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.TorusBounds
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.UnipotentIntegralBound.CharacterNorm
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.UnipotentIntegrals.MatrixEntries
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.UnipotentCoordinates

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetIntegralConvergence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.JacquetFunctionals

variable {i l : ℕ}

theorem blockDiag_mul₃ (a c : GL (Fin i) ℝ) (b d : GL (Fin l) ℝ) : bl a b * bl c d = bl (a * c) (b * d) := by
  apply Units.ext
  simp [bl, Matrix.fromBlocks_multiply]

theorem blockDiag_castAdd_castAdd₃ (a : GL (Fin i) ℝ) (d : GL (Fin l) ℝ) (x y : Fin i) : (bl a d).val (Fin.castAdd l x) (Fin.castAdd l y) = a.val x y := by simp [bl]
theorem blockDiag_castAdd_natAdd (a : GL (Fin i) ℝ) (d : GL (Fin l) ℝ) (x : Fin i) (y : Fin l) : (bl a d).val (Fin.castAdd l x) (Fin.natAdd i y) = 0 := by simp [bl]
theorem blockDiag_natAdd_castAdd₃ (a : GL (Fin i) ℝ) (d : GL (Fin l) ℝ) (x : Fin l) (y : Fin i) : (bl a d).val (Fin.natAdd i x) (Fin.castAdd l y) = 0 := by simp [bl]
theorem blockDiag_natAdd_natAdd₃ (a : GL (Fin i) ℝ) (d : GL (Fin l) ℝ) (x y : Fin l) : (bl a d).val (Fin.natAdd i x) (Fin.natAdd i y) = d.val x y := by simp [bl]

theorem uni_blk (g : GL (Fin (i + l)) ℝ) (h1 : ∀ x y : Fin i, y ≤ x → g.val (Fin.castAdd l x) (Fin.castAdd l y) = if x = y then 1 else 0)
    (h2 : ∀ (x : Fin l) (y : Fin i), g.val (Fin.natAdd i x) (Fin.castAdd l y) = 0)
    (h3 : ∀ x y : Fin l, y ≤ x → g.val (Fin.natAdd i x) (Fin.natAdd i y) = if x = y then 1 else 0) : Uni g := by
  intro a b hab
  induction a using Fin.addCases with
  | left x =>
    induction b using Fin.addCases with
    | left y =>
      have h : y ≤ x := by simp only [Fin.le_def, Fin.val_castAdd] at hab ⊢; exact hab
      rw [h1 x y h]; simp [Fin.ext_iff]
    | right y => exfalso; simp [Fin.le_def] at hab; omega
  | right x =>
    induction b using Fin.addCases with
    | left y => rw [h2, if_neg]; intro h; have := congrArg Fin.val h; simp at this; omega
    | right y =>
      have h : y ≤ x := by simp only [Fin.le_def, Fin.val_natAdd] at hab ⊢; omega
      rw [h3 x y h]; simp [Fin.ext_iff]

theorem unipotent_blockDiag₂ {y₁ : GL (Fin i) ℝ} {y₂ : GL (Fin l) ℝ} (h1 : Uni y₁) (h2 : Uni y₂) : Uni (bl y₁ y₂) :=
  uni_blk _ (fun x y h => by rw [blockDiag_castAdd_castAdd₃]; exact h1 x y h) (fun x y => blockDiag_natAdd_castAdd₃ _ _ _ _) (fun x y h => by rw [blockDiag_natAdd_natAdd₃]; exact h2 x y h)

theorem uni_hi (u : Fin i → Fin l → ℝ) : Uni (hi u) :=
  uni_blk _ (fun x y _ => by simp [hi, Matrix.one_apply]) (fun x y => by simp [hi]) (fun x y _ => by simp [hi, Matrix.one_apply])

theorem uk_bl_of_uk {o₁ : GL (Fin i) ℝ} {o₂ : GL (Fin l) ℝ} (h1 : IsUnitaryGL o₁) (h2 : IsUnitaryGL o₂) : IsUnitaryGL (bl o₁ o₂) := by
  unfold IsUnitaryGL at *
  simp only [bl, reindex_apply, conjTranspose_submatrix, submatrix_mul_equiv, fromBlocks_conjTranspose, fromBlocks_multiply]
  have h1' : o₁.val * o₁.valᵀ = 1 := by simpa using h1
  have h2' : o₂.val * o₂.valᵀ = 1 := by simpa using h2
  simp [h1', h2']

theorem blockDiag_torusDiag_addCases (t₁ : Fin i → ℝˣ) (t₂ : Fin l → ℝˣ) : bl (dg t₁) (dg t₂) = dg (Fin.addCases t₁ t₂ : Fin (i + l) → ℝˣ) := by
  apply Units.ext
  ext a b
  induction a using Fin.addCases with
  | left x =>
    induction b using Fin.addCases with
    | left y => rw [blockDiag_castAdd_castAdd₃]; simp [dg, Matrix.diagonal_apply, Fin.ext_iff]
    | right y =>
      rw [blockDiag_castAdd_natAdd]; simp only [dg, Matrix.diagonal_apply]; rw [if_neg]
      intro h; have := congrArg Fin.val h; simp at this; omega
  | right x =>
    induction b using Fin.addCases with
    | left y =>
      rw [blockDiag_natAdd_castAdd₃]; simp only [dg, Matrix.diagonal_apply]; rw [if_neg]
      intro h; have := congrArg Fin.val h; simp at this; omega
    | right y => rw [blockDiag_natAdd_natAdd₃]; simp [dg, Matrix.diagonal_apply, Fin.ext_iff]

theorem upperBlock_mul_blockDiag_val (u : Fin i → Fin l → ℝ) (a : GL (Fin i) ℝ) (d : GL (Fin l) ℝ) :
    (hi u * bl a d).val = reindex finSumFinEquiv finSumFinEquiv (fromBlocks a.val (of u * d.val) 0 d.val) := by
  simp [hi, bl, Matrix.fromBlocks_multiply]

theorem exists_blockDiag_mul_upperBlock (a : GL (Fin i) ℝ) (d : GL (Fin l) ℝ) (u : Fin i → Fin l → ℝ) : ∃ u', bl a d * hi u = hi u' * bl a d := by
  refine ⟨fun x z => (a.val * of u * d⁻¹.val) x z, Units.ext ?_⟩
  rw [upperBlock_mul_blockDiag_val]
  have : (of fun x z => (a.val * of u * d⁻¹.val) x z) * d.val = a.val * of u := by
    show a.val * of u * d⁻¹.val * d.val = _
    rw [Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
  rw [this]
  simp [hi, bl, Matrix.fromBlocks_multiply]

theorem uni_dec (y : GL (Fin (i + l)) ℝ) (hy : Uni y) : ∃ (u : Fin i → Fin l → ℝ) (y₁ : GL (Fin i) ℝ) (y₂ : GL (Fin l) ℝ),
    Uni y₁ ∧ Uni y₂ ∧ y = hi u * bl y₁ y₂ := by
  have hA : ∀ x x' : Fin i, x' ≤ x → y.val (Fin.castAdd l x) (Fin.castAdd l x') = if x = x' then 1 else 0 := fun x x' h => by
    rw [hy _ _ (by simp only [Fin.le_def, Fin.val_castAdd] at h ⊢; exact h)]; simp [Fin.ext_iff]
  have hD : ∀ x x' : Fin l, x' ≤ x → y.val (Fin.natAdd i x) (Fin.natAdd i x') = if x = x' then 1 else 0 := fun x x' h => by
    rw [hy _ _ (by simp only [Fin.le_def, Fin.val_natAdd] at h ⊢; omega)]; simp [Fin.ext_iff]
  have hC : ∀ (x : Fin l) (x' : Fin i), y.val (Fin.natAdd i x) (Fin.castAdd l x') = 0 := fun x x' => by
    rw [hy _ _ (by simp [Fin.le_def]; omega), if_neg]
    intro h; have := congrArg Fin.val h; simp at this; omega
  have uA := GeneralLinearForms.Proofs₂.UnipotentMatrixIdentities.unit_up (𝕜 := ℝ) (fun x x' : Fin i => y.val (Fin.castAdd l x) (Fin.castAdd l x'))
    (fun a b h => by rw [hA a b h.le, if_neg h.ne']) (fun a => by rw [hA a a le_rfl]; simp)
  have uD := GeneralLinearForms.Proofs₂.UnipotentMatrixIdentities.unit_up (𝕜 := ℝ) (fun x x' : Fin l => y.val (Fin.natAdd i x) (Fin.natAdd i x'))
    (fun a b h => by rw [hD a b h.le, if_neg h.ne']) (fun a => by rw [hD a a le_rfl]; simp)
  refine ⟨fun x z => ((of fun x z => y.val (Fin.castAdd l x) (Fin.natAdd i z)) * uD.unit⁻¹.val) x z, uA.unit, uD.unit,
    fun a b h => hA a b h, fun a b h => hD a b h, Units.ext ?_⟩
  rw [upperBlock_mul_blockDiag_val]
  have : (of fun x z => ((of fun x z => y.val (Fin.castAdd l x) (Fin.natAdd i z)) * uD.unit⁻¹.val) x z) * uD.unit.val =
      of fun x z => y.val (Fin.castAdd l x) (Fin.natAdd i z) := by
    show (of fun x z => y.val (Fin.castAdd l x) (Fin.natAdd i z)) * uD.unit⁻¹.val * uD.unit.val = _
    rw [Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
  rw [this]
  ext a b
  induction a using Fin.addCases with
  | left x => induction b using Fin.addCases with
    | left z => simp
    | right z => simp
  | right x => induction b using Fin.addCases with
    | left z => simp [hC]
    | right z => simp

end GeneralLinearForms.Proofs₂.JacquetIntegralConvergence
