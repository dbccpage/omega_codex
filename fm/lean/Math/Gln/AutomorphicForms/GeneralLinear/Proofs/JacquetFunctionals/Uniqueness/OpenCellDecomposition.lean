import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.BigCell.Coordinates
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.BigCell.CoordinateEquivariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.BigCell.OppositeCell
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.BigCell.InducedSection
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.CellBounds.BaseCase
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Preliminaries.CharacterSmoothness
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.JacquetIntegral.WeightedDerivativeBound

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UniquenessOpenCellFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem par_int {P G : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsAddHaarMeasure] [SFinite μ] {s : Set P} {k : Set G} (hs : IsOpen s) (hk : IsCompact k) (f : P → G → ℂ)
    (h0 : ∀ p x, p ∈ s → x ∉ k → f p x = 0) (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry f) (s ×ˢ Set.univ)) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p => ∫ x, f p x ∂μ) s := by
  have h := contDiffOn_convolution_right_with_param (𝕜 := ℝ) (μ := μ) (f := fun _ : G => (1 : ℝ)) (n := ⊤) (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)
    (g := f) hs hk h0 (locallyIntegrable_const _) hf
  have h2 : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : P => (p, (0 : G))) s := (contDiff_id.prodMk contDiff_const).contDiffOn
  have h3 := h.comp h2 (fun p hp => ⟨hp, Set.mem_univ _⟩)
  refine h3.congr fun p _ => ?_
  simp only [Function.comp, convolution, ContinuousLinearMap.lsmul_apply, one_smul, zero_sub]
  exact (integral_neg_eq_self (fun x => f p x) μ).symm

theorem dec (g : GL (Fin (n + 1)) 𝕜) (h0 : g.val (Fin.last n) 0 ≠ 0) : ∃ (y : GL (Fin (n + 1)) 𝕜) (t : Fin (n + 1) → 𝕜ˣ), Uni y ∧ t (Fin.last n) = Units.mk0 _ h0 ∧
    (∀ i : Fin n, t i.castSucc = 1) ∧ g = y * dg t * (up (Nat.le_succ n) (chh g) * sg (n + 1) * ur (cx g)) := by
  obtain ⟨-, u2, u3, u4, u5, -, -⟩ := JacquetUnipotentRow.main 𝕜 n
  obtain ⟨c1, -, -, -⟩ := CellCoordinates.main JacquetUnipotentRow.main 𝕜 n g h0
  let w : Fin n → 𝕜 := fun a => g.val a.castSucc 0 / g.val (Fin.last n) 0
  let t : Fin (n + 1) → 𝕜ˣ := Fin.lastCases (Units.mk0 _ h0) fun _ => 1
  have tl : t (Fin.last n) = Units.mk0 _ h0 := by simp [t]
  have tc : ∀ i : Fin n, t i.castSucc = 1 := fun i => by simp [t]
  have ucv : ∀ a b, (uc w).val a b = (if a = b then 1 else 0) + if b = Fin.last n then Fin.lastCases (motive := fun _ => 𝕜) 0 w a else 0 := by
    intro a b
    rw [CellParametrisation.columnUnipotent_val_eq_one_add_lastColumnMatrix]
    simp [CellParametrisation.LastColumnMatrix₂, Matrix.one_apply]
  refine ⟨uc w, t, ?_, tl, tc, ?_⟩
  · intro a b hab
    rw [ucv]
    by_cases hb : b = Fin.last n
    · have : a = Fin.last n := le_antisymm (Fin.le_last _) (hb ▸ hab)
      subst hb; subst this; simp
    · simp [hb]
  · have key : g * ur (-(cx g)) * (sg (n + 1))⁻¹ = uc w * dg t * up (Nat.le_succ n) (chh g) := by
      have M1 : ∀ a c, (uc w * dg t).val a c = (uc w).val a c * (t c).val := CellBlockCoordinates.val_mul_diagonal_entry _ _
      ext a b
      induction b using Fin.lastCases with
      | last =>
        rw [u5, BigCellInducedSection.mul_rowUnipotent_apply_zero, Units.val_mul, BigCellCoordinateEquivariance.up_val, mul_add, mul_one, Matrix.add_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc, BigCellCoordinateEquivariance.inc_r0, add_zero, M1, ucv, tl]
        induction a using Fin.lastCases with
        | last => simp
        | cast a => 
          have : a.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last a).ne
          simp [this, w, div_mul_cancel₀ _ h0]
      | cast b =>
        rw [u4, CellWordDerivatives.mul_ur_val_apply_succ, Units.val_mul, BigCellCoordinateEquivariance.up_val, mul_add, mul_one, Matrix.add_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc, BigCellCoordinateEquivariance.inc_r, Matrix.mul_apply]
        have M2 : ∀ c : Fin n, ((uc w * dg t).val * inc 𝕜 (n + 1) n) a c = if a = c.castSucc then 1 else 0 := by
          intro c
          rw [Matrix.mul_apply, Finset.sum_eq_single c.castSucc]
          · have : c.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last c).ne
            simp [inc, M1, ucv, tc, this]
          · intro d _ hd
            have : ¬ d.val = c.val := fun e => hd (Fin.ext e)
            simp [inc, this]
          · simp
        simp only [M2]
        have hbl : b.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last b).ne
        rw [M1, ucv, tc]
        induction a using Fin.lastCases with
        | last =>
          have : ∀ c : Fin n, Fin.last n ≠ c.castSucc := fun c => (Fin.castSucc_lt_last c).ne'
          simp only [this, if_false, zero_mul, Finset.sum_const_zero, hbl, add_zero, Units.val_one, mul_one]
          simp only [cx, Pi.neg_apply]
          field_simp
          ring
        | cast a =>
          simp only [Fin.castSucc_inj, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, hbl, if_false, add_zero, Units.val_one, mul_one, Matrix.sub_apply, c1, Matrix.one_apply, Pi.neg_apply]
          ring
    rw [← u3] at key
    calc g = g * (ur (cx g))⁻¹ * (sg (n + 1))⁻¹ * (sg (n + 1) * ur (cx g)) := by group
      _ = _ := by rw [key]; group

end GeneralLinearForms.Proofs₂.UniquenessOpenCellFormula
