import Gln.AutomorphicForms.GeneralLinear.ReductionTheory.HaarMeasure
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Integrability.Measurability
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.ColumnEntries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnipotentMeasureConjugation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.IntegrabilityTorusMajorant (logNorm_one₄ logNorm_prod logNormDet_diagonal_eq_sum)
open GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation (sum_castLE)

section pure
variable {R : Type} [CommRing R] {n : ℕ}

theorem conj_col_diagonal {l : ℕ} (hl : l < n) (t : Fin n → Rˣ) (x : Fin l → R) :
    (dg t)⁻¹ * RankinSelbergDefinitions.col l x * dg t =
      (RankinSelbergDefinitions.col l (x ᵥ* (dg fun a : Fin l => (t (Fin.castLE hl.le a))⁻¹ * t ⟨l, hl⟩ : GL (Fin l) R).val) : GL (Fin n) R) := by
  apply Units.ext
  ext a b
  show ((diagonal fun i => ((t i)⁻¹ : Rˣ).val) * (RankinSelbergDefinitions.col l x : GL (Fin n) R).val * (diagonal fun i => (t i).val)) a b = _
  rw [mul_diagonal, diagonal_mul, GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation.col_apply, GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation.col_apply]
  by_cases hab : a = b
  · subst hab
    have : ¬ (a.val < l ∧ a.val = l) := by omega
    simp [this]
  · by_cases h : a.val < l ∧ b.val = l
    · have hb : b = ⟨l, hl⟩ := Fin.ext h.2
      subst hb
      rw [if_neg hab, dif_pos h, dif_pos h]
      show _ = 0 + (x ᵥ* diagonal fun a : Fin l => ((t (Fin.castLE hl.le a))⁻¹ * t ⟨l, hl⟩ : Rˣ).val) ⟨a, h.1⟩
      rw [vecMul_diagonal, Units.val_mul]
      have : Fin.castLE hl.le ⟨a.val, h.1⟩ = a := Fin.ext rfl
      rw [this]; ring
    · simp [hab, h]

theorem conj_col_up (hm : MatApi R n) {l : ℕ} (h : l ≤ n) (a : GL (Fin l) R) (x : Fin l → R) :
    (up h a)⁻¹ * RankinSelbergDefinitions.col l x * up h a = (RankinSelbergDefinitions.col l (x ᵥ* (transposeInverse₃ a).val) : GL (Fin n) R) := by
  have e0 : x ᵥ* (transposeInverse₃ a).val = (a⁻¹).val *ᵥ x := vecMul_transpose _ _
  have e1 : a.val *ᵥ ((a⁻¹).val *ᵥ x) = x := by
    rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
  have e2 := (hm.cj l h a ((a⁻¹).val *ᵥ x)).1
  rw [e1] at e2
  rw [e0, mul_assoc, ← e2, inv_mul_cancel_left]

theorem det_invTranspose₂ (a : GL (Fin n) R) : GeneralLinearGroup.det (transposeInverse₃ a) = (GeneralLinearGroup.det a)⁻¹ := by
  rw [← map_inv]
  apply Units.ext
  show Matrix.det (a.invᵀ) = Matrix.det (a⁻¹).val
  rw [det_transpose]; rfl

theorem sum_split {l : ℕ} (hl : l < n) (f : Fin n → ℝ) :
    ∑ a : Fin n, ∑ b : Fin n, (if a < b ∧ l ≤ b.val then f a - f b else 0) =
      ∑ a : Fin l, (f (Fin.castLE hl.le a) - f ⟨l, hl⟩) +
        ∑ a : Fin n, ∑ b : Fin n, (if a < b ∧ l + 1 ≤ b.val then f a - f b else 0) := by
  have h1 : ∀ a b : Fin n, (if a < b ∧ l ≤ b.val then f a - f b else 0) =
      (if a < b ∧ b.val = l then f a - f b else 0) + (if a < b ∧ l + 1 ≤ b.val then f a - f b else 0) := by
    intro a b
    by_cases h : a < b
    · rcases lt_trichotomy b.val l with h2 | h2 | h2
      · have e1 : ¬ l ≤ b.val := by omega
        have e2 : ¬ b.val = l := by omega
        have e3 : ¬ l + 1 ≤ b.val := by omega
        simp [e1, e2, e3]
      · simp [h, h2]
      · have e1 : l ≤ b.val := by omega
        have e2 : ¬ b.val = l := by omega
        have e3 : l + 1 ≤ b.val := by omega
        simp [h, e1, e2, e3]
    · simp [h]
  simp_rw [h1, Finset.sum_add_distrib]
  congr 1
  rw [sum_castLE hl.le]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (⟨l, hl⟩ : Fin n)]
    · have : Fin.castLE hl.le a < (⟨l, hl⟩ : Fin n) := Fin.lt_def.2 a.2
      simp [this]
    · intro b _ hb
      have : ¬ b.val = l := fun e => hb (Fin.ext e)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro c hc
    refine Finset.sum_eq_zero fun b _ => ?_
    have : ¬ (c < b ∧ b.val = l) := fun h => by have := Fin.lt_def.1 h.1; omega
    rw [if_neg this]
end pure

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem ideleLogNorm_inv₃ (hl : IdeleLogNormProperties k) (z : (Ad k)ˣ) : ln z⁻¹ = -ln z := by
  have := hl.mul z⁻¹ z
  rw [inv_mul_cancel, logNorm_one₄ hl] at this; linarith

theorem logNormDet_invTranspose (hl : IdeleLogNormProperties k) (a : G k n) : lnd (transposeInverse₃ a) = -lnd a := by
  unfold lnd; rw [det_invTranspose₂, ideleLogNorm_inv₃ hl]

variable [AdeleTopologyProperties k]

theorem measurable_vecMul_adele {l : ℕ} (M : Matrix (Fin l) (Fin l) (Ad k)) : Measurable fun x : Fin l → Ad k => x ᵥ* M :=
  (continuous_id.matrix_vecMul continuous_const).measurable

theorem measurable_inv_mul_mul_conj (u : G k n) : Measurable fun y : G k n => u⁻¹ * y * u :=
  ((continuous_const.mul continuous_id).mul continuous_const).measurable

theorem stepMeasure_map_conj {l : ℕ} (hc : Continuous (RankinSelbergDefinitions.col l : (Fin l → Ad k) → G k n)) (ν : Measure (G k n)) [SFinite ν] [SFinite (muP k (Fin l))]
    (u : G k n) (M : Matrix (Fin l) (Fin l) (Ad k)) (hu : ∀ x, u⁻¹ * RankinSelbergDefinitions.col l x * u = RankinSelbergDefinitions.col l (x ᵥ* M)) (r s : ℝ≥0∞)
    (hμ : (muP k (Fin l)).map (· ᵥ* M) = r • muP k (Fin l)) (hν : ν.map (fun y => u⁻¹ * y * u) = s • ν) :
    (columnStepMeasure l ν).map (fun y => u⁻¹ * y * u) = (r * s) • columnStepMeasure l ν := by
  have hΦ : Measurable fun p : (Fin l → Ad k) × G k n => p.2 * RankinSelbergDefinitions.col l p.1 :=
    (continuous_snd.mul (hc.comp continuous_fst)).measurable
  unfold columnStepMeasure
  rw [Measure.map_map (measurable_inv_mul_mul_conj u) hΦ]
  have e : (fun y : G k n => u⁻¹ * y * u) ∘ (fun p : (Fin l → Ad k) × G k n => p.2 * RankinSelbergDefinitions.col l p.1) =
      (fun p : (Fin l → Ad k) × G k n => p.2 * RankinSelbergDefinitions.col l p.1) ∘ Prod.map (· ᵥ* M) (fun y => u⁻¹ * y * u) := by
    funext p
    simp only [Function.comp, Prod.map]
    rw [← hu]; group
  rw [e, ← Measure.map_map hΦ ((measurable_vecMul_adele M).prodMap (measurable_inv_mul_mul_conj u)), ← Measure.map_prod_map _ _ (measurable_vecMul_adele M) (measurable_inv_mul_mul_conj u), hμ, hν,
    Measure.prod_smul_left, Measure.prod_smul_right, Measure.map_smul _ hΦ.aemeasurable, Measure.map_smul _ hΦ.aemeasurable, smul_smul]

end GeneralLinearForms.Proofs₂.UnipotentMeasureConjugation
