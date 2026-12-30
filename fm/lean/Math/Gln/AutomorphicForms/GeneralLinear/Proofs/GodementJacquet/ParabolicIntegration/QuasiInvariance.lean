import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ParabolicIntegration.WeightedBlockMeasure

open Matrix MeasureTheory Topology
open scoped ENNReal
noncomputable section
namespace GeneralLinearForms.GodementJacquet.ParabolicIntegrationFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K}
  [μ.IsAddHaarMeasure] {i l : ℕ}

instance matrixMeasure_sigmaFinite (n l : ℕ) : SigmaFinite (muM μ n l) := by
  unfold muM
  have : SigmaFinite (Measure.pi fun _ : Fin l => μ) := inferInstance
  infer_instance

abbrev Tr (K : Type) (i l : ℕ) : Type := (Fin i → Fin i → K) × ((Fin i → Fin l → K) × (Fin l → Fin l → K))

def LeftLeviAction (ga : GL (Fin i) K) (gd : GL (Fin l) K) (t : Tr K i l) : Tr K i l :=
  (of.symm (ga.val * of t.1), (of.symm (ga.val * of t.2.1), of.symm (gd.val * of t.2.2)))
def UnipotentShear (y' : Fin i → Fin l → K) (gd : GL (Fin l) K) (t : Tr K i l) : Tr K i l :=
  (t.1, (of.symm ((of y' * (gd⁻¹ : GL (Fin l) K).val) * of t.2.2) + t.2.1, t.2.2))
def RightLeviAction (ga : GL (Fin i) K) (gd : GL (Fin l) K) (t : Tr K i l) : Tr K i l :=
  (of.symm (of t.1 * ga.val), (of.symm (of t.2.1 * gd.val), of.symm (of t.2.2 * gd.val)))
def RightUnipotentShear (y' : Fin i → Fin l → K) (ga : GL (Fin i) K) (t : Tr K i l) : Tr K i l :=
  (t.1, (of.symm (of t.1 * ((ga⁻¹ : GL (Fin i) K).val * of y')) + t.2.1, t.2.2))

theorem det_ne {n : ℕ} (g : GL (Fin n) K) : g.val.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero

theorem of4 (a d : ℝ) (ha : 0 ≤ a) (hd : 0 ≤ d) (i l : ℕ) :
    ENNReal.ofReal (a ^ i) * ENNReal.ofReal (a ^ l) * (ENNReal.ofReal (d ^ l) * ENNReal.ofReal (d ^ i)) =
      ENNReal.ofReal ((a * d) ^ (i + l)) := by
  rw [← ENNReal.ofReal_mul (pow_nonneg ha i), ← ENNReal.ofReal_mul (pow_nonneg hd l),
    ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg ha i) (pow_nonneg ha l))]
  congr 1; ring

theorem lam_left
    (hdet : ∀ (a : Fin i → Fin i → K) y (d : Fin l → Fin l → K), (bm a y d).det = (of a).det * (of d).det)
    (hl : ∀ (n l : ℕ) (g : GL (Fin n) K), (muM μ n l).map (fun x => of.symm (g.val * of x)) =
      ENNReal.ofReal (‖g.val.det‖⁻¹ ^ l) • muM μ n l)
    (p : GL (Fin (i + l)) K) (hp : p ∈ BlockParabolicSubgroup₂ K i (i + l)) :
    (lam μ i l).map (fun x => of.symm (p.val * of x)) = ENNReal.ofReal (‖p.val.det‖⁻¹ ^ (i + l)) • lam μ i l := by
  obtain ⟨ga, gd, y', hpv⟩ := blocks_of_mem hdet p hp
  have hdp : p.val.det = ga.val.det * gd.val.det := by rw [hpv, hdet]; simp
  have hRm : Measurable (LeftLeviAction ga gd) :=
    ((cont_lmul _).measurable.comp measurable_fst).prodMk
      (((cont_lmul _).measurable.comp (measurable_fst.comp measurable_snd)).prodMk
        ((cont_lmul _).measurable.comp (measurable_snd.comp measurable_snd)))
  have hS : MeasurePreserving (UnipotentShear y' gd) (A' μ i l) (A' μ i l) :=
    shear_inner (muM μ i i) (muM μ i l) (WeightedMatrixMeasure μ i l) _ (cont_lmul _).measurable
  have hR : (A' μ i l).map (LeftLeviAction ga gd) = (ENNReal.ofReal (‖ga.val.det‖⁻¹ ^ i) * ENNReal.ofReal (‖ga.val.det‖⁻¹ ^ l) *
      (ENNReal.ofReal (‖gd.val.det‖⁻¹ ^ l) * ENNReal.ofReal (‖gd.val.det‖⁻¹ ^ i))) • A' μ i l :=
    map_prod_prod_eq_smul_of_map_eq_smul _ _ _ (cont_lmul _).measurable (cont_lmul _).measurable (cont_lmul _).measurable
      (hl i i ga) (hl i l ga) (map_Dw_mul_left hl gd)
  have key : (fun x => of.symm (p.val * of x)) ∘ Φ = Φ ∘ (UnipotentShear y' gd ∘ LeftLeviAction ga gd) := by
    funext t
    show of.symm (p.val * of (of.symm (bm t.1 t.2.1 t.2.2))) = of.symm (bm (of.symm (ga.val * of t.1))
      (of.symm ((of y' * (gd⁻¹ : GL (Fin l) K).val) * of (of.symm (gd.val * of t.2.2))) +
        of.symm (ga.val * of t.2.1)) (of.symm (gd.val * of t.2.2)))
    rw [Equiv.apply_symm_apply, hpv, bm_mul_bm]
    congr 2
    change (of ga.val * of t.2.1 + of y' * of t.2.2 : Matrix (Fin i) (Fin l) K) =
      of y' * (gd⁻¹ : GL (Fin l) K).val * (gd.val * of t.2.2) + ga.val * of t.2.1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((gd⁻¹ : GL (Fin l) K).val), Units.inv_mul, Matrix.one_mul, add_comm]
    rfl
  rw [lam, Measure.map_map (cont_lmul _).measurable Φ_cont.measurable, key,
    ← Measure.map_map Φ_cont.measurable (hS.measurable.comp hRm), ← Measure.map_map hS.measurable hRm, hR,
    Measure.map_smul (hf := hS.measurable.aemeasurable), hS.map_eq, Measure.map_smul (hf := Φ_cont.measurable.aemeasurable)]
  congr 1
  rw [hdp, norm_mul, mul_inv]
  exact of4 _ _ (by positivity) (by positivity) i l

theorem lam_right
    (hdet : ∀ (a : Fin i → Fin i → K) y (d : Fin l → Fin l → K), (bm a y d).det = (of a).det * (of d).det)
    (hr : ∀ (n l : ℕ) (g : GL (Fin l) K), (muM μ n l).map (fun x => of.symm (of x * g.val)) =
      ENNReal.ofReal (‖g.val.det‖⁻¹ ^ n) • muM μ n l)
    (p : GL (Fin (i + l)) K) (hp : p ∈ BlockParabolicSubgroup₂ K i (i + l)) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ (lam μ i l).map (fun x => of.symm (of x * p.val)) = c • lam μ i l := by
  obtain ⟨ga, gd, y', hpv⟩ := blocks_of_mem hdet p hp
  have hRm : Measurable (RightLeviAction ga gd) :=
    ((cont_rmul _).measurable.comp measurable_fst).prodMk
      (((cont_rmul _).measurable.comp (measurable_fst.comp measurable_snd)).prodMk
        ((cont_rmul _).measurable.comp (measurable_snd.comp measurable_snd)))
  have hS : MeasurePreserving (RightUnipotentShear y' ga) (A' μ i l) (A' μ i l) :=
    shear_fst (muM μ i i) (muM μ i l) (WeightedMatrixMeasure μ i l) _ (cont_rmul _).measurable
  have hR : (A' μ i l).map (RightLeviAction ga gd) = (ENNReal.ofReal (‖ga.val.det‖⁻¹ ^ i) * ENNReal.ofReal (‖gd.val.det‖⁻¹ ^ i) *
      (ENNReal.ofReal (‖gd.val.det‖⁻¹ ^ l) * ENNReal.ofReal (‖gd.val.det‖⁻¹ ^ i))) • A' μ i l :=
    map_prod_prod_eq_smul_of_map_eq_smul _ _ _ (cont_rmul _).measurable (cont_rmul _).measurable (cont_rmul _).measurable
      (hr i i ga) (hr i l gd) (map_Dw_mul_right hr gd)
  have key : (fun x => of.symm (of x * p.val)) ∘ Φ = Φ ∘ (RightUnipotentShear y' ga ∘ RightLeviAction ga gd) := by
    funext t
    show of.symm (of (of.symm (bm t.1 t.2.1 t.2.2)) * p.val) = of.symm (bm (of.symm (of t.1 * ga.val))
      (of.symm (of (of.symm (of t.1 * ga.val)) * ((ga⁻¹ : GL (Fin i) K).val * of y')) +
        of.symm (of t.2.1 * gd.val)) (of.symm (of t.2.2 * gd.val)))
    rw [Equiv.apply_symm_apply, hpv, bm_mul_bm]
    congr 2
    change (of t.1 * of y' + of t.2.1 * of gd.val : Matrix (Fin i) (Fin l) K) =
      of t.1 * ga.val * ((ga⁻¹ : GL (Fin i) K).val * of y') + of t.2.1 * gd.val
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc ga.val, Units.mul_inv, Matrix.one_mul]
    rfl
  have hpos : ∀ {n : ℕ} (g : GL (Fin n) K) (k : ℕ), ENNReal.ofReal (‖g.val.det‖⁻¹ ^ k) ≠ 0 := fun g k =>
    (ENNReal.ofReal_pos.mpr (pow_pos (inv_pos.mpr (norm_pos_iff.mpr (det_ne g))) k)).ne'
  refine ⟨_, mul_ne_zero (mul_ne_zero (hpos ga i) (hpos gd i)) (mul_ne_zero (hpos gd l) (hpos gd i)),
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top), ?_⟩
  rw [lam, Measure.map_map (cont_rmul _).measurable Φ_cont.measurable, key,
    ← Measure.map_map Φ_cont.measurable (hS.measurable.comp hRm), ← Measure.map_map hS.measurable hRm, hR,
    Measure.map_smul (hf := hS.measurable.aemeasurable), hS.map_eq, Measure.map_smul (hf := Φ_cont.measurable.aemeasurable)]

end GeneralLinearForms.GodementJacquet.ParabolicIntegrationFormula
