import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.EulerFactorisation
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerFunctions.Dual
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.FunctionalEquation.DiagonalSigns

open Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.ConverseZetaIntegrandSign
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.Proofs₂.TransposeInverseDuality GeneralLinearForms.Proofs₂.FunctionalEquationBoundedInStrips

theorem diagonal_neg_one_pow_mul_self {n : ℕ} (j : ℕ) : (dg (fun _ => (-1) ^ j) : GL (Fin n) ℝ) * dg (fun _ => (-1) ^ j) = 1 := by
  rw [← ((GeneralLinearForms.Proofs₂.ReductionMatrixProperties.main ℝ n).dg.1)]
  apply Units.ext
  ext a b
  simp [dg, Matrix.one_apply, ← mul_pow]

theorem wt_cen {n : ℕ} (j : ℕ) {c : ℝ} {W : GL (Fin n) ℝ → ℂ} (h : IsWhittakerTypeWithGauges c W) : IsWhittakerTypeWithGauges c fun g => W (dg (fun _ => (-1) ^ j) * g) := by
  obtain ⟨h1, h2, r, B, M, h3⟩ := h
  refine ⟨h1.comp (continuous_const.mul continuous_id), fun y g hy => ?_, r, B, M, fun g C hC hg => ?_⟩
  · show W (_ * (y * g)) = _ * W (_ * g)
    rw [← mul_assoc, cen, mul_assoc, h2 _ _ hy]
  · have e : (fun x => W (dg (fun _ => (-1) ^ j) * (x * g))) = fun x => W (x * (dg (fun _ => (-1) ^ j) * g)) := by
      funext x; rw [← mul_assoc, cen, mul_assoc]
    show HasGaugeBound r _ (fun x => W (dg (fun _ => (-1) ^ j) * (x * g)))
    rw [e]
    refine h3 _ C hC fun a b => ⟨?_, ?_⟩
    · have : (dg (fun _ => (-1 : ℝˣ) ^ j) * g).val a b = ((-1 : ℝ) ^ j) * g.val a b := by
        rw [Units.val_mul]; simp [dg, Matrix.diagonal_mul]
      rw [this, norm_mul]; simpa using (hg a b).1
    · have : (dg (fun _ => (-1 : ℝˣ) ^ j) * g).inv a b = g.inv a b * ((-1 : ℝ) ^ j)⁻¹ := by
        show ((dg (fun _ => (-1 : ℝˣ) ^ j) * g)⁻¹).val a b = _
        rw [_root_.mul_inv_rev, Units.val_mul]
        show (g.inv * (diagonal fun _ : Fin n => (((-1 : ℝˣ) ^ j)⁻¹ : ℝˣ).val)) a b = _
        rw [Matrix.mul_diagonal]; simp
      rw [this, norm_mul]; simpa using (hg a b).2

theorem innerIntegrand_diagonalSign_mul {r : ℕ} (F : GL (Fin r) ℝ → ℂ) (e : Fin r → ℝˣ) (he : ∀ i, ‖(e i).val‖ = 1) (o : GL (Fin r) ℝ) (t : Fin r → ℝ) :
    inI (fun x => F (dg e * x)) o t = inI F o (fun i => (e i).val * t i) := by
  unfold inI
  by_cases h : ∀ i, t i ≠ 0
  · have h' : ∀ i, (e i).val * t i ≠ 0 := fun i => mul_ne_zero (e i).ne_zero (h i)
    rw [dif_pos h, dif_pos h']
    congr 1
    · show F (dg e * (dg (fun i => Units.mk0 (t i) (h i)) * o)) = _
      rw [← mul_assoc, ← ((GeneralLinearForms.Proofs₂.ReductionMatrixProperties.main ℝ r).dg.1)]
      congr 3
      funext i; apply Units.ext; rfl
    · refine Finset.prod_congr rfl fun i _ => ?_
      unfold mp md
      rw [norm_mul, he, one_mul]
  · have h' : ¬ ∀ i, (e i).val * t i ≠ 0 := fun h' => h fun i hi => h' i (by rw [hi, mul_zero])
    rw [dif_neg h, dif_neg h']

theorem iwasawaIntegrable_of_diagonalSign_mul {r : ℕ} (ν : Measure (GL (Fin r) ℝ)) [SFinite ν] (F : GL (Fin r) ℝ → ℂ) (e : Fin r → ℝˣ) (he : ∀ i, ‖(e i).val‖ = 1)
    (he2 : ∀ i, (e i).val * (e i).val = 1) (h : INi volume ν fun x => F (dg e * x)) : INi volume ν F := by
  unfold INi at h ⊢
  have mp1 : ∀ i, MeasurePreserving (fun x : ℝ => (e i).val * x) volume volume := fun i =>
    ⟨measurable_const.mul measurable_id, by
      rw [Real.map_volume_mul_left (e i).ne_zero, abs_inv, ← Real.norm_eq_abs, he]; simp⟩
  have mp2 := (MeasurePreserving.id ν).prod (measurePreserving_pi (fun _ : Fin r => (volume : Measure ℝ)) (fun _ => volume) mp1)
  have := mp2.integrable_comp_of_integrable h
  refine this.congr (Eventually.of_forall fun p => ?_)
  show inI (fun x => F (dg e * x)) p.1 (fun i => (e i).val * p.2 i) = inI F p.1 p.2
  rw [innerIntegrand_diagonalSign_mul F e he]
  congr 1; funext i; rw [← mul_assoc, he2, one_mul]

end GeneralLinearForms.Proofs₂.ConverseZetaIntegrandSign
