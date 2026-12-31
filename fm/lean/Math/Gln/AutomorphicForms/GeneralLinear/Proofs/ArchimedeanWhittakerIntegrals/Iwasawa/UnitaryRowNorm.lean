import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.UnipotentUnfolding

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnitaryRowNorm
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.HaarUnipotentUnfolding

variable {𝕜 : Type} [RCLike 𝕜] {m : ℕ}

theorem row_sq (o : GL (Fin (m + 1)) 𝕜) (ho : IsUnitaryGL o) (a : Fin (m + 1)) : ∑ b, ‖o.val a b‖ ^ 2 = 1 := by
  have h : (o.val * o.val.conjTranspose) a a = 1 := by rw [ho]; simp
  rw [Matrix.mul_apply] at h
  have e : ∀ b, o.val a b * o.val.conjTranspose b a = ((‖o.val a b‖ ^ 2 : ℝ) : 𝕜) := fun b => by
    rw [Matrix.conjTranspose_apply, RCLike.star_def, RCLike.mul_conj]; push_cast; rfl
  simp_rw [e] at h
  rw [← RCLike.ofReal_sum] at h
  exact_mod_cast h

theorem ent_le (o : GL (Fin (m + 1)) 𝕜) (ho : IsUnitaryGL o) (a b : Fin (m + 1)) : ‖o.val a b‖ ≤ 1 := by
  have h := row_sq o ho a
  have h1 : ‖o.val a b‖ ^ 2 ≤ ∑ b, ‖o.val a b‖ ^ 2 := Finset.single_le_sum (f := fun b => ‖o.val a b‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ b)
  rw [h] at h1
  nlinarith [norm_nonneg (o.val a b)]

theorem norm_row_bounds_of_unitary (o : GL (Fin (m + 1)) 𝕜) (ho : IsUnitaryGL o) (a : Fin (m + 1)) (v : Fin (m + 1) → 𝕜) (hv : ∀ b, ‖v b‖ = ‖o.val a b‖) : ‖v‖ ≤ 1 ∧ 1 ≤ (m + 1) * ‖v‖ := by
  constructor
  · exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun b => by rw [hv]; exact ent_le o ho a b
  · have h := row_sq o ho a
    have h1 : ∑ b, ‖o.val a b‖ ^ 2 ≤ ∑ _b : Fin (m + 1), ‖v‖ := Finset.sum_le_sum fun b _ => by
      have e1 := ent_le o ho a b
      have e2 : ‖o.val a b‖ ≤ ‖v‖ := by rw [← hv]; exact norm_le_pi_norm v b
      nlinarith [norm_nonneg (o.val a b)]
    rw [h] at h1
    simpa using h1

theorem main : IwasawaExtremeEntriesComparable := by
  intro 𝕜 _ m X y o t hy ho hX
  have e1 : ∀ b, X.val (Fin.last m) b = (t (Fin.last m)).val * o.val (Fin.last m) b := fun b => by
    rw [hX, Units.val_mul, Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single (Fin.last m)]
    · congr 1
      show (y.val * Matrix.diagonal fun i => ((t i : 𝕜ˣ) : 𝕜)) (Fin.last m) (Fin.last m) = _
      rw [Matrix.mul_diagonal, hy _ _ le_rfl, if_pos rfl, one_mul]
    · intro k _ hk
      have : (y.val * (dg t).val) (Fin.last m) k = 0 := by
        show (y.val * Matrix.diagonal fun i => ((t i : 𝕜ˣ) : 𝕜)) (Fin.last m) k = 0
        rw [Matrix.mul_diagonal, hy _ _ (Fin.le_last k), if_neg (Ne.symm hk), zero_mul]
      rw [this, zero_mul]
    · simp
  have oi : o⁻¹.val = o.val.conjTranspose := by
    have : o⁻¹ = ⟨o.val.conjTranspose, o.val, (mul_eq_one_comm.1 ho), ho⟩ := by
      rw [inv_eq_iff_mul_eq_one]; apply Units.ext; exact ho
    rw [this]
  have e2 : ∀ a, X⁻¹.val a 0 = o.val.conjTranspose a 0 * ((t 0)⁻¹ : 𝕜ˣ).val := fun a => by
    rw [hX, _root_.mul_inv_rev, _root_.mul_inv_rev, Units.val_mul, oi, Matrix.mul_apply, Finset.sum_eq_single 0]
    · congr 1
      rw [Units.val_mul]
      show ((Matrix.diagonal fun i => (((t i)⁻¹ : 𝕜ˣ) : 𝕜)) * y⁻¹.val) 0 0 = _
      rw [Matrix.diagonal_mul, uni_inv y hy 0 0 le_rfl, if_pos rfl, mul_one]
    · intro k _ hk
      have : ((dg t)⁻¹ * y⁻¹).val k 0 = 0 := by
        rw [Units.val_mul]
        show ((Matrix.diagonal fun i => (((t i)⁻¹ : 𝕜ˣ) : 𝕜)) * y⁻¹.val) k 0 = 0
        rw [Matrix.diagonal_mul, uni_inv y hy k 0 (Fin.zero_le k), if_neg hk, mul_zero]
      rw [this, mul_zero]
    · simp
  have pl : 0 < ‖(t (Fin.last m)).val‖ := norm_pos_iff.2 (t _).ne_zero
  have p0 : 0 < ‖(t 0).val‖ := norm_pos_iff.2 (t _).ne_zero
  have n1 : ‖X.val (Fin.last m)‖ = ‖(t (Fin.last m)).val‖ * ‖fun b => o.val (Fin.last m) b‖ := by
    have : X.val (Fin.last m) = (t (Fin.last m)).val • fun b => o.val (Fin.last m) b := funext fun b => e1 b
    rw [this, norm_smul]
  have n2 : ‖fun a => X⁻¹.val a 0‖ = ‖(t 0).val‖⁻¹ * ‖fun a => o.val.conjTranspose a 0‖ := by
    have : (fun a => X⁻¹.val a 0) = ((t 0)⁻¹ : 𝕜ˣ).val • fun a => o.val.conjTranspose a 0 := funext fun a => by rw [e2 a]; simp [mul_comm]
    rw [this, norm_smul, Units.val_inv_eq_inv_val, norm_inv]
  obtain ⟨a1, a2⟩ := norm_row_bounds_of_unitary o ho (Fin.last m) (fun b => o.val (Fin.last m) b) fun _ => rfl
  obtain ⟨b1, b2⟩ := norm_row_bounds_of_unitary o ho 0 (fun a => o.val.conjTranspose a 0) fun b => by rw [Matrix.conjTranspose_apply, norm_star]
  have q0 : 0 < ‖(t 0).val‖⁻¹ := inv_pos.2 p0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [n1]; nlinarith
  · rw [n1]; nlinarith
  · rw [n2]; nlinarith
  · rw [n2]; nlinarith

end GeneralLinearForms.Proofs₂.UnitaryRowNorm
