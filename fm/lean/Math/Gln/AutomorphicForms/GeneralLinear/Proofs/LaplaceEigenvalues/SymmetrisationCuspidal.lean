import Gln.AutomorphicForms.GeneralLinear.LaplaceEigenvalues.AdelicEigenfunctions
import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassicalMaassForms.ClassicalCuspIntegral

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology MatrixGroups

noncomputable section
namespace GeneralLinearForms.Proofs₂.SymmetrisationCuspidal
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms GeneralLinearForms.ClassicalMaassForms GeneralLinearForms.LaplaceEigenvalues

variable {n : ℕ}

theorem det_reflection₂ (hn : 0 < n) : (ep : GL (Fin n) ℝ).val.det = -1 := by
  show (diagonal fun a : Fin n => if a.val = 0 then (-1 : ℝ) else 1).det = -1
  rw [det_diagonal, Finset.prod_eq_single (⟨0, hn⟩ : Fin n)]
  · simp
  · intro b _ hb
    have : b.val ≠ 0 := fun h => hb (Fin.ext h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem reflection_mul_self : (ep : GL (Fin n) ℝ) * ep = 1 := Units.ext (ep : GL (Fin n) ℝ).val_inv

theorem ep_val_mul_self_eq_one : (ep : GL (Fin n) ℝ).val * (ep : GL (Fin n) ℝ).val = 1 := (ep : GL (Fin n) ℝ).val_inv

theorem reflection_transpose : (ep : GL (Fin n) ℝ).valᵀ = (ep : GL (Fin n) ℝ).val := diagonal_transpose _

theorem det_val_mul₂ (x y : GL (Fin n) ℝ) : (x * y).val.det = x.val.det * y.val.det := by rw [Units.val_mul, det_mul]

theorem det_val_ne_zero_real (x : GL (Fin n) ℝ) : x.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit _)).ne_zero

theorem symmetrisation_of_det_pos (hn : 0 < n) (ψ : GL (Fin n) ℝ → ℂ) (x : GL (Fin n) ℝ) (h : 0 < x.val.det) : sy ψ x = ψ x := by
  have h2 : ¬ 0 < (x * ep).val.det := by rw [det_val_mul₂, det_reflection₂ hn]; linarith
  unfold sy pl
  rw [if_pos h, if_neg h2, add_zero]

theorem symmetrisation_of_det_neg (hn : 0 < n) (ψ : GL (Fin n) ℝ → ℂ) (x : GL (Fin n) ℝ) (h : x.val.det < 0) : sy ψ x = ψ (x * ep) := by
  have h2 : 0 < (x * ep).val.det := by rw [det_val_mul₂, det_reflection₂ hn]; linarith
  unfold sy pl
  rw [if_neg (not_lt.2 h.le), if_pos h2, zero_add]

theorem apply_mul_eq_of_conformal_det_pos (hn : 0 < n) {N : ℕ} {ψ : GL (Fin n) ℝ → ℂ} (P : Psi N ψ) (g o : GL (Fin n) ℝ) (t : ℝ) (ho : o.val * o.valᵀ = t • 1)
    (hd : 0 < o.val.det) : ψ (g * o) = ψ g := by
  have ht0 : 0 ≤ t := by
    have h1 := congrFun (congrFun ho ⟨0, hn⟩) ⟨0, hn⟩
    simp only [mul_apply, transpose_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at h1
    rw [← h1]
    exact Finset.sum_nonneg fun b _ => mul_self_nonneg _
  have htn : t ^ n = o.val.det ^ 2 := by
    have h1 := congrArg Matrix.det ho
    rw [det_mul, det_transpose, det_smul, Fintype.card_fin, det_one, mul_one] at h1
    rw [← h1]; ring
  have ht : 0 < t := lt_of_le_of_ne ht0 fun h => by
    rw [← h, zero_pow hn.ne'] at htn
    exact (pow_pos hd 2).ne htn
  obtain ⟨s, hs, hss⟩ : ∃ s : ℝ, 0 < s ∧ s * s = t := ⟨√t, Real.sqrt_pos.2 ht, Real.mul_self_sqrt ht.le⟩
  let c : GL (Fin n) ℝ := ⟨s • 1, s⁻¹ • 1, by rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hs.ne', one_smul],
    by rw [smul_mul_smul_comm, mul_one, inv_mul_cancel₀ hs.ne', one_smul]⟩
  have e : g * o = g * (o * c⁻¹) * c := by group
  have hv : (o * c⁻¹).val = s⁻¹ • o.val := by
    show o.val * (s⁻¹ • 1) = _
    rw [mul_smul_comm, mul_one]
  rw [e, P.sc _ c s hs rfl]
  refine P.rot (o * c⁻¹) ?_ ?_ g
  · rw [hv, transpose_smul, smul_mul_smul_comm, ho, smul_smul, ← hss]
    have : s⁻¹ * s⁻¹ * (s * s) = 1 := by field_simp
    rw [this, one_smul]
  · have h2 : o.val.det = s ^ n := by
      refine (pow_left_inj₀ hd.le (pow_nonneg hs.le n) two_ne_zero).1 ?_
      rw [← htn, ← hss]; ring
    rw [hv, det_smul, Fintype.card_fin, h2, inv_pow, inv_mul_cancel₀ (pow_pos hs n).ne']

theorem det_specialLinear_intCast_real (σ : SpecialLinearGroup (Fin n) ℤ) : (integralToRealGL σ).val.det = 1 := by
  have h : (integralToRealGL σ).val = (Int.castRingHom ℝ).mapMatrix σ.val := by
    ext a b; simp [SpecialLinearGroup.mapGL]
  rw [h, ← RingHom.map_det, σ.det_coe]; simp

theorem det_u {i : ℕ} (x : Blk n i → ℝ) : 0 < (uni x : GL (Fin n) ℝ).val.det := by
  have := ClassicalCuspIntegral.det_pos (1 : GL (Fin n) ℝ) x
  simpa using this

theorem main : SymmetrisationIsCuspidal := by
  intro n N ψ hn P
  have simE : ∀ (o : GL (Fin n) ℝ) (t : ℝ), o.val * o.valᵀ = t • 1 → (o * ep).val * (o * ep).valᵀ = t • 1 ∧ (ep * o).val * (ep * o).valᵀ = t • 1 := by
    intro o t ho
    constructor
    · rw [Units.val_mul, transpose_mul, reflection_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc ep.val, ep_val_mul_self_eq_one, Matrix.one_mul, ho]
    · rw [Units.val_mul, transpose_mul, reflection_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc o.val, ho, smul_mul, Matrix.one_mul, Matrix.mul_smul, ep_val_mul_self_eq_one]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g o t ho
    rcases lt_or_gt_of_ne (det_val_ne_zero_real g) with hg | hg <;> rcases lt_or_gt_of_ne (det_val_ne_zero_real o) with hd | hd
    · have h1 : 0 < (g * o).val.det := by rw [det_val_mul₂]; exact mul_pos_of_neg_of_neg hg hd
      rw [symmetrisation_of_det_pos hn _ _ h1, symmetrisation_of_det_neg hn _ _ hg]
      have e : g * o = g * ep * (ep * o) := by rw [mul_assoc, ← mul_assoc ep, reflection_mul_self, one_mul]
      rw [e]
      exact apply_mul_eq_of_conformal_det_pos hn P _ _ t (simE o t ho).2 (by rw [det_val_mul₂, det_reflection₂ hn]; linarith)
    · have h1 : (g * o).val.det < 0 := by rw [det_val_mul₂]; exact mul_neg_of_neg_of_pos hg hd
      rw [symmetrisation_of_det_neg hn _ _ h1, symmetrisation_of_det_neg hn _ _ hg]
      have e : g * o * ep = g * ep * (ep * o * ep) := by
        have h5 : g * ep * (ep * o * ep) = g * (ep * ep) * o * ep := by group
        rw [h5, reflection_mul_self, mul_one]
      rw [e]
      refine apply_mul_eq_of_conformal_det_pos hn P _ _ t (simE _ t (simE o t ho).2).1 ?_
      rw [det_val_mul₂, det_val_mul₂, det_reflection₂ hn]; linarith
    · have h1 : (g * o).val.det < 0 := by rw [det_val_mul₂]; exact mul_neg_of_pos_of_neg hg hd
      rw [symmetrisation_of_det_neg hn _ _ h1, symmetrisation_of_det_pos hn _ _ hg, mul_assoc]
      exact apply_mul_eq_of_conformal_det_pos hn P _ _ t (simE o t ho).1 (by rw [det_val_mul₂, det_reflection₂ hn]; linarith)
    · have h1 : 0 < (g * o).val.det := by rw [det_val_mul₂]; exact mul_pos hg hd
      rw [symmetrisation_of_det_pos hn _ _ h1, symmetrisation_of_det_pos hn _ _ hg]
      exact apply_mul_eq_of_conformal_det_pos hn P _ _ t ho hd
  · intro γ hγ g
    have hG : GaR Set.univ N γ := fun a _ b => hγ a b
    have hdd : (integralToRealGL γ * g).val.det = g.val.det := by rw [det_val_mul₂, det_specialLinear_intCast_real, one_mul]
    rcases lt_or_gt_of_ne (det_val_ne_zero_real g) with hg | hg
    · rw [symmetrisation_of_det_neg hn _ _ (by rw [hdd]; exact hg), symmetrisation_of_det_neg hn _ _ hg, mul_assoc]
      exact P.inv γ hG _
    · rw [symmetrisation_of_det_pos hn _ _ (by rw [hdd]; exact hg), symmetrisation_of_det_pos hn _ _ hg]
      exact P.inv γ hG _
  · obtain ⟨C, hC⟩ := P.bdd
    refine ⟨C, fun g => ?_⟩
    rcases lt_or_gt_of_ne (det_val_ne_zero_real g) with hg | hg
    · rw [symmetrisation_of_det_neg hn _ _ hg]; exact hC _
    · rw [symmetrisation_of_det_pos hn _ _ hg]; exact hC _
  · intro σ i hi hi' g
    rcases lt_or_gt_of_ne (det_val_ne_zero_real g) with hg | hg
    · have h1 : ∀ x : Blk n i → ℝ, sy ψ (integralToRealGL σ * uni x * g) = ψ (integralToRealGL σ * uni x * (g * ep)) := fun x => by
        rw [symmetrisation_of_det_neg hn, mul_assoc]
        rw [det_val_mul₂, det_val_mul₂, det_specialLinear_intCast_real, one_mul]
        exact mul_neg_of_pos_of_neg (det_u x) hg
      simp only [h1]
      exact P.cu σ i hi hi' _
    · have h1 : ∀ x : Blk n i → ℝ, sy ψ (integralToRealGL σ * uni x * g) = ψ (integralToRealGL σ * uni x * g) := fun x => by
        rw [symmetrisation_of_det_pos hn]
        rw [det_val_mul₂, det_val_mul₂, det_specialLinear_intCast_real, one_mul]
        exact mul_pos (det_u x) hg
      simp only [h1]
      exact P.cu σ i hi hi' _
  · obtain ⟨x, hx, hne⟩ := P.ne
    intro h
    apply hne
    rw [← symmetrisation_of_det_pos hn ψ x hx, h]
    rfl

end GeneralLinearForms.Proofs₂.SymmetrisationCuspidal
