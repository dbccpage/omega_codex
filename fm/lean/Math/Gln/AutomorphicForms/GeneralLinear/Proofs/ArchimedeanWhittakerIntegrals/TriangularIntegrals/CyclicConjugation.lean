import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.TriangularIntegrals.LeftMatrixNorm

open Filter Complex Matrix MeasureTheory Set Function
open scoped Classical ComplexConjugate ENNReal Topology Nat

noncomputable section
namespace GeneralLinearForms.Proofs₂.TriangularIntegralIntegrability
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.UnipotentIntegralContinuityGrowth

variable {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}

abbrev E2 (𝕜 : Type) (n r : ℕ) : Type := (Tri r → 𝕜) × (Fin r → Fin (n - r - 1) → 𝕜)

def TriangularBlockMatrix (p : E2 𝕜 n r) : Mx n 𝕜 := fun a c =>
  if ha : a.val < r then (if hb : c.val < r then tri p.1 ⟨c, hb⟩ ⟨a, ha⟩ else if hc : r < c.val then p.2 ⟨a, ha⟩ ⟨c.val - r - 1, by have := c.isLt; omega⟩ else 0)
  else if a = c then 1 else 0

theorem hY_lw_eq_gm_Hm (p : E2 𝕜 n r) (hb : p.1 ∈ NonzeroDiagonalSet r) : (hY (lw p.1) p.2 : GL (Fin n) 𝕜) = gm (TriangularBlockMatrix p) := by
  unfold hY
  congr 1
  funext a c
  unfold TriangularBlockMatrix
  simp only [lowerTriangular_eq_gm, gm_val _ (Lm_unit p.1 hb)]
  rfl

theorem continuous_Hm_apply (a c : Fin n) : Continuous fun p : E2 𝕜 n r => TriangularBlockMatrix p a c := by
  unfold TriangularBlockMatrix
  by_cases ha : a.val < r
  · by_cases hb : c.val < r
    · simp only [dif_pos ha, dif_pos hb]; exact (tri_cont _ _).comp continuous_fst
    · by_cases hc : r < c.val
      · simp only [dif_pos ha, dif_neg hb, dif_pos hc]
        exact (continuous_apply _).comp ((continuous_apply _).comp continuous_snd)
      · simp only [dif_pos ha, dif_neg hb, dif_neg hc]; exact continuous_const
  · simp only [dif_neg ha]; exact continuous_const

theorem finRotate_pow_val_eq_add_mod (s : ℕ) (a : Fin n) : (((finRotate n) ^ s) a).val = (a.val + s) % n := by
  induction s generalizing a with
  | zero => simp [Nat.mod_eq_of_lt a.isLt]
  | succ s ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih, rot]
    split_ifs with h
    · have : a.val + (s + 1) = s + n := by omega
      rw [this, Nat.add_mod_right, zero_add]
    · congr 1; omega

theorem rv (h : r < n) (a : Fin n) : (((finRotate n) ^ r) a).val = if a.val + r < n then a.val + r else a.val + r - n := by
  rw [finRotate_pow_val_eq_add_mod]
  split_ifs with h1
  · exact Nat.mod_eq_of_lt h1
  · have := a.isLt
    rw [Nat.mod_eq_sub_mod (not_lt.1 h1), Nat.mod_eq_of_lt (by omega)]

theorem rotation_pow_mul_val_eq_submatrix (s : ℕ) (B : GL (Fin n) 𝕜) : (sg n ^ s * B).val = B.val.submatrix ((finRotate n) ^ s) id := by
  induction s generalizing B with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, mul_assoc, ih]
    have v : (sg n * B).val = B.val.submatrix (finRotate n) id := pmL (finRotate n) B.val
    rw [v, pow_succ']; rfl

def RotatedTriangularBlockMatrix (p : E2 𝕜 n r) : Mx n 𝕜 := fun a c => TriangularBlockMatrix p (((finRotate n) ^ r) a) (((finRotate n) ^ r) c)

theorem continuous_AR : Continuous (RotatedTriangularBlockMatrix : E2 𝕜 n r → Mx n 𝕜) := continuous_pi fun a => continuous_pi fun c => continuous_Hm_apply _ _

theorem AR_apply_eq_zero_of_lt (h : r < n) (p : E2 𝕜 n r) (a c : Fin n) (hac : a < c) : RotatedTriangularBlockMatrix p a c = 0 := by
  have h1 : a.val < c.val := hac
  have ha := rv h a
  have hc := rv h c
  have hcl := c.isLt
  unfold RotatedTriangularBlockMatrix TriangularBlockMatrix
  by_cases h2 : a.val + r < n
  · rw [if_pos h2] at ha
    rw [dif_neg (by omega), if_neg]
    intro e; exact absurd (((finRotate n) ^ r).injective e) (ne_of_lt hac)
  · rw [if_neg h2] at ha
    rw [if_neg (by omega)] at hc
    rw [dif_pos (by omega), dif_pos (by omega)]
    exact tri_gt _ _ _ (by show _ < _; simp only [Fin.lt_def]; omega)

theorem Hm_apply_diag₂ (p : E2 𝕜 n r) (i : Fin n) : TriangularBlockMatrix p i i = if e : i.val < r then p.1 (dgT ⟨i, e⟩) else 1 := by
  unfold TriangularBlockMatrix
  by_cases e : i.val < r
  · rw [dif_pos e, dif_pos e, dif_pos e, tri_apply_diag]
  · rw [dif_neg e, dif_neg e, if_pos rfl]

theorem isUnit_AR (h : r < n) (p : E2 𝕜 n r) (hb : p.1 ∈ NonzeroDiagonalSet r) : IsUnit (of (RotatedTriangularBlockMatrix p)) :=
  unit_low _ (AR_apply_eq_zero_of_lt h p) fun i => by
    show TriangularBlockMatrix p _ _ ≠ 0
    rw [Hm_apply_diag₂]; split_ifs with e; exacts [hb _, one_ne_zero]

theorem hd_AR_eq_prod (h : r ≤ n) (p : E2 𝕜 n r) : hd (RotatedTriangularBlockMatrix p) = ∏ i : Fin r, max ‖p.1 (dgT i)‖ ‖p.1 (dgT i)‖⁻¹ := by
  unfold hd
  have : ∏ i, max ‖RotatedTriangularBlockMatrix p i i‖ ‖RotatedTriangularBlockMatrix p i i‖⁻¹ = ∏ x, max ‖TriangularBlockMatrix p x x‖ ‖TriangularBlockMatrix p x x‖⁻¹ :=
    Equiv.prod_comp ((finRotate n) ^ r) fun x => max ‖TriangularBlockMatrix p x x‖ ‖TriangularBlockMatrix p x x‖⁻¹
  rw [this, prod_castLE h]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Hm_apply_diag₂, dif_pos (by exact i.isLt)]; rfl
  · intro i hi; rw [Hm_apply_diag₂, dif_neg (not_lt.2 hi)]; simp

theorem Hm_eq_AR_finRotate_pow_symm (p : E2 𝕜 n r) (x y : Fin n) : TriangularBlockMatrix p x y = RotatedTriangularBlockMatrix p (((finRotate n) ^ r).symm x) (((finRotate n) ^ r).symm y) := by
  unfold RotatedTriangularBlockMatrix; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem norm_le_norm_AR (h : r < n) (p : E2 𝕜 n r) : ‖p‖ ≤ ‖RotatedTriangularBlockMatrix p‖ := by
  refine max_le ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun q => ?_
    have : p.1 q = TriangularBlockMatrix p (Fin.castLE h.le q.1.2) (Fin.castLE h.le q.1.1) := by
      unfold TriangularBlockMatrix; rw [dif_pos (show (Fin.castLE h.le q.1.2).val < r from q.1.2.isLt), dif_pos (show (Fin.castLE h.le q.1.1).val < r from q.1.1.isLt)]; exact (tri_le p.1 q).symm
    rw [this, Hm_eq_AR_finRotate_pow_symm]; exact ent _ _ _
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun x => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
    have hj := j.isLt
    have : p.2 x j = TriangularBlockMatrix p (Fin.castLE h.le x) ⟨j.val + r + 1, by omega⟩ := by
      unfold TriangularBlockMatrix
      rw [dif_pos (show (Fin.castLE h.le x).val < r from x.isLt), dif_neg (by simp only; omega), dif_pos (by simp only; omega)]
      exact congrArg (p.2 x) (Fin.ext (by simp only; omega))
    rw [this, Hm_eq_AR_finRotate_pow_symm]; exact ent _ _ _

theorem lq_gm_AR (h : r < n) (p : E2 𝕜 n r) (hb : p.1 ∈ NonzeroDiagonalSet r) : IsLowerTriangularBlockSum (gm (RotatedTriangularBlockMatrix p) : GL (Fin n) 𝕜) := by
  have hv := gm_val (RotatedTriangularBlockMatrix p) (isUnit_AR h p hb)
  have inj := ((finRotate n) ^ r).injective
  have h0 : (((finRotate n) ^ r) ⟨0, by omega⟩).val = r := by rw [rv h, if_pos (by simp only; omega)]; simp
  refine ⟨fun a c hac => by rw [hv]; exact AR_apply_eq_zero_of_lt h p a c hac, ⟨0, by omega⟩, fun a => ?_, fun c => ?_, fun a c h1 _ => ?_⟩
  · rw [hv]; unfold RotatedTriangularBlockMatrix TriangularBlockMatrix
    by_cases ha : (((finRotate n) ^ r) a).val < r
    · rw [dif_pos ha, dif_neg (by omega), dif_neg (by omega), if_neg]
      intro e; rw [e] at ha; omega
    · rw [dif_neg ha]; exact if_congr inj.eq_iff rfl rfl
  · rw [hv]; unfold RotatedTriangularBlockMatrix TriangularBlockMatrix
    rw [dif_neg (by omega)]; exact if_congr inj.eq_iff rfl rfl
  · exact absurd h1 (by simp [Fin.lt_def])

theorem sg_pow_mul_gm_Hm (h : r < n) (p : E2 𝕜 n r) (hb : p.1 ∈ NonzeroDiagonalSet r) : (sg n ^ r * gm (TriangularBlockMatrix p) : GL (Fin n) 𝕜) = gm (RotatedTriangularBlockMatrix p) * sg n ^ r := by
  have hv := isUnit_AR h p hb
  have es : (of (RotatedTriangularBlockMatrix p) : Matrix (Fin n) (Fin n) 𝕜) = (of (TriangularBlockMatrix p)).submatrix ((finRotate n) ^ r) ((finRotate n) ^ r) := rfl
  have hu : IsUnit (of (TriangularBlockMatrix p)) := by
    rw [Matrix.isUnit_iff_isUnit_det] at hv ⊢
    rwa [es, Matrix.det_submatrix_equiv_self] at hv
  apply Units.ext
  rw [rotation_pow_mul_val_eq_submatrix, gm_val' _ hu, Units.val_mul, gm_val' _ hv, es]
  have e1 : (sg n ^ r : GL (Fin n) 𝕜).val = (1 : Matrix (Fin n) (Fin n) 𝕜).submatrix ((finRotate n) ^ r) id := by
    have := rotation_pow_mul_val_eq_submatrix r (1 : GL (Fin n) 𝕜); rwa [mul_one] at this
  rw [e1]
  have := Matrix.submatrix_mul_equiv (of (TriangularBlockMatrix p)) (1 : Matrix (Fin n) (Fin n) 𝕜) ((finRotate n) ^ r) ((finRotate n) ^ r) id
  rw [this, mul_one]

end GeneralLinearForms.Proofs₂.TriangularIntegralIntegrability
