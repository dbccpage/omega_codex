import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.GroupsHermitianForms

open Complex RamanujanSelberg Matrix
open scoped Classical MatrixGroups Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MaassPositiveDeterminant
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ClassicalForms GeneralLinearForms.ClassicalMaassForms

variable {n : ℕ}

theorem det_pos (A : Matrix (Fin n) (Fin n) ℝ) : 0 < (NormedSpace.exp A).det := by
  have h : NormedSpace.exp A = NormedSpace.exp ((1 / 2 : ℝ) • A) * NormedSpace.exp ((1 / 2 : ℝ) • A) := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
    norm_num
  rw [h, det_mul]
  have hu : IsUnit (NormedSpace.exp ((1 / 2 : ℝ) • A)) := Matrix.isUnit_exp ((1 / 2 : ℝ) • A)
  have hd : IsUnit (NormedSpace.exp ((1 / 2 : ℝ) • A)).det := (Matrix.isUnit_iff_isUnit_det _).1 hu
  exact mul_self_pos.2 hd.ne_zero

theorem key (φ : GL (Fin n) ℝ → ℂ) (g u : GL (Fin n) ℝ) (hu : 0 < u.val.det) :
    pl φ (g * u) = if 0 < g.val.det then φ (g * u) else 0 := by
  unfold pl
  have : (0 < (g * u).val.det) ↔ 0 < g.val.det := by
    rw [Units.val_mul, det_mul]; exact mul_pos_iff_of_pos_right hu
  simp only [this]

theorem lie_positiveDetPart (X : Matrix (Fin n) (Fin n) ℝ) (φ : GL (Fin n) ℝ → ℂ) (g : GL (Fin n) ℝ) :
    lie (MonoidHom.id _) X (pl φ) g = pl (lie (MonoidHom.id _) X φ) g := by
  by_cases h : 0 < g.val.det
  · rw [show pl (lie (MonoidHom.id _) X φ) g = lie (MonoidHom.id _) X φ g from if_pos h]
    unfold lie
    congr 1
    funext t
    rw [key _ _ _ (det_pos _), if_pos h]
  · rw [show pl (lie (MonoidHom.id _) X φ) g = 0 from if_neg h]
    unfold lie
    refine (congrArg (fun f => deriv f 0) (funext fun t => ?_)).trans (deriv_const (0 : ℝ) (0 : ℂ))
    rw [key _ _ _ (det_pos _), if_neg h]

theorem dE_pl_comm (a b : Fin n) (φ : GL (Fin n) ℝ → ℂ) :
    elementaryLieDerivative (MonoidHom.id (GL (Fin n) ℝ)) a b (pl φ) = pl (elementaryLieDerivative (MonoidHom.id _) a b φ) := by
  funext g
  unfold elementaryLieDerivative
  rw [lie_positiveDetPart, lie_positiveDetPart]
  unfold pl
  split_ifs
  · rfl
  · simp

theorem main : St_pos := by
  intro n φ
  refine ⟨fun w => ?_, fun hs g => ?_⟩
  · induction w with
    | nil => rfl
    | cons p w ih =>
      show elementaryLieDerivative (MonoidHom.id _) p.1 p.2 (wd w (pl φ)) = pl (elementaryLieDerivative (MonoidHom.id _) p.1 p.2 (wd w φ))
      rw [ih, dE_pl_comm]
  · obtain ⟨Φ, hΦ, hv⟩ := hs g
    have hc : Continuous fun y : Fin n → Fin n → ℝ => g.val.det * (Matrix.of y).det :=
      continuous_const.mul (Continuous.matrix_det (A := fun y => Matrix.of y) continuous_id)
    have hg : g.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
    refine ⟨fun y => if 0 < g.val.det * (Matrix.of y).det then Φ y else 0, ?_, fun h => ?_⟩
    · intro x hx
      rcases lt_or_gt_of_ne (mul_ne_zero hg hx) with h | h
      · have hev : ∀ᶠ y in 𝓝 x, g.val.det * (Matrix.of y).det < 0 := hc.continuousAt.eventually_lt_const h
        refine (contDiffWithinAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
          (mem_nhdsWithin_of_mem_nhds (hev.mono fun y hy => if_neg (not_lt.2 hy.le))) (if_neg (not_lt.2 h.le))
      · have hev : ∀ᶠ y in 𝓝 x, 0 < g.val.det * (Matrix.of y).det := hc.continuousAt.eventually_const_lt h
        exact (hΦ x hx).congr_of_eventuallyEq
          (mem_nhdsWithin_of_mem_nhds (hev.mono fun y hy => if_pos hy)) (if_pos h)
    · have e : (g * (MonoidHom.id _) h).val.det = g.val.det * (Matrix.of h.val).det := by
        rw [Units.val_mul, det_mul]; rfl
      unfold pl
      rw [e, hv]

end GeneralLinearForms.Proofs₂.MaassPositiveDeterminant
