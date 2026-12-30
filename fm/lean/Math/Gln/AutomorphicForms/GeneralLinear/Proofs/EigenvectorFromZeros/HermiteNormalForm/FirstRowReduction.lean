import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.HermiteNormalForm.FirstRow

open Matrix

noncomputable section
namespace GeneralLinearForms.Proofs₂.HermiteNormalFormExistence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

variable {F : Type} [NormedField F] [IsUltrametricDist F]

theorem det_im {n : ℕ} {c : ℝ} (hc : 0 < c) {x x' : GL (Fin n) F} (h : ‖x.val.det‖ = c) (h' : ‖x'.val.det‖ = c) :
    ‖(x⁻¹ * x').val.det‖ = 1 := by
  have d1 : (x⁻¹).val.det * x.val.det = 1 := by rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one]
  have d2 : ‖(x⁻¹).val.det‖ * c = 1 := by rw [← h, ← norm_mul, d1, norm_one]
  rw [Units.val_mul, Matrix.det_mul, norm_mul, h', d2]

theorem E_red (π : Fˣ) (hπ : ‖π.val‖ < 1) {δ : ℝ} (hδ : δ < 1) (j : ℕ) {m : ℕ} {y : GL (Fin (m + 1 + 1)) F} (hy : Uni y)
    (l : Fin (m + 1 + 1) → ℤ) (hB : Omg δ (‖π.val‖ ^ j) (y * dg fun i => π ^ l i))
    (h00 : ‖(y * dg fun i => π ^ l i).val 0 0‖ = ‖π.val‖ ^ j) {c : ℝ} {T : Finset F} (hT : Res π.val j c T) :
    ∃ r : Fin (m + 1) → F, (∀ c, r c ∈ T) ∧ CongruenceMatrixGroup δ ((E π j r)⁻¹ * (y * dg fun i => π ^ l i)) := by
  have h0 : 0 < ‖π.val‖ := norm_pos_iff.2 π.ne_zero
  have p0 : 0 < ‖π.val‖ ^ j := pow_pos h0 j
  obtain ⟨f1, f2, f3⟩ := tri_facts π hπ hδ j hy l hB
  have l0 : l 0 = j := by
    rw [tri_apply, hy 0 0 le_rfl, if_pos rfl, one_mul, nz, ← zpow_natCast] at h00
    exact z_inj h0 hπ h00
  have ls : ∀ c : Fin (m + 1), l c.succ = 0 := by
    rw [Fin.sum_univ_succ, l0, add_eq_left] at f2
    exact fun c => (Finset.sum_eq_zero_iff_of_nonneg fun i _ => f1 i.succ).1 f2 c (Finset.mem_univ c)
  have By : ∀ a (c : Fin (m + 1)), (y * dg fun i => π ^ l i).val a c.succ = y.val a c.succ := fun a c => by
    rw [tri_apply, ls, zpow_zero, Units.val_one, mul_one]
  have B0 : ∀ c : Fin (m + 1), (y * dg fun i => π ^ l i).val c.succ 0 = 0 := fun c => by
    rw [tri_apply, hy _ _ (Fin.zero_le _), if_neg (Fin.succ_ne_zero c), zero_mul]
  have iy : HasIntegralEntries₆ y.val := fun a b => by
    refine Fin.cases ?_ (fun c => ?_) b
    · rw [hy a 0 (Fin.zero_le a)]; split_ifs <;> simp
    · rw [← By]; exact hB.1 _ _
  have ky : IntegralMatrixGroup y := integralMatrixGroup_of_norm_det_eq_one iy (by rw [uni_det hy, norm_one])
  have e0 : ∀ b, y.inv 0 0 * y.val 0 b + ∑ c : Fin (m + 1), y.inv 0 c.succ * y.val c.succ b =
      (1 : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) F) 0 b := fun b => by
    rw [← y.inv_val, Matrix.mul_apply]
    exact (Fin.sum_univ_succ fun c => y.inv 0 c * y.val c b).symm
  have y00 : y.inv 0 0 = 1 := by
    have := e0 0
    rw [hy 0 0 le_rfl, if_pos rfl, mul_one, Matrix.one_apply_eq] at this
    rw [← this, left_eq_add]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [hy _ _ (Fin.zero_le _), if_neg (Fin.succ_ne_zero c), mul_zero]
  choose r hr using fun c : Fin (m + 1) => (hT.2.2 (-y.inv 0 c.succ) (by rw [norm_neg]; exact ky.2 _ _)).exists
  have bd : ∀ b, ‖(y * dg fun i => π ^ l i).val 0 b - ∑ c, r c * (y * dg fun i => π ^ l i).val c.succ b‖ ≤ ‖π.val‖ ^ j := by
    intro b
    refine Fin.cases ?_ (fun d => ?_) b
    · simp only [B0, mul_zero, Finset.sum_const_zero, sub_zero]; exact h00.le
    · simp only [By]
      have := e0 d.succ
      rw [y00, one_mul, Matrix.one_apply_ne (Fin.succ_ne_zero d).symm] at this
      have e : y.val 0 d.succ - ∑ c, r c * y.val c.succ d.succ = ∑ c, (-y.inv 0 c.succ - r c) * y.val c.succ d.succ := by
        rw [eq_neg_of_add_eq_zero_left this]
        simp only [sub_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      rw [e]
      exact sum_le p0.le _ _ (fun c => (hr c).2) (fun c => iy _ _)
  have hl : Fin.last (m + 1) ≠ 0 := (Fin.last_pos).ne'
  refine ⟨r, fun c => (hr c).1, integralMatrixGroup_of_norm_det_eq_one (fun a b => ?_) (det_im p0 (firstRowRepresentative_bound π hπ.le ((norm_nonneg _).trans (hB.2.1 0)) j r
    fun c => hT.2.1 _ (hr c).1).2.2 hB.2.2), fun b => ?_⟩
  · by_cases ha : a = 0
    · subst ha
      rw [kap_0, inv_mul_le_iff₀ p0, mul_one]; exact bd b
    · rw [kap_s _ _ _ _ _ _ ha]; exact hB.1 _ _
  · rw [Matrix.sub_apply, kap_s _ _ _ _ _ _ hl, ← Matrix.sub_apply]; exact hB.2.1 b

end GeneralLinearForms.Proofs₂.HermiteNormalFormExistence
