import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.Heights.IdeleNorm

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GodementJacquet.HeightBoundsDeterminant
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.IdeleLogNorm

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem P_ge (g : G k n) : 1 ≤ ∏ᶠ v, localMatrixSize v (gv v g) :=
  finprod_induction (p := fun t : ℝ => 1 ≤ t) le_rfl (fun _ _ hx hy => one_le_mul_of_one_le_of_one_le hx hy)
    (fun _ => le_max_left _ _)

theorem A_ge (g : G k n) : 1 ≤ 1 + nm (glInfiniteComponent g) := by
  unfold nm
  linarith [norm_nonneg (glInfiniteComponent g).val, norm_nonneg (glInfiniteComponent g).inv]

theorem val_le (g : G k n) (i j : Fin n) : ‖pinf (g.val i j)‖ ≤ 1 + nm (glInfiniteComponent g) := by
  have h : ‖(glInfiniteComponent g).val i j‖ ≤ ‖(glInfiniteComponent g).val‖ := entry_le _ i j
  have e : (glInfiniteComponent g).val i j = pinf (g.val i j) := rfl
  rw [e] at h
  unfold nm
  linarith [norm_nonneg (glInfiniteComponent g).inv]

theorem inv_le (g : G k n) (i j : Fin n) : ‖pinf (g.inv i j)‖ ≤ 1 + nm (glInfiniteComponent g) := by
  have h : ‖(glInfiniteComponent g).inv i j‖ ≤ ‖(glInfiniteComponent g).inv‖ := entry_le _ i j
  have e : (glInfiniteComponent g).inv i j = pinf (g.inv i j) := rfl
  rw [e] at h
  unfold nm
  linarith [norm_nonneg (glInfiniteComponent g).val]

theorem ideleLogNorm_entry_le_log_height (hb : AdeleComponentProperties k) (g : G k n) (a : (Ad k)ˣ) (i j : Fin n) (hij : a.val = g.val i j ∨ a.val = g.inv i j) :
    ln a ≤ Module.finrank ℚ k * Real.log (hh g) := by
  have hA := A_ge g
  have hP := P_ge g
  have hB : ‖pinf a.val‖ ≤ 1 + nm (glInfiniteComponent g) := by
    rcases hij with h | h <;> rw [h]
    · exact val_le g i j
    · exact inv_le g i j
  have hv : ∀ v, ‖pv v a.val‖ ≤ localMatrixSize v (gv v g) := by
    intro v
    rcases hij with h | h <;> rw [h]
    · exact norm_entry_le_localMatrixSize₃ v (gv v g) i j
    · exact norm_inv_entry_le_localMatrixSize₃ v (gv v g) i j
  refine (ln_le_log_of_local_bounds hb a _ _ (hasFiniteMulSupport_localMatrixSize hb g) hB hv).trans ?_
  rw [← Real.log_pow]
  apply Real.log_le_log (by positivity)
  have e : hh g = (1 + nm (glInfiniteComponent g)) * ∏ᶠ v, localMatrixSize v (gv v g) := rfl
  rw [e, mul_pow]
  exact mul_le_mul_of_nonneg_left (le_self_pow₀ hP Module.finrank_pos.ne') (by positivity)

theorem logNormDet_le_one_add_log_height (hb : AdeleComponentProperties k) (hn : 0 < n) (g : G k n) :
    lnd g ≤ ((Module.finrank ℚ k * (n.factorial + n) : ℕ) : ℝ) * (1 + Real.log (hh g)) := by
  have hA := A_ge g
  have hP := P_ge g
  set A := 1 + nm (glInfiniteComponent g) with hAdef
  set P := ∏ᶠ v, localMatrixSize v (gv v g) with hPdef
  have hB : ‖pinf (GeneralLinearGroup.det g).val‖ ≤ n.factorial * A ^ n := by
    have e : pinf (GeneralLinearGroup.det g).val = ((glInfiniteComponent g).val).det := RingHom.map_det pinf g.val
    rw [e]
    exact det_le_gen hn _ A fun i j => val_le g i j
  have hv : ∀ v, ‖pv v (GeneralLinearGroup.det g).val‖ ≤ localMatrixSize v (gv v g) ^ n := by
    intro v
    have e : pv v (GeneralLinearGroup.det g).val = ((gv v g).val).det := RingHom.map_det (pv v) g.val
    rw [e]
    exact det_le_fin hb v _ _ (zero_le_one.trans (localMatrixSize_ge_one v _)) fun i j => norm_entry_le_localMatrixSize₃ v (gv v g) i j
  have hs : Function.HasFiniteMulSupport fun v => localMatrixSize v (gv v g) ^ n := by
    apply (hasFiniteMulSupport_localMatrixSize hb g).subset
    intro v hv' h
    apply hv'
    simp only at h
    simp [h]
  have h1 := ln_le_log_of_local_bounds hb _ _ _ hs hB hv
  rw [← finprod_pow (hasFiniteMulSupport_localMatrixSize hb g), ← hPdef] at h1
  obtain ⟨d, hd⟩ : ∃ d, d = Module.finrank ℚ k := ⟨_, rfl⟩
  rw [← hd] at h1 ⊢
  have hd1 : (1 : ℝ) ≤ d := by rw [hd]; exact_mod_cast Module.finrank_pos
  unfold lnd
  refine h1.trans ?_
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hlf : Real.log n.factorial ≤ n.factorial := (Real.log_le_sub_one_of_pos hf).trans (by linarith)
  have hlA : 0 ≤ Real.log A := Real.log_nonneg hA
  have hlP : 0 ≤ Real.log P := Real.log_nonneg hP
  have e1 : Real.log ((n.factorial * A ^ n) ^ d * P ^ n) =
      d * (Real.log n.factorial + n * Real.log A) + n * Real.log P := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
  have e2 : Real.log (hh g) = Real.log A + Real.log P := by
    have e : hh g = A * P := rfl
    rw [e, Real.log_mul (by positivity) (by positivity)]
  rw [e1, e2]
  push_cast
  have hn1 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [mul_le_mul_of_nonneg_left hd1 (mul_nonneg hn1 hlP), mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ d) hf.le) hlA,
    mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ d) hf.le) hlP, mul_nonneg (by linarith : (0:ℝ) ≤ d) hn1]

theorem det_ne (γ : GL (Fin n) k) : γ.val.det ≠ 0 := by
  rw [← Matrix.GeneralLinearGroup.val_det_apply]
  exact Units.ne_zero _

theorem main : ConverseTheoremPreliminaries.St_base → St_ht → St_ht2 := by
  intro hB hH k _ _ n
  have hb := hB.bas k
  have L := hB.ln k
  have HA := hH k n
  refine ⟨Module.finrank ℚ k * (n.factorial + n), ?_, ?_⟩
  · intro g
    have hh1 : 0 ≤ Real.log (hh g) := Real.log_nonneg (HA.one g).1
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have hl : lnd g = 0 := by
        unfold lnd
        have : GeneralLinearGroup.det g = 1 := Units.ext (by simp [Matrix.det_fin_zero])
        rw [this, ideleLogNorm_one₂ L]
      rw [hl, abs_zero]
      positivity
    · rw [abs_le]
      constructor
      · have h := logNormDet_le_one_add_log_height hb hn g⁻¹
        rw [(HA.one g).2.1] at h
        have : lnd g⁻¹ = - lnd g := by
          unfold lnd
          rw [map_inv, ideleLogNorm_inv₂ L]
        linarith
      · exact logNormDet_le_one_add_log_height hb hn g
  · intro γ x j
    have hh1 : 0 ≤ Real.log (hh (rat γ * dg fun j => zr k (x j) : G k n)) := Real.log_nonneg (HA.one _).1
    have hc : (Module.finrank ℚ k : ℝ) ≤ ((Module.finrank ℚ k * (n.factorial + n) : ℕ) : ℝ) := by
      have : 1 ≤ n.factorial + n := le_add_right (Nat.factorial_pos n)
      exact_mod_cast Nat.le_mul_of_pos_right _ this
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc hh1)
    rw [abs_le]
    constructor
    · obtain ⟨i, hi⟩ : ∃ i, (γ⁻¹).val j i ≠ 0 := by
        by_contra h
        have h' : ∀ i, (γ⁻¹).val j i = 0 := fun i => by
          by_contra h2
          exact h ⟨i, h2⟩
        exact det_ne γ⁻¹ (Matrix.det_eq_zero_of_row_eq_zero j h')
      have hu : ((zr k (x j))⁻¹ * Units.map (algebraMap k (Ad k)).toMonoidHom (Units.mk0 _ hi)).val =
          (rat γ * dg fun j => zr k (x j) : G k n).inv j i := by
        show ((zr k (x j))⁻¹ : (Ad k)ˣ).val * algebraMap k (Ad k) ((γ⁻¹).val j i) =
          ((diagonal fun i => (((zr k (x i))⁻¹ : (Ad k)ˣ) : Ad k)) * γ.inv.map (algebraMap k (Ad k))) j i
        rw [Matrix.diagonal_mul, Matrix.map_apply]
        rfl
      have hl : ln ((zr k (x j))⁻¹ * Units.map (algebraMap k (Ad k)).toMonoidHom (Units.mk0 _ hi)) = - x j := by
        rw [L.mul, ideleLogNorm_inv₂ L, L.rat, (L.zr _).1, add_zero]
      have := ideleLogNorm_entry_le_log_height hb _ _ j i (Or.inr hu)
      linarith
    · obtain ⟨i, hi⟩ : ∃ i, γ.val i j ≠ 0 := by
        by_contra h
        have h' : ∀ i, γ.val i j = 0 := fun i => by
          by_contra h2
          exact h ⟨i, h2⟩
        exact det_ne γ (Matrix.det_eq_zero_of_column_eq_zero j h')
      have hu : (Units.map (algebraMap k (Ad k)).toMonoidHom (Units.mk0 _ hi) * zr k (x j)).val =
          (rat γ * dg fun j => zr k (x j) : G k n).val i j := by
        show algebraMap k (Ad k) (γ.val i j) * (zr k (x j) : (Ad k)ˣ).val =
          ((γ.val.map (algebraMap k (Ad k))) * diagonal fun i => ((zr k (x i) : (Ad k)ˣ) : Ad k)) i j
        rw [Matrix.mul_diagonal, Matrix.map_apply]
      have hl : ln (Units.map (algebraMap k (Ad k)).toMonoidHom (Units.mk0 _ hi) * zr k (x j)) = x j := by
        rw [L.mul, L.rat, (L.zr _).1, zero_add]
      have := ideleLogNorm_entry_le_log_height hb _ _ i j (Or.inl hu)
      linarith

end GeneralLinearForms.GodementJacquet.HeightBoundsDeterminant
