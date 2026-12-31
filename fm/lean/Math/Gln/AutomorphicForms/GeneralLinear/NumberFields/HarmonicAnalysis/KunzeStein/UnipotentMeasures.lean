import Gln.AutomorphicForms.GeneralLinear.NumberFields.HarmonicAnalysis.KunzeStein.Basic
open Filter RamanujanSelberg Matrix MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace GeneralLinearForms.KunzeStein
open GeneralLinearForms.SymmetricFunctions (Uni dg)
open GeneralLinearForms.Proofs₂.HarishChandraFunction_xi (nu SL LF)
variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {τ : Measure K} {d n : ℕ} {Kp : ∀ n, Subgroup (GL (Fin n) K)}
local notation "𝔾" => GL (Fin (n + 1)) K
local notation "ℙ" => {p : Fin (n + 1) × Fin (n + 1) // Prod.fst p < Prod.snd p}
namespace uni

theorem one {ι : Type} [Fintype ι] (L : LF τ d Kp) (i : ι) {c φ : (ι → K) → K} (hc : Measurable c) (hφ : Measurable φ) (h0 : ∀ x, c x ≠ 0)
    (dc : ∀ x t, c (Function.update x i t) = c x) (dφ : ∀ x t, φ (Function.update x i t) = φ x) {F : (ι → K) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F (Function.update x i (c x * x i + φ x)) * md d (c x) ∂(Measure.pi fun _ => τ) = ∫⁻ x, F x ∂(Measure.pi fun _ => τ) := by
  have := sig L
  have := L.haar
  have m1 : Measurable fun x : ι → K => Function.update x i (c x * x i + φ x) :=
    measurable_update'.comp (measurable_id.prodMk ((hc.mul (measurable_pi_apply i)).add hφ))
  refine lintegral_eq_of_lmarginal_eq {i} ((hF.comp m1).mul (measurable_modulus₂.comp hc)) hF ?_
  rw [lmarginal_singleton, lmarginal_singleton]
  funext x
  simp only [dc, dφ, Function.update_self, Function.update_idem]
  have m2 : Measurable fun t : K => F (Function.update x i (t + φ x)) := hF.comp ((measurable_update x).comp (measurable_add_const _))
  rw [lintegral_mul_const _ (m2.fun_comp (measurable_const_mul (c x))), lint_scal L (h0 x) m2,
    lintegral_add_right_eq_self (fun t => F (Function.update x i t)), mul_right_comm, ENNReal.inv_mul_cancel (md_ne_zero_of_ne_zero (h0 x)) (md_apply_ne_top _), one_mul]

theorem tri {ι : Type} [Fintype ι] (L : LF τ d Kp) (r : ι → ℕ) {c φ : ι → (ι → K) → K} (hc : ∀ i, Measurable (c i)) (hφ : ∀ i, Measurable (φ i)) (h0 : ∀ i x, c i x ≠ 0)
    (dc : ∀ i x y, (∀ j, r j < r i → x j = y j) → c i x = c i y) (dφ : ∀ i x y, (∀ j, r j < r i → x j = y j) → φ i x = φ i y) {F : (ι → K) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F (fun i => c i x * x i + φ i x) * ∏ i, md d (c i x) ∂(Measure.pi fun _ => τ) = ∫⁻ x, F x ∂(Measure.pi fun _ => τ) := by
  have key : ∀ s : Finset ι, ∫⁻ x, F (fun i => if i ∈ s then c i x * x i + φ i x else x i) * ∏ i ∈ s, md d (c i x) ∂(Measure.pi fun _ => τ) = ∫⁻ x, F x ∂(Measure.pi fun _ => τ) := by
    intro s
    induction s using Finset.induction_on_max_value r with
    | empty => simp
    | insert a s ha hr ih =>
      have up : ∀ i, r i ≤ r a → ∀ (x : ι → K) t j, r j < r i → Function.update x a t j = x j := fun i hi x t j hj =>
        Function.update_of_ne (by rintro rfl; omega) _ _
      have mG : Measurable fun x : ι → K => F (fun i => if i ∈ s then c i x * x i + φ i x else x i) * ∏ i ∈ s, md d (c i x) := by
        refine (hF.comp (measurable_pi_iff.2 fun i => ?_)).mul (Finset.measurable_prod _ fun i _ => measurable_modulus₂.comp (hc i))
        split_ifs
        · exact ((hc i).mul (measurable_pi_apply i)).add (hφ i)
        · exact measurable_pi_apply i
      rw [← ih, ← one L a (hc a) (hφ a) (h0 a) (fun x t => dc a _ _ (up a le_rfl x t)) (fun x t => dφ a _ _ (up a le_rfl x t)) mG]
      refine lintegral_congr fun x => ?_
      rw [Finset.prod_insert ha, mul_assoc, mul_comm (md d (c a x))]
      congr 2
      · funext i
        by_cases hi : i ∈ s
        · rw [if_pos (Finset.mem_insert_of_mem hi), if_pos hi, dc i _ _ (up i (hr i hi) x _), dφ i _ _ (up i (hr i hi) x _), Function.update_of_ne (by rintro rfl; exact ha hi)]
        · rw [if_neg hi]
          by_cases h : i = a
          · subst h; simp
          · rw [if_neg (by simp [h, hi]), Function.update_of_ne h]
      · exact Finset.prod_congr rfl fun i hi => by rw [dc i _ _ (up i (hr i hi) x _)]
  simpa using key Finset.univ

theorem uni_mul {y z : 𝔾} (hy : Uni y) (hz : Uni z) : Uni (y * z) := fun a b h => by
  rw [Units.val_mul, mul_apply, Finset.sum_eq_single a, hy a a le_rfl, hz a b h, if_pos rfl, one_mul]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h1 | h1
    · rw [hy a k h1.le, if_neg hk.symm, zero_mul]
    · rw [hz k b (h.trans h1.le), if_neg (h.trans_lt h1).ne', mul_zero]
  · simp

theorem left (L : LF τ d Kp) {y : 𝔾} (hy : Uni y) {F : (ℙ → K) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F (fun p => (y * gl n (um n x)).val p.1.1 p.1.2) ∂(Measure.pi fun _ => τ) = ∫⁻ x, F x ∂(Measure.pi fun _ => τ) := by
  rw [← tri L (fun p : ℙ => n - p.1.1.val) (c := fun _ _ => 1) (φ := fun p x => ∑ k ∈ Finset.univ.erase p.1.1, y.val p.1.1 k * um n x k p.1.2)
    (fun _ => measurable_const) (fun p => Finset.measurable_sum _ fun k _ => (measurable_um _ _).const_mul _) (fun _ _ => one_ne_zero) (fun _ _ _ _ => rfl) ?_ hF]
  · refine lintegral_congr fun x => ?_
    simp only [modulus_one₂, Finset.prod_const_one, mul_one]
    congr 1
    funext p
    rw [Units.val_mul, val_gl_upperUnitriangular, mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ p.1.1), hy _ _ le_rfl, if_pos rfl, um_apply_eq_dite, dif_pos p.2]
  · intro p x x' h
    refine Finset.sum_congr rfl fun k hk => ?_
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hk) with h1 | h1
    · rw [hy _ k h1.le, if_neg h1.ne', zero_mul, zero_mul]
    · rw [um_apply_eq_dite, um_apply_eq_dite]
      split_ifs with h2
      · rw [h ⟨(k, p.1.2), h2⟩ (by have := k.2; have : p.1.1.val < k.val := h1; simp only; omega)]
      · rfl
      · rfl

theorem p1 (L : LF τ d Kp) (y : 𝔾) (hy : Uni y) : (dy τ n).map (y * ·) = dy τ n := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf (measurable_const_mul y), lintegral_upperUnipotentMeasure (hf.fun_comp (measurable_const_mul y)), lintegral_upperUnipotentMeasure hf, ← left L hy (hf.fun_comp meas_y)]
  exact lintegral_congr fun x => by rw [gl_um_eq_self_of_uni (uni_mul hy (unipotent_gl_upperUnitriangular x))]

theorem right (L : LF τ d Kp) {y u : 𝔾} (hy : Uni y) (hu : u.val = y.valᵀ) {f : 𝔾 → ℝ≥0∞} (hf : Measurable f) : ∫⁻ v, f (v * u) ∂dv τ n = ∫⁻ v, f v ∂dv τ n := by
  rw [lintegral_lowerUnipotentMeasure (hf.fun_comp (measurable_mul_const u)), lintegral_lowerUnipotentMeasure hf, ← left L hy (hf.fun_comp meas_v)]
  refine lintegral_congr fun x => ?_
  have := congrArg Units.val (gl_um_eq_self_of_uni (uni_mul hy (unipotent_gl_upperUnitriangular x)))
  rw [val_gl_upperUnitriangular] at this
  show f _ = f _
  rw [this]
  congr 1
  exact (gl_eq (by rw [Units.val_mul, Units.val_mul, val_gl_upperUnitriangular, val_gl_upperUnitriangular_transpose, hu, transpose_mul])).symm

def rv : ℙ ≃ ℙ where
  toFun p := ⟨(p.1.2.rev, p.1.1.rev), Fin.rev_lt_rev.2 p.2⟩
  invFun p := ⟨(p.1.2.rev, p.1.1.rev), Fin.rev_lt_rev.2 p.2⟩
  left_inv p := by simp
  right_inv p := by simp

theorem p2 (L : LF τ d Kp) : (dy τ n).map (fun y => w0 n * y * w0 n) = dv τ n := by
  have := sig L
  have mp := measurePreserving_arrowCongr' (fun _ : ℙ => τ) (fun _ : ℙ => τ) rv (MeasurableEquiv.refl K) fun _ => MeasurePreserving.id τ
  rw [dv, ← mp.map_eq, Measure.map_map meas_v mp.measurable, dy, Measure.map_map (by fun_prop) meas_y]
  congr 1
  funext x
  refine (gl_eq ?_).symm
  simp only [Function.comp, Units.val_mul, w0, gl_perm, val_gl_upperUnitriangular, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext a b
  simp only [submatrix_apply, transpose_apply, um_apply_eq_dite, id, Fin.revPerm_symm, Fin.revPerm_apply, Fin.rev_lt_rev, Fin.rev_inj, eq_comm (a := a)]
  rfl

theorem cnt (u : Fin (n + 1) → ℝ≥0∞) (h0 : ∀ i, u i ≠ 0) (h1 : ∀ i, u i ≠ ∞) : (∏ i, u i ^ (-2 * rho n i)) * ∏ p : ℙ, u p.1.1 * (u p.1.2)⁻¹ = 1 := by
  have e : ∀ g : Fin (n + 1) × Fin (n + 1) → ℝ≥0∞, ∏ p : ℙ, g p.1 = ∏ a, ∏ b, if a < b then g (a, b) else 1 := fun g => by
    rw [← Finset.prod_subtype (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) => p.1 < p.2) (by simp) g, Finset.prod_filter, Fintype.prod_prod_type]
  rw [Finset.prod_mul_distrib, e fun p => u p.1, e fun p => (u p.2)⁻¹, Finset.prod_comm (f := fun a b => if a < b then (u b)⁻¹ else 1),
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  dsimp only
  rw [← Finset.prod_filter, ← Finset.prod_filter, Finset.prod_const, Finset.prod_const, Finset.filter_lt_eq_Ioi, Finset.filter_gt_eq_Iio, Fin.card_Ioi, Fin.card_Iio,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ENNReal.inv_rpow, ← ENNReal.rpow_neg, ← ENNReal.rpow_add _ _ (h0 i) (h1 i), ← ENNReal.rpow_add _ _ (h0 i) (h1 i)]
  convert ENNReal.rpow_zero
  rw [rho, Nat.add_sub_cancel, Nat.cast_sub i.is_le]; ring

theorem p3 (L : LF τ d Kp) (t : Fin (n + 1) → Kˣ) : (dy τ n).map (fun y => dg t * y * (dg t)⁻¹) = (∏ i, md d (t i).val ^ (-2 * rho n i)) • dy τ n := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have m : Measurable fun y : 𝔾 => dg t * y * (dg t)⁻¹ := by fun_prop
  rw [lintegral_map hf m, lintegral_upperUnipotentMeasure (hf.fun_comp m), lintegral_smul_measure, lintegral_upperUnipotentMeasure hf, smul_eq_mul,
    ← tri L (fun _ : ℙ => 0) (c := fun p _ => (t p.1.1).val * ((t p.1.2).val)⁻¹) (φ := fun _ _ => 0) (fun _ => measurable_const) (fun _ => measurable_const)
      (fun _ _ => by simp) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (hf.fun_comp meas_y),
    lintegral_mul_const' _ _ (ENNReal.prod_ne_top fun _ _ => md_apply_ne_top _), mul_left_comm]
  simp only [modulus_mul₃, fun i => modulus_inv (d := d) (t i).ne_zero]
  rw [cnt (fun i => md d (t i).val) (fun i => md_ne_zero_of_ne_zero (Units.ne_zero _)) (fun i => md_apply_ne_top _), mul_one]
  refine lintegral_congr fun x => congrArg f (gl_eq ?_).symm
  ext a b
  show ((diagonal fun i => (t i).val) * (gl n (um n x)).val * diagonal fun i => ((t i)⁻¹).val) a b = _
  rw [mul_diagonal, diagonal_mul, val_gl_upperUnitriangular, um_apply_eq_dite, um_apply_eq_dite]
  split_ifs with h1 h2
  · simp only [Units.val_inv_eq_inv_val]; ring
  · simp [h2]
  · simp

theorem p4 (L : LF τ d Kp) (i : Fin n) (f : 𝔾 → ℝ≥0∞) (γ : K → ℝ≥0∞) (hf : Measurable f) (hγ : Measurable γ) (h1 : ∫⁻ t, γ t ∂τ = 1) :
    ∫⁻ v, f v ∂dv τ n = ∫⁻ v, γ (v.val (Fin.succ i) i.castSucc) * R τ d n i 1 f v ∂dv τ n := by
  have := sig L
  have := sFinite_dv (n := n) L
  have := L.haar
  have lt : i.castSucc < i.succ := Fin.castSucc_lt_succ
  have me := meas_ent (K := K) i.succ i.castSucc
  have mt := measurable_gl_transvection (K := K) i.succ i.castSucc
  have dg1 : ∀ᵐ v ∂dv τ n, v.val i.succ i.succ = 1 :=
    (ae_map_iff meas_v.aemeasurable (meas_ent _ _ (measurableSet_singleton 1))).2 (.of_forall fun x => by simp [val_gl_upperUnitriangular_transpose, um_apply_eq_dite])
  symm
  calc _ = ∫⁻ v, ∫⁻ t, γ (v.val (Fin.succ i) i.castSucc) * f (v * gl n (transvection i.succ i.castSucc t)) ∂τ ∂dv τ n := by
        refine lintegral_congr fun v => ?_
        rw [lintegral_const_mul _ (by fun_prop)]
        simp [R]
    _ = ∫⁻ t, ∫⁻ v, γ (v.val (Fin.succ i) i.castSucc - t) * f v ∂dv τ n ∂τ := by
        rw [lintegral_lintegral_swap ((hγ.comp (me.comp measurable_fst)).mul (hf.comp (measurable_fst.mul (mt.comp measurable_snd)))).aemeasurable]
        refine lintegral_congr fun t => ?_
        rw [← right L (y := gl n (transvection i.castSucc i.succ t)) (u := gl n (transvection i.succ i.castSucc t)) ?_ ?_
          (f := fun v => γ (v.val (Fin.succ i) i.castSucc - t) * f v) ((hγ.comp (me.sub_const t)).mul hf)]
        · refine lintegral_congr_ae (dg1.mono fun v hv => ?_)
          simp only [Units.val_mul, val_gl_transvection lt.ne', mul_transvection_apply_same, hv, mul_one, add_sub_cancel_right]
        · intro a b h
          rw [val_gl_transvection lt.ne, transvection, Matrix.add_apply, one_apply, single_apply_of_ne, add_zero]
          rintro ⟨rfl, rfl⟩
          exact absurd h (not_le.2 lt)
        · rw [val_gl_transvection lt.ne, val_gl_transvection lt.ne', transvection, transvection, transpose_add, transpose_one, transpose_single]
    _ = _ := by
        rw [lintegral_lintegral_swap ((hγ.comp ((me.comp measurable_snd).sub measurable_fst)).mul (hf.comp measurable_snd)).aemeasurable]
        refine lintegral_congr fun v => ?_
        have := lint_scal L (a := -1) (by simp) (f := fun t => γ (v.val (Fin.succ i) i.castSucc + t)) (by fun_prop)
        rw [lintegral_add_left_eq_self γ, h1, modulus_neg, modulus_one₂] at this
        simp only [neg_mul, one_mul, ← sub_eq_add_neg, inv_one] at this
        rw [lintegral_mul_const _ (by fun_prop), this, one_mul]
end uni

theorem uni (L : LF τ d Kp) : St_uni τ d n := ⟨uni.p1 L, uni.p2 L, uni.p3 L, uni.p4 L⟩
end GeneralLinearForms.KunzeStein
