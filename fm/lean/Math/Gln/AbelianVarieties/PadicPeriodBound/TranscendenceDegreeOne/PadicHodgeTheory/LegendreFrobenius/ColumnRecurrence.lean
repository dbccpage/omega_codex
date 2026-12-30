import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.LegendreFamily.IsogeniesTransportFrobenius

open Complex Matrix MvPowerSeries
noncomputable section
namespace MumfordTateTateForms.LG.Sd
open Raw
section
variable {F : Type} [Field F] [CharZero F] {y : F}
def Rec (y : F) (u w u' w' : ℕ → F) : Prop := u' 0 = 0 ∧ w' 0 = 0 ∧ ∀ m, u' (m + 1) = u m ∧ w' (m + 1) = w m ∧
  2 * y * (y - 1) * ((m + 1) * u (m + 1)) = -y * u m - w m - u' m - 2 * (2 * y - 1) * (m * u m) - 2 * ((m - 1) * u' m) ∧
  2 * y * (y - 1) * ((m + 1) * w (m + 1)) = y * u m + y * w m + u' m + w' m - 2 * (2 * y - 1) * (m * w m) - 2 * ((m - 1) * w' m)
theorem recurrence_denominator_ne_zero (h0 : y ≠ 0) (h1 : y ≠ 1) (m : ℕ) : (2 * y * (y - 1) * (m + 1) : F) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h0) (sub_ne_zero.2 h1)) (Nat.cast_add_one_ne_zero m)
omit [CharZero F] in
theorem transport_coeff_succ (m : ℕ) (a b : Fin 2) : (cf y (m + 1)).2 a b = (2 * y * (y - 1) * (m + 1) : F)⁻¹ * (![-y * (cf y m).2 0 b - (cf y m).2 1 b - (cf y m).1 0 b,
    y * (cf y m).2 0 b + y * (cf y m).2 1 b + (cf y m).1 0 b + (cf y m).1 1 b] a - 2 * (2 * y - 1) * (m * (cf y m).2 a b) - 2 * ((m - 1) * (cf y m).1 a b)) := by
  rw [cf]; generalize cf y m = c
  have s : ∀ f : Fin (1 + 1) → F, ∑ i, f i = f 0 + f 1 := fun f => Fin.sum_univ_two f
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, s, smul_eq_mul]
  congr 1
  fin_cases a <;> simp <;> ring
theorem transport_coeff_recurrence (h0 : y ≠ 0) (h1 : y ≠ 1) (b : Fin 2) :
    Rec y (fun m => (cf y m).2 0 b) (fun m => (cf y m).2 1 b) (fun m => (cf y m).1 0 b) fun m => (cf y m).1 1 b := by
  refine ⟨rfl, rfl, fun m => ⟨rfl, rfl, ?_⟩⟩
  beta_reduce
  rw [transport_coeff_succ, transport_coeff_succ, ← mul_assoc, ← mul_assoc _ (m + 1 : F), mul_inv_cancel_left₀ (recurrence_denominator_ne_zero h0 h1 m), mul_inv_cancel_left₀ (recurrence_denominator_ne_zero h0 h1 m)]
  exact ⟨rfl, rfl⟩
theorem Rec.eq {u w u' w' : ℕ → F} (r : Rec y u w u' w') (h0 : y ≠ 0) (h1 : y ≠ 1) (m : ℕ) :
    (u m = (cf y m).2 0 0 * u 0 + (cf y m).2 0 1 * w 0 ∧ w m = (cf y m).2 1 0 * u 0 + (cf y m).2 1 1 * w 0) ∧
    u' m = (cf y m).1 0 0 * u 0 + (cf y m).1 0 1 * w 0 ∧ w' m = (cf y m).1 1 0 * u 0 + (cf y m).1 1 1 * w 0 := by
  induction m with
  | zero => simp [cf, r.1, r.2.1]
  | succ m ih =>
    obtain ⟨a, b, c, d⟩ := r.2.2 m
    obtain ⟨-, -, c0, d0⟩ := (transport_coeff_recurrence h0 h1 0).2.2 m
    obtain ⟨-, -, c1, d1⟩ := (transport_coeff_recurrence h0 h1 1).2.2 m
    refine ⟨?_, a.trans ih.1.1, b.trans ih.1.2⟩
    rw [ih.2.1, ih.1.1, ih.1.2] at c d
    rw [ih.2.2] at d
    exact ⟨mul_left_cancel₀ (recurrence_denominator_ne_zero h0 h1 m) (by linear_combination c - u 0 * c0 - w 0 * c1),
      mul_left_cancel₀ (recurrence_denominator_ne_zero h0 h1 m) (by linear_combination d - u 0 * d0 - w 0 * d1)⟩
theorem rec_red {A B : ℕ → F} (hB : ∀ m, B (m + 1) = A m)
    (R : ∀ m : ℕ, (2 * m + 1) * (y * (y - 1)) * A (m + 1) + 2 * m * (2 * y - 1) * A m + (2 * m - 1) * B m = 0) :
    ∃ u' w', Rec y (fun m => legendreDiscConstant F m * A m) (fun m => -(legendreDiscConstant F m * (B m + y * A m))) u' w' := by
  refine ⟨fun m => m.casesOn 0 fun m => legendreDiscConstant F m * A m, fun m => m.casesOn 0 fun m => -(legendreDiscConstant F m * (B m + y * A m)), rfl, rfl, fun m => ⟨rfl, rfl, ?_⟩⟩
  have e2 := centralCoeff_succ (F := F) m
  have r := R m
  cases m with
  | zero =>
    simp only [hB, Nat.rec_zero]; push_cast at *
    exact ⟨by linear_combination y * (y - 1) * A 1 * e2 + legendreDiscConstant F 0 * r, by linear_combination -y * (y - 1) * (A 0 + y * A 1) * e2 - y * legendreDiscConstant F 0 * r⟩
  | succ k =>
    have e1 := centralCoeff_succ (F := F) k
    have r' := R k
    simp only [hB] at r ⊢; push_cast at *
    exact ⟨by linear_combination y * (y - 1) * A (k + 1 + 1) * e2 + legendreDiscConstant F (k + 1) * r - A k * e1,
      by linear_combination -y * (y - 1) * (A (k + 1) + y * A (k + 1 + 1)) * e2 - y * legendreDiscConstant F (k + 1) * r - legendreDiscConstant F k * r' +
        (-y * (y - 1) * A (k + 1) + (1 - y) * A k) * e1⟩

abbrev S1 (F : Type) := MvPowerSeries (Fin 1) F
abbrev kf (f : S1 F) (m : ℕ) : F := coeff (Finsupp.single 0 m) f
def Ode (y : F) (u w : S1 F) : Prop := 2 * (C y + X 0) * (C y + X 0 - 1) * pderiv (R := F) 0 u = -(C y + X 0) * u - w ∧
  2 * (C y + X 0) * (C y + X 0 - 1) * pderiv (R := F) 0 w = (C y + X 0) * u + (C y + X 0) * w
omit [CharZero F] in
theorem kf_ext {f g : S1 F} : f = g ↔ ∀ m, kf f m = kf g m :=
  ⟨fun h _ => h ▸ rfl, fun h => MvPowerSeries.ext fun d => by rw [Finsupp.unique_single d]; exact h _⟩
omit [CharZero F] in
theorem kf_X (f : S1 F) (m : ℕ) : kf (X 0 * f) (m + 1) = kf f m := by
  rw [kf, add_comm, Finsupp.single_add, X_def, coeff_add_monomial_mul, one_mul]
omit [CharZero F] in
theorem kf_d (f : S1 F) (m : ℕ) : kf (pderiv (R := F) 0 f) m = (m + 1) * kf f (m + 1) := by
  rw [kf, kf, coeff_pderiv, Finsupp.single_add]; simp [mul_comm]
omit [CharZero F] in
theorem ode_iff_coeff_recurrence {u w : S1 F} : Ode y u w ↔ Rec y (kf u) (kf w) (kf (X 0 * u)) (kf (X 0 * w)) := by
  have d1 : ∀ (f : S1 F) (m : ℕ), kf (X 0 * pderiv (R := F) 0 f) m = m * kf f m := fun f m => by
    cases m; · simp [kf]
    · rw [kf_X, kf_d]; push_cast; rfl
  have d2 : ∀ (f : S1 F) (m : ℕ), kf (X 0 * (X 0 * pderiv (R := F) 0 f)) m = ((m : F) - 1) * kf (X 0 * f) m := fun f m => by
    cases m; · simp [kf]
    · rw [kf_X, kf_X, d1]; push_cast; ring
  have e : Ode y u w ↔ (C (2 * y * (y - 1)) * pderiv (R := F) 0 u = C (-y) * u - w - X 0 * u - C (2 * (2 * y - 1)) * (X 0 * pderiv (R := F) 0 u) -
      C 2 * (X 0 * (X 0 * pderiv (R := F) 0 u))) ∧ C (2 * y * (y - 1)) * pderiv (R := F) 0 w = C y * u + C y * w + X 0 * u + X 0 * w -
      C (2 * (2 * y - 1)) * (X 0 * pderiv (R := F) 0 w) - C 2 * (X 0 * (X 0 * pderiv (R := F) 0 w)) := by
    simp only [Ode, map_mul, map_sub, map_ofNat, map_one, map_neg]
    exact and_congr ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩ ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  rw [e, kf_ext, kf_ext, ← forall_and]
  simp only [map_add, map_sub, coeff_C_mul, kf_d, d1, d2]
  exact ⟨fun h => ⟨by simp [kf], by simp [kf], fun m => ⟨kf_X _ _, kf_X _ _, h m⟩⟩, fun h m => (h.2.2 m).2.2⟩
def cS (y : F) (a b : Fin 2) : S1 F := fun d => (cf y (d 0)).2 a b
omit [CharZero F] in
theorem coeff_columnSeries (a b m) : kf (cS y a b) m = (cf y m).2 a b := by
  show (cf y (Finsupp.single (0 : Fin 1) m 0)).2 a b = _
  rw [Finsupp.single_eq_same]
theorem columnSeries_det_eq_one (h0 : y ≠ 0) (h1 : y ≠ 1) : cS y 0 0 * cS y 1 1 = C 1 + cS y 0 1 * cS y 1 0 := by
  have x : ∀ a b, kf (X 0 * cS y a b) = fun m => (cf y m).1 a b := fun a b => funext fun m => by
    cases m; · simp [kf, cf]
    · rw [kf_X, coeff_columnSeries]; rfl
  have o : ∀ b, Ode y (cS y 0 b) (cS y 1 b) := fun b => by
    rw [ode_iff_coeff_recurrence, x, x, funext (coeff_columnSeries 0 b), funext (coeff_columnSeries 1 b)]; exact transport_coeff_recurrence h0 h1 b
  have n : (2 * (C y + X 0) * (C y + X 0 - 1) : S1 F) ≠ 0 := fun h => by
    have := congrArg constantCoeff h
    simp only [map_mul, map_add, map_sub, map_ofNat, map_one, map_zero, constantCoeff_C, constantCoeff_X, add_zero] at this
    exact recurrence_denominator_ne_zero h0 h1 0 (by simpa using this)
  have d : pderiv (R := F) 0 (cS y 0 0 * cS y 1 1 - cS y 0 1 * cS y 1 0) = 0 := (mul_eq_zero.1 (by
    simp only [map_sub, Derivation.leibniz, smul_eq_mul]
    linear_combination cS y 1 1 * (o 0).1 + cS y 0 0 * (o 1).2 - cS y 1 0 * (o 1).1 - cS y 0 1 * (o 0).2)).resolve_left n
  rw [← sub_eq_iff_eq_add, kf_ext]
  intro m
  cases m with
  | zero =>
    have z : ∀ a b, constantCoeff (cS y a b) = (1 : M2 F) a b := fun _ _ => rfl
    simp [kf, z]
  | succ m =>
    have := kf_d (cS y 0 0 * cS y 1 1 - cS y 0 1 * cS y 1 0) m
    rw [d, kf, map_zero] at this
    rw [(mul_eq_zero.1 this.symm).resolve_left (Nat.cast_add_one_ne_zero m), kf, coeff_C, if_neg (by simp)]
omit [CharZero F] in
theorem transport_coeff_map {G : Type} [Field G] (j : F →+* G) (m : ℕ) : (cf (j y) m).1 = (cf y m).1.map j ∧ (cf (j y) m).2 = (cf y m).2.map j := by
  induction m with
  | zero => simp [cf]
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    ext a b
    rw [map_apply, transport_coeff_succ, transport_coeff_succ, ih.1, ih.2]
    generalize cf y m = c
    fin_cases a <;> simp [map_ofNat]
end

theorem fam3 : Φ₃.Fam 3 := sigma_fibre _ 3 Nat.prime_three (by decide) (thetaFamily_raw_moving (by norm_num))
theorem leg_ser {l : ℕ} {Φ : Raw BaseSubfield₂ 1 1} {z' z : Pt} (L : Leg l Φ z') (hz : z ∈ Φ.T) {t : ℂ} (ht : Φ.y z 0 = t) (ne : t ≠ 0 ∧ t ≠ 1) (m : ℕ) (i j : Fin 2) :
    coeff (Finsupp.single 0 m) (Φ.ser z fun y => (Φ.per y * (Φ.per z)⁻¹) i j) = (cf t m).2 i j := by
  have f := L.fam
  let P := fun i j : Fin 2 => (⟨_, f.mem_analyticSubring_of_analyticAt hz (f.an.2.1 i j z hz)⟩ : Φ.AnalyticSubring z)
  let y : Φ.AnalyticSubring z := ⟨_, f.mem_analyticSubring_of_analyticAt hz (analyticAt_pi_iff.1 (f.chart.1 z hz) 0)⟩
  have hy : Φ.serHom z y = C t + X 0 := ht ▸ f.ser_y hz 0
  have ode : ∀ i j, 2 * (C t + X 0) * (C t + X 0 - 1) * pderiv (R := ℂ) 0 (Φ.serHom z (P i j)) =
      Φ.serHom z (![-y * P 0 j - P 1 j, y * P 0 j + y * P 1 j] i) := fun i j => by
    have : Φ.serHom z (2 * y * (y - 1)) = 2 * (C t + X 0) * (C t + X 0 - 1) := by simp only [map_mul, map_sub, map_ofNat, map_one, hy]
    rw [← this]
    refine (congrArg _ (taylorSeries_partialDeriv_eq_pderiv (P i j).2 0)).symm.trans ((taylorSeries_mul₄ (2 * y * (y - 1)).2 (analyticAt_partialDeriv₂ (P i j).2 0)).symm.trans (taylorSeries_congr₂ ?_))
    filter_upwards [f.sec_mem hz, f.iteratedPartialDeriv_section hz (f.an.2.1 i j) 0] with ξ hτ e
    refine (congrArg _ e).trans ((L.conn _ hτ i j).trans ?_)
    fin_cases i <;> simp [Matrix.mul_apply, P, y, sub_eq_add_neg]
  set J := fun i j : Fin 2 => Φ.ser z fun y => (Φ.per y * (Φ.per z)⁻¹) i j
  have hJ : ∀ i j, J i j = Φ.serHom z (P i 0) * C ((Φ.per z)⁻¹ 0 j) + Φ.serHom z (P i 1) * C ((Φ.per z)⁻¹ 1 j) := fun i j => by
    have k : ∀ c, Φ.serHom z ⟨fun _ => c, analyticAt_const⟩ = C c := ser_const
    rw [← k, ← k, ← map_mul, ← map_mul, ← map_add]
    exact congrArg (Φ.ser z) (funext fun y => Matrix.mul_apply.trans (Fin.sum_univ_two _))
  have od : Ode t (J 0 j) (J 1 j) := by
    have a := ode 0 0; have b := ode 0 1; have c := ode 1 0; have d := ode 1 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, map_add, map_mul, map_neg, hy] at a b c d
    simp only [Ode, hJ, map_add, Derivation.leibniz, pderiv_C, smul_eq_mul]
    exact ⟨by linear_combination C ((Φ.per z)⁻¹ 0 j) * a + C ((Φ.per z)⁻¹ 1 j) * b,
      by linear_combination C ((Φ.per z)⁻¹ 0 j) * c + C ((Φ.per z)⁻¹ 1 j) * d⟩
  have z0 : ∀ i, kf (J i j) 0 = if i = j then 1 else 0 := fun i => by
    rw [kf, Finsupp.single_zero]
    refine (taylorCoeff_zero₄ _).trans ?_
    rw [Function.comp, (f.chart.2 z hz).2.1, mul_nonsing_inv _ (f.per_unit hz)]
    exact one_apply
  have := ((ode_iff_coeff_recurrence.1 od).eq ne.1 ne.2 m).1
  rw [z0, z0] at this
  change kf (J i j) m = _
  clear_value J
  clear * - this
  fin_cases i <;> [refine this.1.trans ?_; refine this.2.trans ?_] <;> fin_cases j <;> simp
theorem transport_series_properties : SeriesStatement := fun _ hz => leg_ser (th_leg fam3) hz rfl (th_sig hz).ne

theorem matrix_entries_spec {p : ℕ} [Fact p.Prime] (y x : ℂ_[p]) (a b) : sm (fun _ : Fin 1 => x - y) (cS y a b) = TransportMatrix₃ y x a b := by
  rw [sm, ← (⟨Finsupp.single 0, fun d => d 0, fun _ => by simp, fun d => (Finsupp.unique_single d).symm⟩ : ℕ ≃ (Fin 1 →₀ ℕ)).tsum_eq]
  refine tsum_congr fun m => ?_
  simp only [Equiv.coe_fn_mk, coeff_columnSeries]
  simp
theorem transport_values_of_transport_properties (hJ : TransportMatrixLemma) : ValStmt := fun p _ j z hz p2 gd => by
  have f := fam3
  have cs : ∀ a b, (Φ₃.ser z fun y => (Φ₃.per y * (Φ₃.per z)⁻¹) a b).map j = cS (tj j z) a b := fun a b => kf_ext.2 fun m => by
    rw [coeff_columnSeries, kf, coeff_map, transport_series_properties z hz, tj, (transport_coeff_map j m).2]; rfl
  have sl : Φ₃.Slow j 8 z := fun d a b => by
    rw [← coeff_map, cs, Finsupp.unique_single d, Finsupp.degree_single]
    exact (congrArg _ (coeff_columnSeries a b _)).trans_le ((hJ p _ p2 gd).1 _ a b).1
  refine ⟨sl, fun x nr => ?_⟩
  have vJ : ∀ a b, Φ₃.val j z x (fun y => (Φ₃.per y * (Φ₃.per z)⁻¹) a b) = TransportMatrix₃ (tj j z) (x 0) a b := fun a b => by
    rw [val_eq, cs, ← matrix_entries_spec]
    exact congrArg (sm · _) (funext fun i => by rw [Subsingleton.elim i 0]; rfl)
  refine ⟨fun a b => ?_, fun k c => funext fun s => ?_⟩
  · let F : Φ₃.SlowGrowthSubring j z := ∑ s, ⟨_, f.period_frame_mem_admissible hz sl a s⟩ * ⟨_, const_mem_admissible (Φ₃.per z s b)⟩
    have : (Φ₃.per · a b) = F := funext fun y => by
      rw [← Matrix.nonsing_inv_mul_cancel_right _ (Φ₃.per y) (f.per_unit hz), Matrix.mul_apply]
      simp only [F, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, Finset.sum_apply, Pi.mul_apply]
    rw [this, Matrix.mul_apply]
    refine ⟨F.2, (map_sum (valHom nr) _ _).trans (Finset.sum_congr rfl fun s _ => ?_)⟩
    rw [map_mul, ← vJ]
    exact congrArg _ (val_const _)
  · rw [(f.value_deRham_eq_tensorPower hz sl nr c s).2]
    simp only [vJ]; rfl

variable {p : ℕ} [hp : Fact p.Prime] {y x : ℂ_[p]}
theorem Gd.ne (g : Gd y) : y ≠ 0 ∧ y ≠ 1 := ⟨fun h => by simpa [h] using g.1, fun h => by simpa [h] using g.2⟩
theorem transportMatrix_self : TransportMatrix₃ y y = 1 := by
  ext a b
  rw [TransportMatrix₃, tsum_eq_single 0 fun i h => by simp [h]]
  simp [cf]
theorem det_transport_matrix (g : Gd y) (bd : ∀ i a b, ‖(cf y i).2 a b‖ ≤ (i + 2) ^ 8) (h : ‖x - y‖ < 1) : (TransportMatrix₃ y x).det = 1 := by
  have G : ∀ a b, HasPolynomialGrowthCoeff (cS y a b) := fun a b => ⟨1, 8, fun d => by
    rw [Finsupp.unique_single d, Finsupp.degree_single, one_mul]
    exact (congrArg _ (coeff_columnSeries a b _)).trans_le (bd _ a b)⟩
  have := congrArg (sm fun _ : Fin 1 => x - y) (columnSeries_det_eq_one g.ne.1 g.ne.2)
  rw [sm_add (fun _ => h) (hasPolynomialGrowthCoeff_C _) (hasPolynomialGrowthCoeff_mul (G _ _) (G _ _)), sm_mul (fun _ => h) (G _ _) (G _ _), sm_mul (fun _ => h) (G _ _) (G _ _), sm_const₂] at this
  simp only [matrix_entries_spec] at this
  exact (det_fin_two _).trans (sub_eq_iff_eq_add.2 this)
theorem nrm_two (p2 : p ≠ 2) : ‖(2 : ℂ_[p])‖ = 1 := by
  have n2 : ‖(2 : ℚ_[p])‖ = 1 := by
    simpa using Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hp.out Nat.prime_two).2 p2)
  rw [← n2, ← norm_algebraMap' ℂ_[p] (2 : ℚ_[p]), map_ofNat]
theorem norm_factorial_mul_transport_coeff_le_one (p2 : p ≠ 2) (g : Gd y) (i : ℕ) (a b : Fin 2) : ‖(i.factorial : ℂ_[p]) * (cf y i).2 a b‖ ≤ 1 := by
  let R : Subring ℂ_[p] :=
    { carrier := {x | ‖x‖ ≤ 1}
      mul_mem' := fun a b => (norm_mul _ _).trans_le (mul_le_one₀ a (norm_nonneg _) b)
      add_mem' := fun a b => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
      neg_mem' := fun a => (norm_neg _).trans_le a
      one_mem' := norm_one.le
      zero_mem' := norm_zero.trans_le zero_le_one }
  have n : ‖2 * y * (y - 1)‖ = 1 := by rw [norm_mul, norm_mul, nrm_two p2, g.1, g.2]; norm_num
  suffices ∀ a : Fin 2, (i.factorial : ℂ_[p]) * (cf y i).2 a b ∈ R ∧ (i.factorial : ℂ_[p]) * (cf y i).1 a b ∈ R from (this a).1
  induction i with
  | zero => intro a; refine ⟨?_, by simp [cf]⟩; simp only [cf, one_apply]; split_ifs <;> simp
  | succ i ih =>
    intro a
    rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc, mul_assoc]
    refine ⟨?_, R.mul_mem (natCast_mem R _) (ih a).1⟩
    obtain ⟨-, -, c, d⟩ := (transport_coeff_recurrence g.ne.1 g.ne.2 b).2.2 i
    beta_reduce at c d
    let Y : R := ⟨y, g.1.le⟩
    let u : Fin 2 → R := fun a => ⟨_, (ih a).1⟩
    let v : Fin 2 → R := fun a => ⟨_, (ih a).2⟩
    change ‖_‖ ≤ 1
    rw [← one_mul ‖_‖, ← n, ← norm_mul, n]
    revert a
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · refine le_of_eq_of_le (congrArg _ ?_) (-Y * u 0 - u 1 - v 0 - (Y + Y - 1 + (Y + Y - 1)) * (i * u 0) - ((i - 1 + (i - 1)) * v 0)).2
      simp only [Y, u, v]; push_cast
      linear_combination (exp := 1) (i.factorial : ℂ_[p]) * c
    · refine le_of_eq_of_le (congrArg _ ?_) (Y * u 0 + Y * u 1 + v 0 + v 1 - (Y + Y - 1 + (Y + Y - 1)) * (i * u 1) - ((i - 1 + (i - 1)) * v 1)).2
      simp only [Y, u, v]; push_cast
      linear_combination (exp := 1) (i.factorial : ℂ_[p]) * d

end MumfordTateTateForms.LG.Sd
