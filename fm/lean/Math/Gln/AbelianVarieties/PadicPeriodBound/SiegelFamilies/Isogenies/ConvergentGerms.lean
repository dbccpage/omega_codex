import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Isogenies.ConvergentSeries
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaSeries.ChartDerivatives
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreDisc.TensorTransport

open MvPowerSeries Matrix Filter
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.W
variable {n p : ℕ} [Fact p.Prime] (io : ℂ →+* ℂ_[p]) {F G : Fn n} {u : (Fin n → ℂ) → Fin n → ℂ}

def T (F : Fn n) : PS n p := MvPowerSeries.map io (tc F)
theorem T_congr (h : F =ᶠ[nhds 0] G) : T io F = T io G := by rw [T, T, taylorSeries_congr₂ h]
theorem T_zero (F : Fn n) : coeff 0 (T io F) = io (F 0) := congrArg io (taylorCoeff_zero₄ F)
theorem T_C (c : ℂ) : T io (fun _ : Fin n → ℂ => c) = C (io c) := by rw [T, taylorSeries_const₃, map_C]
theorem T_X (i : Fin n) : T io (fun ξ => ξ i) = X i := by rw [T, taylorSeries_coord, map_X]
theorem T_mul (a : AnalyticAt ℂ F 0) (b : AnalyticAt ℂ G 0) : T io (fun ξ => F ξ * G ξ) = T io F * T io G := by
  rw [T, taylorSeries_mul₄ a b, map_mul]; rfl
theorem T_cm (c : ℂ) (b : AnalyticAt ℂ G 0) : T io (fun ξ => c * G ξ) = C (io c) * T io G := by
  rw [T_mul io analyticAt_const b, T_C]
theorem T_add (a : AnalyticAt ℂ F 0) (b : AnalyticAt ℂ G 0) : T io (fun ξ => F ξ + G ξ) = T io F + T io G := by
  rw [T, T, T, ← map_add]; exact congrArg _ (MvPowerSeries.ext fun d => coeff_taylorSeries_add a b d)
theorem taylorSeries_partialDeriv (a : AnalyticAt ℂ F 0) (ν) : T io (partialDerivAt ν F) = pderiv (R := ℂ_[p]) ν (T io F) := by
  ext d
  rw [coeff_pderiv_mvPowerSeries, T, T, coeff_map, coeff_map, coeff_taylorSeries_partialDeriv a, map_mul, mul_comm]; simp

def GermsWithSeriesIn (R : Subring (PS n p)) : Subring (Fn n) where
  carrier := {F | AnalyticAt ℂ F 0 ∧ T io F ∈ R}
  mul_mem' a b := ⟨a.1.mul b.1, by rw [show T io (_ * _) = _ from T_mul io a.1 b.1]; exact mul_mem a.2 b.2⟩
  add_mem' a b := ⟨a.1.add b.1, by rw [show T io (_ + _) = _ from T_add io a.1 b.1]; exact add_mem a.2 b.2⟩
  one_mem' := ⟨analyticAt_const, by rw [show T io 1 = _ from T_C io 1]; simp⟩
  zero_mem' := ⟨analyticAt_const, by rw [show T io 0 = _ from T_C io 0]; simp⟩
  neg_mem' {F} a := ⟨a.1.neg, by
    have := T_cm io (-1) a.1
    simp only [map_neg, map_one, neg_mul, one_mul] at this
    rw [show T io (-F) = _ from this]; exact neg_mem a.2⟩
def GermTaylorHom (R : Subring (PS n p)) : GermsWithSeriesIn io R →+* R where
  toFun F := ⟨T io F, F.2.2⟩
  map_one' := Subtype.ext ((T_C io 1).trans (by simp))
  map_zero' := Subtype.ext ((T_C io 0).trans (by simp))
  map_mul' a b := Subtype.ext (T_mul io a.2.1 b.2.1)
  map_add' a b := Subtype.ext (T_add io a.2.1 b.2.1)
variable {io} in
theorem of_congr {R} (a : F ∈ GermsWithSeriesIn io R) (h : F =ᶠ[nhds 0] G) : G ∈ GermsWithSeriesIn io R := ⟨a.1.congr h, T_congr io h ▸ a.2⟩
theorem T_sum {J : Type} (s : Finset J) (H : J → Fn n) (h : ∀ j, AnalyticAt ℂ (H j) 0) : T io (fun ξ => ∑ j ∈ s, H j ξ) = ∑ j ∈ s, T io (H j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using T_C io 0
  | insert a s k ih => simp only [Finset.sum_insert k]; rw [T_add io (h a) (Finset.analyticAt_fun_sum _ fun j _ => h j), ih]

theorem partialDeriv_comp_eq_sum {z} (a : DifferentiableAt ℂ F (u z)) (b : DifferentiableAt ℂ u z) (ν) :
    partialDerivAt ν (F ∘ u) z = ∑ i, partialDerivAt i F (u z) * partialDerivAt ν (fun ξ => u ξ i) z := by
  simp only [partialDerivAt, fderiv_comp z a b, fderiv_apply b, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  generalize fderiv ℂ u z _ = v
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp [mul_comm]

theorem chain (a : AnalyticAt ℂ F 0) (b : AnalyticAt ℂ u 0) (u0 : u 0 = 0) (ν) :
    pderiv (R := ℂ_[p]) ν (T io (F ∘ u)) = ∑ i, T io (partialDerivAt i F ∘ u) * pderiv (R := ℂ_[p]) ν (T io fun ξ => u ξ i) := by
  have c := analyticAt_pi_iff.1 b
  have d := fun i => (analyticAt_partialDeriv₂ a i).comp_of_eq b u0
  rw [← taylorSeries_partialDeriv io (a.comp_of_eq b u0), T_congr io (G := fun ξ => ∑ i, (partialDerivAt i F ∘ u) ξ * partialDerivAt ν (fun ξ => u ξ i) ξ),
    T_sum io _ _ fun i => (d i).fun_mul (analyticAt_partialDeriv₂ (c i) ν)]
  · exact Finset.sum_congr rfl fun i _ => by rw [← taylorSeries_partialDeriv io (c i)]; exact T_mul io (d i) (analyticAt_partialDeriv₂ (c i) ν)
  · filter_upwards [b.continuousAt.eventually (u0.symm ▸ a.eventually_analyticAt :), b.eventually_analyticAt] with ξ h k
    exact partialDeriv_comp_eq_sum h.differentiableAt k.differentiableAt ν

theorem analyticAt_const_smul_id (q : ℂ) (z) : AnalyticAt ℂ (fun ξ : Fin n → ℂ => q • ξ) z := by fun_prop
theorem tend {z} (b : AnalyticAt ℂ u 0) (u0 : u 0 = z) : Tendsto u (nhds 0) (nhds z) := u0 ▸ b.continuousAt.tendsto
theorem scale (q : ℂ) (d : Fin n →₀ ℕ) : ∀ F : Fn n, AnalyticAt ℂ F 0 → coeff d (T io (F ∘ (q • ·))) = io q ^ d.degree * coeff d (T io F) := by
  induction d using ind with
  | h0 => intro F _; rw [T_zero, T_zero]; simp
  | h e ν ih => ?_
  intro F a
  refine mul_right_cancel₀ (Nat.cast_ne_zero.2 (e ν).succ_ne_zero) ?_
  rw [mul_assoc, ← coeff_pderiv_mvPowerSeries, ← coeff_pderiv_mvPowerSeries, ← taylorSeries_partialDeriv io a, map_add, Finsupp.degree_single, pow_succ', mul_assoc, ← ih e le_rfl _ (analyticAt_partialDeriv₂ a ν),
    ← coeff_C_mul, ← T_cm io q ((analyticAt_partialDeriv₂ a ν).comp_of_eq (analyticAt_const_smul_id q 0) (smul_zero _)), ← taylorSeries_partialDeriv io (a.comp_of_eq (analyticAt_const_smul_id q 0) (smul_zero _))]
  refine congrArg _ (T_congr io ?_)
  filter_upwards [(tend (analyticAt_const_smul_id q 0) (smul_zero q)).eventually a.eventually_analyticAt] with ξ h
  have k : HasFDerivAt (fun ξ : Fin n → ℂ => q • ξ) _ ξ := (hasFDerivAt_id (𝕜 := ℂ) ξ).const_smul q
  rw [partialDerivAt, (HasFDerivAt.comp ξ h.differentiableAt.hasFDerivAt k).fderiv]
  simp [partialDerivAt]

theorem ev_zero (f : PS n p) : S.ev (0 : Fin n → ℂ_[p]) f = coeff 0 f := by
  rw [S.ev, tsum_eq_single 0 fun d hd => ?_]
  · simp [S.mo]
  · obtain ⟨k, hk⟩ := Finsupp.ne_iff.1 hd
    rw [S.mo, Finset.prod_eq_zero (Finset.mem_univ k) (zero_pow hk), smul_zero]

theorem ev_ev {F : Type} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] {ξ : Fin n → F} (hξ : ‖ξ‖ < 1) {β : Fin n → S.BoundedPowerSeries F n} (hβ : ‖β‖ < 1)
    {f : MvPowerSeries (Fin n) F} (h : HasPolynomialGrowthCoeff f) : S.ev ξ (S.ev β f).1 = S.ev (fun i => S.ev ξ (β i).1) f := by
  have := S.ev_map (S.evB (F := F) hξ) (S.continuous_boundedSeriesEval (F := F) hξ) hβ h
  rwa [S.evB_apply] at this

theorem subst (b : AnalyticAt ℂ u 0) (u0 : u 0 = 0) (β : Fin n → S.BoundedPowerSeries ℂ_[p] n) (e : ∀ i, (β i).1 = T io fun ξ => u ξ i) (hβ : ‖β‖ < 1)
    (d : Fin n →₀ ℕ) : ∀ F : Fn n, AnalyticAt ℂ F 0 → HasPolynomialGrowthCoeff (T io F) → coeff d (S.ev β (T io F)).1 = coeff d (T io (F ∘ u)) := by
  classical
  induction d using ind with
  | h0 =>
    intro F _ h
    have z : ‖(0 : Fin n → ℂ_[p])‖ < 1 := by simp
    have : (fun i => S.ev (0 : Fin n → ℂ_[p]) (β i).1) = 0 := funext fun i => (ev_zero _).trans (by rw [e, T_zero, u0]; exact map_zero io)
    rw [← ev_zero, ev_ev z hβ h, this, ev_zero, T_zero, T_zero, Function.comp, u0]
  | h x ν ih => ?_
  intro F a h
  refine mul_right_cancel₀ (Nat.cast_ne_zero.2 (x ν).succ_ne_zero) ?_
  rw [← coeff_pderiv_mvPowerSeries, ← coeff_pderiv_mvPowerSeries, ← S.coe_boundedSeriesPartialDeriv, S.ev_chain (F := ℂ_[p]) (S.boundedSeriesPartialDeriv ν) (S.continuous_boundedSeriesPartialDeriv ν) hβ h, chain io a b u0, AddSubmonoidClass.coe_finset_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MulMemClass.coe_mul, S.coe_boundedSeriesPartialDeriv, e, coeff_mul, coeff_mul, ← taylorSeries_partialDeriv io a]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hy
  rw [ih y.1 (by rw [← hy, map_add]; omega) _ (analyticAt_partialDeriv₂ a i) (taylorSeries_partialDeriv io a i ▸ S.hasPolynomialGrowthCoeff_pderiv h i)]

theorem small (c : ℝ) : ∀ᶠ k : ℕ in atTop, ‖io (p ^ k)‖ * c ≤ 1 := by
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (p1 (p := p)))).mul_const c
  simp only [map_pow, map_natCast, norm_pow, p_norm]
  exact this.eventually_le_const (by simp)
theorem pk0 (k : ℕ) : io (p ^ k) ≠ 0 := (map_ne_zero io).2 (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))

theorem T_inv {m : ℕ} {M : (Fin n → ℂ) → Mat ℂ m} (h : ∀ i j, AnalyticAt ℂ (fun τ => M τ i j) 0) (h0 : (M 0).det ≠ 0) :
    (of fun i j => T io fun τ => (M τ)⁻¹ i j) * (of fun i j => T io fun τ => M τ i j) = 1 := by
  ext i j : 2
  simp only [mul_apply, of_apply, ← T_mul io (D.analyticAt_matrix_inv_apply h h0 _ _) (h _ _)]
  rw [← T_sum io _ _ fun k => (D.analyticAt_matrix_inv_apply h h0 _ _).fun_mul (h _ _), T_congr io (G := fun _ => (1 : Mat ℂ m) i j), T_C]
  · by_cases h : i = j <;> simp [h, one_apply]
  · filter_upwards [(D.analyticAt_matrix_det₄ h).continuousAt.eventually_ne h0] with ξ k
    exact congr_fun₂ (nonsing_inv_mul _ k.isUnit) i j

variable {io}
theorem mem_eq {R : Type} [Ring R] {A : Subring R} {a b} (h : b ∈ A) (e : a = b) : a ∈ A := e ▸ h
theorem eventually_coeff_bound_of_convergent {f} (h : f ∈ Cv n p) : ∀ᶠ c in atTop, Bd c 1 f := h
theorem const_mem_convergentGerms (c : ℂ) : (fun _ => c) ∈ GermsWithSeriesIn io (Cv n p) := ⟨analyticAt_const, by rw [T_C]; exact C_mem_convergentSeries _⟩
theorem inv_entry_mem_convergent_germs {m : ℕ} {M : (Fin n → ℂ) → Mat ℂ m} (h : ∀ i j, (fun τ => M τ i j) ∈ GermsWithSeriesIn io (Cv n p)) (h0 : (M 0).det ≠ 0) (i j) :
    (fun τ => (M τ)⁻¹ i j) ∈ GermsWithSeriesIn io (Cv n p) := by
  obtain ⟨c, c1, a, b⟩ := ((eventually_ge_atTop 1).and ((eventually_all.2 fun i => eventually_all.2 fun j => eventually_coeff_bound_of_convergent (h i j).2).and
    (eventually_all.2 fun i => eventually_all.2 fun j => eventually_ge_atTop ‖coeff 0 (T io fun τ => (M τ)⁻¹ i j)‖))).exists
  obtain ⟨k, hk⟩ := (small io c).exists
  have c0 : 0 ≤ c := by linarith
  have q : Bd c 0 (C (io (p ^ k)) : PS n p) := by simpa using (bd_C (n := n) (a := 1) (k := 1) c1 (by simpa)).cm c0 hk
  refine ⟨D.analyticAt_matrix_inv_apply (fun i j => (h i j).1) h0 i j, convergent_of_C_mul_convergent (pk0 io k) (core {f | Bd c 0 f} (pk0 io k) _ _ (T_inv io (fun i j => (h i j).1) h0) _ rfl
    (fun f h => by simpa using h 0) (fun i j => ?_) q (fun i j => (a i j).cm c0 hk) (fun ν f h => Subring.subset_closure (.inl ?_))
    (Subring.subset_closure (.inr ⟨i, j, rfl⟩)))⟩
  · rw [norm_mul]; exact (mul_le_mul_of_nonneg_left (b i j) (norm_nonneg _)).trans hk
  · rw [pow_three, mul_assoc, mul_assoc]; exact q.mul (q.mul ((Bd.pd h ν).cm c0 hk) c0) c0

theorem mem_convergentGerms_of_jacobian_ne_zero {G : Fin n → Fn n} (b : AnalyticAt ℂ u 0) (u0 : u 0 = 0) (h : ∀ e, G e ∈ GermsWithSeriesIn io (Cv n p)) (h' : ∀ e, G e ∘ u ∈ GermsWithSeriesIn io (Cv n p))
    (h0 : (of fun e i => partialDerivAt i (G e) 0).det ≠ 0) (i) : (fun ξ => u ξ i) ∈ GermsWithSeriesIn io (Cv n p) := by
  let M : (Fin n → ℂ) → Mat ℂ n := fun ξ => of fun e i => partialDerivAt i (G e) (u ξ)
  have an : ∀ e i, AnalyticAt ℂ (fun τ => M τ e i) 0 := fun e i => (analyticAt_partialDeriv₂ (h e).1 i).comp_of_eq b u0
  have UW := T_inv io an (by simpa only [M, u0] using h0)
  obtain ⟨c, c1, ⟨a, a'⟩, b'⟩ := ((eventually_ge_atTop 1).and (((eventually_all.2 fun e => eventually_all.2 fun j => eventually_coeff_bound_of_convergent (pderiv_mem_convergentSeries (h e).2 j)).and
    (eventually_all.2 fun e => eventually_all.2 fun j => eventually_coeff_bound_of_convergent (pderiv_mem_convergentSeries (h' e).2 j))).and
    (eventually_all.2 fun i => eventually_all.2 fun j => eventually_ge_atTop ‖coeff 0 (T io fun τ => (M τ)⁻¹ i j)‖))).exists
  obtain ⟨k, hk⟩ := (small io c).exists
  have c0 : 0 ≤ c := by linarith
  have q : Bd c 0 (C (io (p ^ k)) : PS n p) := by simpa using (bd_C (n := n) (a := 1) (k := 1) c1 (by simpa)).cm c0 hk
  let S : Set (PS n p) := {f | Bd c 0 f ∨ ∃ F, AnalyticAt ℂ F 0 ∧ Bd c 0 (T io F) ∧ f = T io (F ∘ u)}
  have m : ∀ F i, AnalyticAt ℂ F 0 → Bd c 1 (pderiv (R := ℂ_[p]) i (T io F)) → C (io (p ^ k)) * T io (partialDerivAt i F ∘ u) ∈ S := fun F i a l =>
    .inr ⟨fun ξ => p ^ k * partialDerivAt i F ξ, analyticAt_const.mul (analyticAt_partialDeriv₂ a i), by
      rw [T_cm io _ (analyticAt_partialDeriv₂ a i), taylorSeries_partialDeriv io a]; exact l.cm c0 hk, (T_cm io _ ((analyticAt_partialDeriv₂ a i).comp_of_eq b u0)).symm⟩
  refine ⟨analyticAt_pi_iff.1 b i, core S (pk0 io k) _ _ UW _ rfl ?_ (fun i j => ?_) (.inl q) (fun e j => m _ j (h e).1 (a e j)) ?_
    (Subring.subset_closure (.inl (.inr ⟨fun ξ => ξ i, analyticAt_pi_iff.1 analyticAt_id i, fun d => ?_, rfl⟩)))⟩
  · rintro f (h | ⟨F, -, h, rfl⟩)
    · simpa using h 0
    · simpa [T_zero, u0, -coeff_zero_eq_constantCoeff] using h 0
  · rw [norm_mul]; exact (mul_le_mul_of_nonneg_left (b' i j) (norm_nonneg _)).trans hk
  · rintro ν f (h | ⟨F, a, l, rfl⟩)
    · refine Subring.subset_closure (.inl (.inl ?_))
      rw [pow_three, mul_assoc, mul_assoc]; exact q.mul (q.mul ((Bd.pd h ν).cm c0 hk) c0) c0
    rw [chain io a b u0, Finset.mul_sum]
    refine sum_mem fun i _ => ?_
    have V := congrFun (congrArg (· *ᵥ fun i => pderiv (R := ℂ_[p]) ν (T io fun ξ => u ξ i)) UW) i
    simp only [← mulVec_mulVec, one_mulVec] at V
    rw [← V, mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum]
    refine sum_mem fun e _ => ?_
    refine mem_eq (mul_mem (Subring.subset_closure (.inl (m F i a (l.pd i)))) (mul_mem (Subring.subset_closure (.inr ⟨i, e, rfl⟩))
      (Subring.subset_closure (.inl (.inl ((a' e ν).cm c0 hk)))))) ?_
    rw [chain io (h e).1 b u0]
    change _ * (_ * (_ * ∑ i, T io (partialDerivAt i (G e) ∘ u) * _)) = _
    ring
  · rw [T_X]; exact (X_mem_integralSeries₂ i d).trans (one_le_pow₀ c1)

end MumfordTateTateForms.LG.LevelRing.W
