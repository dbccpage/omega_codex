import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquetRankinSelberg.TruncatedTestFunctions

open Matrix MeasureTheory Filter
open scoped Classical Topology

noncomputable section
namespace WeightedShifting.IndependentRowsCuts
variable {F : Type} [NormedField F] {m : ℕ}

def top (r : Fin (m + 1) → F) : Mx (m + 1) F := Fin.cons r (Fin.tail one)

theorem top_mul (r : Fin (m + 1) → F) (g : Mx (m + 1) F) : mul (top r) g = Fin.cons ((of g)ᵀ *ᵥ r) (Fin.tail g) := by
  ext i k
  cases i using Fin.cases with
  | zero => simp [mul_apply, top, mulVec, dotProduct, mul_comm]
  | succ i => simp [mul_apply, top, Fin.tail, one_apply]
theorem norm_cons_sub {X : Type} [NormedAddCommGroup X] (a b : X) (x y : Fin m → X) {r : ℝ} (h : ‖a - b‖ ≤ r) (h' : ‖x - y‖ ≤ r) :
    ‖(Fin.cons a x - Fin.cons b y : Fin (m + 1) → X)‖ ≤ r :=
  (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h)).2 fun i => by
    cases i using Fin.cases with
    | zero => simpa using h
    | succ i => simpa using (norm_le_pi_norm (x - y) i).trans h'
theorem first_eq (a : F) : firstCol (m + 1) ![a] = top (Fin.cons a 0) := by
  ext i k
  cases i using Fin.cases <;> cases k using Fin.cases <;> simp [firstCol, top, Fin.tail, one_apply, (Fin.succ_ne_zero _).symm]
theorem elem_eq (b : F) : elem (m + 2) 0 1 b = top (Fin.cons 1 (Fin.cons b 0)) := by
  ext i k
  cases i using Fin.cases <;> cases k using Fin.cases
  case zero.succ k => cases k using Fin.cases <;> simp [elem, top, one_apply, (Fin.succ_ne_zero _).symm]
  all_goals simp [elem, top, Fin.tail, one_apply]
theorem top_top (a b : F) (z w : Fin m → F) : mul (top (Fin.cons a z)) (top (Fin.cons b w)) = top (Fin.cons (a * b) (a • w + z)) := by
  ext i k
  cases i using Fin.cases with
  | zero => cases k using Fin.cases <;> simp [mul_apply, top, Fin.tail, one_apply, Fin.sum_univ_succ]
  | succ i => rw [top_mul]; simp [top]
theorem top_unipotent (z : Fin m → F) : Unipotent (top (Fin.cons 1 z)) := fun i k h => by
  cases i using Fin.cases with
  | zero => obtain rfl : k = 0 := le_zero_iff.1 h; simp [top]
  | succ i => simp [top, Fin.tail, one_apply]
theorem top_above (z : Fin (m + 1) → F) : above (top (Fin.cons 1 z)) = z 0 := by
  rw [above, Fin.sum_univ_succ, Finset.sum_eq_single 1, Finset.sum_eq_zero]
  · simp [top]
  · refine fun i _ => Finset.sum_eq_zero fun k _ => ?_
    split_ifs with e
    · have : ¬ i.succ = k := fun e' => by subst e'; omega
      simp [top, Fin.tail, one_apply, this]
    · rfl
  · exact fun k _ h => if_neg fun e => h (Fin.ext (by simpa using e.symm))
  · simp
theorem top_norm {z : Fin m → F} {L : ℝ} (h : 1 ≤ L) (hz : ∀ k, ‖z k‖ ≤ L) : ‖top (Fin.cons 1 z)‖ ≤ L :=
  (norm_le_iff (zero_le_one.trans h)).2 fun i k => by
    cases i using Fin.cases with
    | zero => cases k using Fin.cases <;> simp [top, h, hz]
    | succ i => exact ((entry_le one i.succ k).trans norm_one_le).trans h

theorem exists_special {y : Mx (m + 1) F} (hy : Independent 1 y) : ∃ h : Mx (m + 1) F, (of h).det = 1 ∧ Fin.tail h = Fin.tail y := by
  have h0 : LinearIndependent F (Fin.tail y) := hy.comp (fun k : Fin m => ⟨k.succ, by simp⟩) fun a b e => by simpa using e
  obtain ⟨r, hr⟩ := exists_linearIndependent_cons_of_lt_finrank h0 (by simp)
  have hd : (of (Fin.cons r (Fin.tail y) : Mx (m + 1) F)).det ≠ 0 :=
    ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 hr)).ne_zero
  generalize hg : (Fin.cons r (Fin.tail y) : Mx (m + 1) F) = g at hd
  refine ⟨of.symm ((of g).updateRow 0 ((of g).det⁻¹ • of g 0)), ?_, ?_⟩
  · rw [Equiv.apply_symm_apply, det_updateRow_smul, updateRow_eq_self, inv_mul_cancel₀ hd]
  · ext i k; simp [Fin.tail, ← hg]

variable [MeasurableSpace F] [ProperSpace F] [BorelSpace F] {μ : Measure F} {ψ : AddChar F ℂ} {δ : Fˣ}

theorem rows_out (H : IsSelfDual μ ψ δ) (B : Basic (m + 1) μ ψ δ) {h y : Mx (m + 1) F} (hd : (of h).det = 1) (hy : Fin.tail h = Fin.tail y) {s ε : ℝ}
    (hs : s < 1) (h0 : 0 < ε) (hε : ‖inv h‖ * ε ≤ s) : ∃ κ : ℂ, ∀ G : Mx (m + 1) F → ℂ, Level s G → Integrable (near 1 y ε G) (mat μ (m + 1)) →
      Integrable (fun r => G (mul (top r) h)) (vec μ (m + 1)) ∧ ∫ x, near 1 y ε G x ∂mat μ (m + 1) = κ * ∫ r, G (mul (top r) h) ∂vec μ (m + 1) := by
  have := H.haarVec (m + 1)
  refine ⟨((Measure.pi fun _ : Fin m => vec μ (m + 1)).real (Metric.closedBall (Fin.tail y) ε) : ℝ), fun G hG hi => ?_⟩
  obtain ⟨i1, e1⟩ := cons_split _ hi
  have cut (r X) : near 1 y ε G (Fin.cons r X) = (Metric.closedBall (Fin.tail y) ε).indicator (fun X => G (Fin.cons r X)) X := by
    simp [near, Set.indicator, Fin.forall_fin_succ, pi_norm_le_iff_of_nonneg h0.le, dist_eq_norm, Fin.tail]
  have key (X) (hX : X ∈ Metric.closedBall (Fin.tail y) ε) : ∃ A, MeasurePreserving A (vec μ (m + 1)) (vec μ (m + 1)) ∧ ∀ r, G (mul (top r) h) = G (Fin.cons (A r) X) := by
    have hd' : (of h).det ≠ 0 := by simp [hd]
    let g : Mx (m + 1) F := Fin.cons (h 0) X
    have hk : ‖mul (inv h) g - one‖ ≤ s := by
      rw [← inv_mul hd', ← mul_sub]
      refine (B.norm _ _).trans (le_trans ?_ hε)
      gcongr
      nth_rewrite 1 [← Fin.cons_self_tail h]
      exact norm_cons_sub _ _ _ _ (by simpa using h0.le) (by rwa [hy, ← dist_eq_norm])
    have dg : ‖(of g).det‖ = 1 := by
      have := (B.unit _ (hk.trans_lt hs)).1
      rwa [of_mul, det_mul, det_inv, hd, inv_one, _root_.one_mul] at this
    refine ⟨((of g)ᵀ *ᵥ ·), ⟨(Continuous.matrix_mulVec continuous_const continuous_id).measurable, ?_⟩, fun r => ?_⟩
    · simpa [dg] using (B.lin (of.symm (of g)ᵀ) (by rintro e; simp at e; simp [e] at dg)).1
    · rw [← hG _ hk, mul_assoc, ← mul_assoc h, mul_inv hd', one_mul, top_mul]; rfl
  simp only [cut] at i1 e1
  constructor
  · obtain ⟨X, hX, iX⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (Metric.measure_closedBall_pos _ (Fin.tail y) h0).ne' (ae_restrict_of_ae i1.prod_left_ae)
    obtain ⟨A, hA, e⟩ := key X hX
    simp only [Set.indicator_of_mem hX] at iX
    simp only [e]
    exact hA.integrable_comp_of_integrable iX
  · rw [mat, e1, integral_prod_symm _ i1, ← Complex.real_smul, ← integral_indicator_const _ Metric.isClosed_closedBall.measurableSet]
    refine integral_congr_ae ?_
    filter_upwards [i1.prod_left_ae] with X iX
    by_cases hX : X ∈ Metric.closedBall (Fin.tail y) ε
    · obtain ⟨A, hA, e⟩ := key X hX
      simp only [Set.indicator_of_mem hX, e] at iX ⊢
      rw [← integral_map hA.measurable.aemeasurable (f := fun r => G (Fin.cons r X)) (by rw [hA.map_eq]; exact iX.1), hA.map_eq]
    · simp [hX]

theorem single {n : ℕ} (H : IsSelfDual μ ψ δ) (W : Mx n F → ℂ) : rankin μ 0 W = ∫ a, W (firstCol n ![a]) ∂μ ∧
    (Integrable (W ∘ firstCol n) (vec μ (0 + 1)) → Integrable (fun a => W (firstCol n ![a])) μ) := by
  have := H.haar
  have e := (measurePreserving_funUnique μ (Fin 1)).symm
  have r (a : F) : ![a] = (MeasurableEquiv.funUnique (Fin 1) F).symm a := by ext; simp
  simp only [r]
  exact ⟨(e.integral_comp' fun c => W (firstCol n c)).symm, fun h => e.integrable_comp_of_integrable h⟩

end IndependentRowsCuts
open IndependentRowsCuts

theorem s_open (h1 : St_basic) (h2 : TestFunctionProperties) (h4 : St_support) (h6 : St_box) : St_open := by
  intro F _ _ _ _ _ μ ψ δ n H hn hn2 t ht Φ y hΦ hy
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn2
  have := H.haar
  have B := h1 F μ ψ δ _ H hn
  have T := h2 F μ ψ δ _ H hn
  obtain ⟨h, hd, hh⟩ := exists_special hy
  have hd' : (of h).det ≠ 0 := by simp [hd]
  obtain ⟨s, ⟨⟨u1, u2, -⟩, mv⟩, s0, st⟩ := (((T.uniform Φ hΦ).and (B.move h t hd' ht.1)).and (Ioo_mem_nhdsGT ht.1)).exists
  have s1 := st.trans ht.2
  have e0 : 0 < s / (‖inv h‖ + 1) := by positivity
  obtain ⟨κ, hκ⟩ := rows_out H B hd hh s1 e0 (by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith)
  obtain ⟨C, -, hC⟩ := h4 F μ ψ δ _ H hn 0 (by omega) s ⟨s0, s1⟩
  obtain ⟨η, η0, hη⟩ := h6 F μ ψ δ _ H hn 0 (by omega) s ⟨s0, s1⟩
  obtain ⟨e, he⟩ := H.exists_small η0
  obtain ⟨L₀, hL₀⟩ := hη e he.le
  obtain ⟨R, -, hR⟩ := hΦ.bounded
  let φ : F → ℂ := fun a => κ * ∫ z, Φ (mul (top (Fin.cons a z)) h) * ψ (z 0) ∂vec μ (m + 1)
  have hφ : IsLocallyConstant φ := (IsLocallyConstant.iff_eventually_eq _).2 fun a => by
    have p : 0 < s / (‖h‖ + 1) := by positivity
    filter_upwards [Metric.closedBall_mem_nhds a p] with b hb
    refine congrArg (κ * ·) (congrArg _ (funext fun z => congrArg (· * ψ (z 0)) (u1 _ _ ?_)))
    rw [← sub_mul]
    refine (B.norm _ _).trans (le_trans (mul_le_mul (?_ : _ ≤ s / (‖h‖ + 1)) (le_add_of_nonneg_right zero_le_one) (norm_nonneg _) p.le) (le_of_eq (by field_simp)))
    exact norm_cons_sub _ _ _ _ (norm_cons_sub _ _ _ _ (by rwa [← dist_eq_norm]) (by simpa using p.le)) (by simpa using p.le)
  obtain ⟨ν, hν⟩ := T.expand φ C hφ
  obtain ⟨L, ⟨⟨L1, LC⟩, L0, LR⟩, Lb⟩ := ((((eventually_ge_atTop 1).and (eventually_ge_atTop C)).and ((eventually_ge_atTop L₀).and (eventually_ge_atTop (R * ‖inv h‖)))).and
    ((eventually_all_finset ν.support).2 fun b _ => eventually_ge_atTop (C * ‖b‖))).exists
  refine ⟨_, e0, ν.mapDomain fun b => mul (elem _ 0 1 b) h, L, fun k hk => ?_, fun W hW => ?_⟩
  · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hk)
    rw [of_mul, det_mul, hd, elem_eq, (top_unipotent _).det, _root_.mul_one]
  have hW' := mv L W hW
  let w : F → ℂ := fun a => right h W (firstCol _ ![a])
  have wi : Integrable w μ := (single H _).2 (hL₀ _ (.inr ⟨rfl, hW'.mono L0 le_rfl⟩)).1
  have split (a) (z : Fin (m + 1) → F) (hz : ∀ k, ‖z k‖ ≤ L) : right h W (top (Fin.cons a z)) = ψ (z 0) * w a := by
    simpa only [first_eq, w, top_top, top_above, _root_.one_mul, smul_zero, zero_add] using hW'.left _ (firstCol _ ![a]) (top_unipotent z) (top_norm L1 hz)
  have w0 (a) (ha : C < ‖a‖) : w a = 0 := by
    have := hC _ a 0 (hW'.mono LC le_rfl) ha
    rwa [show elem (m + 2) 0 1 (0 : F) = one by ext; simp [elem], mul_one] at this
  have term (b) (hb : b ∈ ν.support) (a) : right (mul (elem _ 0 1 b) h) W (firstCol _ ![a]) = ψ (a * b) * w a := by
    rw [← right_right, right]
    rcases le_or_gt ‖a‖ C with ha | ha
    · rw [first_eq, elem_eq, top_top, split]
      · simp
      · intro k
        cases k using Fin.cases with
        | zero => simpa using (mul_le_mul_of_nonneg_right ha (norm_nonneg b)).trans (Lb b hb)
        | succ k => simpa using zero_le_one.trans L1
    · rw [hC _ a b (hW'.mono LC le_rfl) ha, w0 a ha, mul_zero]
  have nm (x) : near 1 y (s / (‖inv h‖ + 1)) Φ x * W x = near 1 y (s / (‖inv h‖ + 1)) (fun x => Φ x * W x) x := by simp [near]
  obtain ⟨i1, e1⟩ := hκ (fun x => Φ x * W x) (fun k hk x => by simp only [u2 k hk, hW.level k (hk.trans st.le)])
    (by simpa only [nm] using (near_test hΦ 1 y e0).integrable_mul hW.int)
  obtain ⟨i2, e2⟩ := cons_split _ i1
  have pt (a) (z : Fin (m + 1) → F) : Φ (mul (top (Fin.cons a z)) h) * W (mul (top (Fin.cons a z)) h) = Φ (mul (top (Fin.cons a z)) h) * ψ (z 0) * w a := by
    by_cases h0 : Φ (mul (top (Fin.cons a z)) h) = 0
    · simp [h0]
    rw [_root_.mul_assoc, ← split a z fun k => ?_]; · rfl
    have := B.norm (mul (top (Fin.cons a z)) h) (inv h)
    rw [mul_assoc, mul_inv hd', mul_one] at this
    exact (entry_le (top (Fin.cons a z)) 0 k.succ).trans (this.trans ((mul_le_mul_of_nonneg_right (hR _ h0) (norm_nonneg _)).trans LR))
  rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => _root_.add_mul _ _ _, Finsupp.sum,
    Finset.sum_congr rfl fun b hb => by rw [(single H _).1, ← integral_const_mul, funext fun a => congrArg (ν b * ·) (term b hb a)],
    ← integral_finset_sum _ fun b _ => (wi.bdd_mul (c := 1) (f := fun a => ψ (a * b)) (H.continuous.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun a => (H.norm _).le)).const_mul _]
  simp only [zeta, nm]
  rw [e1, vec, e2, integral_prod _ i2, ← integral_const_mul]
  refine congrArg _ (funext fun a => ?_)
  simp only [pt, integral_mul_const, ← _root_.mul_assoc, ← Finset.sum_mul]
  rcases le_or_gt ‖a‖ C with ha | ha
  · exact congrArg (· * _) (hν a ha)
  · simp [w0 a ha]

end WeightedShifting
