import Mathlib

open Filter Topology Complex MeasureTheory
open scoped ComplexConjugate

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.Rankin

theorem integral_indicator_Icc_exp_neg (δ u : ℝ) (hδ : 0 < δ) :
    ∫ t, Set.indicator {t : ℝ | u ∈ Set.Icc t (t + 1)} (fun t => Real.exp (-(δ * t))) t = (Real.exp δ - 1) / δ * Real.exp (-(δ * u)) := by
  have e : {t : ℝ | u ∈ Set.Icc t (t + 1)} = Set.Icc (u - 1) u := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_Icc]; constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  rw [e, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have : ∀ t ∈ Set.uIcc (u - 1) u, HasDerivAt (fun t => -(Real.exp (-(δ * t)) / δ)) (Real.exp (-(δ * t))) t := fun t _ => by
    have := (((hasDerivAt_id t).const_mul δ).neg.exp.div_const δ).neg
    convert this using 1
    · rfl
    · simp only [id, Pi.neg_apply]; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt this ((by fun_prop : Continuous fun t : ℝ => Real.exp (-(δ * t))).intervalIntegrable _ _),
    show -(δ * (u - 1)) = δ + -(δ * u) by ring, Real.exp_add]
  field_simp; ring

theorem abel {X : Type} [MeasurableSpace X] (μ : Measure X) [SFinite μ] (u : X → ℝ) (w : X → ℂ) (hu : Measurable u) (hw : Measurable w)
    (δ C K A : ℝ) (N : ℕ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hC : 0 ≤ C) (hN : 0 < N) (hs : ∀ x, w x ≠ 0 → -C ≤ u x)
    (hi : ∀ t, IntegrableOn w {x | u x ∈ Set.Icc t (t + 1)} μ) (hK : ∀ t, ∫ x in {x | u x ∈ Set.Icc t (t + 1)}, ‖w x‖ ∂μ ≤ K)
    (hA : ∀ t, ‖∫ x in {x | u x ∈ Set.Icc t (t + 1)}, w x ∂μ‖ ≤ A * Real.exp (-t / N)) :
    Integrable (fun x => w x * Real.exp (-(δ * u x))) μ ∧ ‖∫ x, w x * Real.exp (-(δ * u x)) ∂μ‖ ≤ A * N * Real.exp (2 * (C + 1)) := by
  have mB : ∀ t, MeasurableSet {x | u x ∈ Set.Icc t (t + 1)} := fun t => hu measurableSet_Icc
  let f : ℝ → X → ℂ := fun t x => (Real.exp (-(δ * t)) : ℂ) * Set.indicator {x | u x ∈ Set.Icc t (t + 1)} w x
  have f0 : ∀ t, t < -(C + 1) → ∀ x, Set.indicator {x | u x ∈ Set.Icc t (t + 1)} w x = 0 := fun t ht x => by
    by_contra h
    have h1 := Set.mem_of_indicator_ne_zero h
    rw [Set.indicator_of_mem h1] at h
    linarith [hs x h, h1.2]
  have mf : Measurable (Function.uncurry f) := by
    refine (measurable_ofReal.comp (by fun_prop : Measurable fun p : ℝ × X => Real.exp (-(δ * p.1)))).mul ?_
    have : (fun p : ℝ × X => Set.indicator {x | u x ∈ Set.Icc p.1 (p.1 + 1)} w p.2) =
        Set.indicator {p : ℝ × X | p.1 ≤ u p.2 ∧ u p.2 ≤ p.1 + 1} (fun p => w p.2) := by
      funext p; simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Icc]
    show Measurable fun p : ℝ × X => Set.indicator {x | u x ∈ Set.Icc p.1 (p.1 + 1)} w p.2
    rw [this]
    exact (hw.comp measurable_snd).indicator ((measurableSet_le measurable_fst (hu.comp measurable_snd)).inter
      (measurableSet_le (hu.comp measurable_snd) (measurable_fst.add_const 1)))
  have ex : ∀ a : ℝ, 0 < a → ∀ B : ℝ, Integrable (Set.indicator (Set.Ici (-(C + 1))) fun t => B * Real.exp (-a * t)) := fun a ha B =>
    (integrable_indicator_iff measurableSet_Ici).2 (((integrableOn_Ici_iff_integrableOn_Ioi (by simp)).2 (exp_neg_integrableOn_Ioi _ ha)).const_mul B)
  have iF : Integrable (Function.uncurry f) (volume.prod μ) := by
    refine (integrable_prod_iff mf.aestronglyMeasurable).2 ⟨.of_forall fun t => ((integrable_indicator_iff (mB t)).2 (hi t)).const_mul (Real.exp (-(δ * t)) : ℂ), ?_⟩
    refine (ex δ hδ K).mono' mf.aestronglyMeasurable.norm.integral_prod_right' (.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
    simp only [Function.uncurry, f, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    by_cases ht : t ∈ Set.Ici (-(C + 1))
    · rw [Set.indicator_of_mem ht, integral_const_mul, mul_comm, neg_mul]
      simp only [norm_indicator_eq_indicator_norm]
      rw [integral_indicator (mB t)]
      exact mul_le_mul_of_nonneg_right (hK t) (Real.exp_pos _).le
    · rw [Set.indicator_of_notMem ht]
      simp only [f0 t (not_le.1 ht)]; simp
  have c1 : 1 ≤ (Real.exp δ - 1) / δ := by rw [le_div_iff₀ hδ]; linarith [Real.add_one_le_exp δ]
  have inn : ∀ x, ∫ t, f t x = (((Real.exp δ - 1) / δ : ℝ) : ℂ) * (w x * Real.exp (-(δ * u x))) := fun x => by
    have : ∀ t, f t x = ((Set.indicator {t : ℝ | u x ∈ Set.Icc t (t + 1)} (fun t => Real.exp (-(δ * t))) t : ℝ) : ℂ) * w x := fun t => by
      simp only [f, Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs <;> simp
    simp only [this]
    rw [integral_mul_const, integral_complex_ofReal, integral_indicator_Icc_exp_neg δ _ hδ]
    push_cast; ring
  have c0 : (((Real.exp δ - 1) / δ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
  have i2 := iF.integral_prod_right
  simp only [Function.uncurry, inn] at i2
  refine ⟨(integrable_const_mul_iff (IsUnit.mk0 _ c0) _).1 i2, ?_⟩
  have sw := integral_integral_swap iF
  simp only [inn, integral_const_mul] at sw
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have A0 : 0 ≤ A := by have := (norm_nonneg _).trans (hA 0); simpa using this
  have a0 : 0 < δ + 1 / N := by positivity
  have b : ‖∫ t, ∫ x, f t x ∂μ‖ ≤ ∫ t, Set.indicator (Set.Ici (-(C + 1))) (fun t => A * Real.exp (-(δ + 1 / N) * t)) t := by
    refine norm_integral_le_of_norm_le (ex _ a0 A) (.of_forall fun t => ?_)
    by_cases ht : t ∈ Set.Ici (-(C + 1))
    · simp only [f]
      rw [Set.indicator_of_mem ht, integral_const_mul, integral_indicator (mB t), norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        show -(δ + 1 / N) * t = -(δ * t) + -t / N by ring, Real.exp_add, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hA t) (Real.exp_pos _).le
    · rw [Set.indicator_of_notMem ht]
      simp only [f, f0 t (not_le.1 ht)]; simp
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, integral_const_mul, integral_exp_mul_Ioi (by linarith), sw, norm_mul, norm_real,
    Real.norm_of_nonneg (by linarith)] at b
  refine (le_mul_of_one_le_left (norm_nonneg _) c1).trans (b.trans ?_)
  rw [mul_assoc, neg_div_neg_eq]
  refine mul_le_mul_of_nonneg_left ?_ A0
  have h1 : (1 : ℝ) / N ≤ 1 := by rw [div_le_one (by linarith)]; exact N1
  rw [div_le_iff₀ a0]
  have h2 : Real.exp (-(δ + 1 / N) * -(C + 1)) ≤ Real.exp (2 * (C + 1)) := Real.exp_le_exp.2 (by nlinarith)
  have h3 : 1 ≤ (N : ℝ) * (δ + 1 / N) := by rw [mul_add, mul_one_div_cancel (by linarith)]; nlinarith
  nlinarith [Real.exp_pos (2 * (C + 1))]

theorem geo {r : ℕ} (f : (Fin (r + 1) → ℤ) → ℂ) (ω L : ℂ) (hω : ‖ω‖ < 1) (h0 : ∀ l, ¬Antitone l → f l = 0)
    (h1 : ∀ l, Antitone l → f (l + 1) = ω * f l) (h : HasSum (fun l : Fin r → ℤ => f (Fin.snoc l 0)) L) :
    HasSum (fun μ : Fin (r + 1) → ℕ => f fun i => μ i) (L * (1 - ω)⁻¹) := by
  have h2 : ∀ l, f (l + 1) = ω * f l := fun l => by
    by_cases a : Antitone l
    · exact h1 l a
    · rw [h0 l a, h0 _ fun b => a fun i j hij => by simpa using b hij, mul_zero]
  have h3 : ∀ (k : ℕ) l, f (l + fun _ => (k : ℤ)) = f l * ω ^ k := fun k => by
    induction k with
    | zero => intro l; rw [pow_zero, mul_one]; congr 1; funext i; simp
    | succ k ih =>
      intro l
      rw [pow_succ, ← mul_assoc, ← ih, mul_comm, ← h2]; congr 1; funext i; simp [add_assoc]
  have g := hasSum_geometric_of_norm_lt_one hω
  have p := h.mul g (summable_mul_of_summable_norm (f := fun l : Fin r → ℤ => f (Fin.snoc l 0)) (g := fun k : ℕ => ω ^ k) h.summable.norm g.summable.norm)
  let F : (Fin (r + 1) → ℤ) → ℂ := fun l => if 0 ≤ l (Fin.last r) then f l else 0
  let e : (Fin r → ℤ) × ℕ → Fin (r + 1) → ℤ := fun x => (Fin.snoc x.1 0 : Fin (r + 1) → ℤ) + fun _ => (x.2 : ℤ)
  have ei : Function.Injective e := fun x y hxy => by
    have a := congrFun hxy (Fin.last r)
    simp only [e, Pi.add_apply, Fin.snoc_last, zero_add, Nat.cast_inj] at a
    refine Prod.ext (funext fun i => ?_) a
    have b := congrFun hxy i.castSucc
    simpa [e, a] using b
  have hF : HasSum F (L * (1 - ω)⁻¹) := by
    refine (ei.hasSum_iff fun l hl => ?_).1 ?_
    · refine if_neg fun a => hl ⟨(fun i => l i.castSucc - l (Fin.last r), (l (Fin.last r)).toNat), funext fun i => ?_⟩
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [e, a]
    · convert p using 1
      funext x
      simp only [Function.comp, F, e]
      rw [if_pos (by simp), h3]
  have ci : Function.Injective fun (μ : Fin (r + 1) → ℕ) (i : Fin (r + 1)) => (μ i : ℤ) := fun μ ν a => funext fun i => by simpa using congrFun a i
  have := (ci.hasSum_iff (f := F) fun l hl => ?_).2 hF
  · convert this using 1
    funext μ
    simp [F]
  · simp only [F]
    split_ifs with a
    · exact h0 l fun b => hl ⟨fun i => (l i).toNat, funext fun i => Int.toNat_of_nonneg (a.trans (b (Fin.le_last i)))⟩
    · rfl

theorem one_sub_le (w : ℂ) : ‖1 - w‖ ≤ Real.exp (-w.re + ‖w‖ ^ 2) := by
  refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
  rw [← Real.exp_nat_mul]
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
  simp only [sub_re, one_re, sub_im, one_im, Nat.cast_ofNat]
  nlinarith [sq_nonneg w.re, sq_nonneg w.im]

theorem prod_le (m : Multiset ℂ) (X : ℝ) (hX : 0 ≤ X) (hX1 : X < 1) (h : ∀ z ∈ m, ‖z‖ = 1) :
    (m.map fun z : ℂ => 1 - z * (X : ℂ)).prod ≠ 0 ∧ ‖(m.map fun z : ℂ => 1 - z * (X : ℂ)).prod‖ ≤ Real.exp (-(m.sum.re * X) + m.card * X ^ 2) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons z m ih =>
    obtain ⟨a, b⟩ := ih fun x hx => h x (by simp [hx])
    have n : ‖z * X‖ = X := by rw [norm_mul, h z (by simp), one_mul, norm_real, Real.norm_of_nonneg hX]
    rw [Multiset.map_cons, Multiset.prod_cons]
    refine ⟨mul_ne_zero (fun e => ?_) a, ?_⟩
    · rw [← sub_eq_zero.1 e, norm_one] at n; linarith
    · rw [norm_mul]
      refine (mul_le_mul (one_sub_le _) b (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add, n]; congr 1; simp; ring

theorem factor_ge (m : Multiset ℂ) (ω : ℂ) (X : ℝ) (hX : 0 ≤ X) (hX1 : X ≤ 1 / 2) (h : ∀ z ∈ m, ‖z‖ = 1) (hω : ‖ω‖ ≤ X ^ 2) :
    Real.exp (m.sum.re * X - (m.card + 2) * X ^ 2) ≤ ‖((1 - ω)⁻¹ * (m.map fun z : ℂ => 1 - z * (X : ℂ)).prod)⁻¹‖ := by
  obtain ⟨a, b⟩ := prod_le m X hX (by linarith) h
  rw [mul_inv, inv_inv, norm_mul, norm_inv, ← div_eq_mul_inv, le_div_iff₀ (norm_pos_iff.2 a)]
  refine (mul_le_mul_of_nonneg_left b (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, show m.sum.re * X - (m.card + 2) * X ^ 2 + (-(m.sum.re * X) + m.card * X ^ 2) = -(2 * X ^ 2) by ring, Real.exp_neg]
  have c := norm_sub_norm_le 1 ω
  rw [norm_one] at c
  have d := Real.add_one_le_exp (2 * X ^ 2)
  have e : X ^ 2 ≤ 1 / 4 := by nlinarith
  refine (inv_anti₀ (by positivity) d).trans (le_trans ?_ ((sub_le_sub_left hω 1).trans c))
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  nlinarith [sq_nonneg X]

theorem phase {X : Type} [MeasurableSpace X] (μ : Measure X) (H : X → ℂ) (z : ℂ) (B : Set X) (ε : ℝ) (hε : 0 < ε) (hz : z ≠ 0) (hH : Integrable H μ)
    (h : ∀ᵐ x ∂μ, ∃ ρ : ℝ, 0 ≤ ρ ∧ H x = ρ * z) (hB : ∀ x ∈ B, ε * ‖z‖ ≤ ‖H x‖) : ε * ‖z‖ * (min 1 (μ B)).toReal ≤ ‖∫ x, H x ∂μ‖ := by
  have z0 := norm_pos_iff.2 hz
  have e : ∫ x, H x ∂μ = ∫ x, (‖H x‖ : ℂ) * (z / ‖z‖) ∂μ := integral_congr_ae (h.mono fun x ⟨ρ, a, b⟩ => by
    have : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 z0.ne'
    simp only [b, norm_mul, norm_real, Real.norm_of_nonneg a]; push_cast; field_simp)
  rw [e, integral_mul_const, integral_complex_ofReal, norm_mul, norm_div, norm_real, norm_real, norm_norm, div_self z0.ne', mul_one]
  refine le_trans ?_ ((mul_meas_ge_le_integral_of_nonneg (.of_forall fun x => norm_nonneg (H x)) hH.norm (ε * ‖z‖)).trans (le_abs_self _))
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact ENNReal.toReal_mono (hH.norm.measure_ge_lt_top (by positivity)).ne ((min_le_right _ _).trans (measure_mono hB))

theorem esymm_conj (b : Multiset ℂ) (i : ℕ) : (b.map conj).esymm i = conj (b.esymm i) := by
  simp only [Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map, map_multiset_sum, Function.comp_def, map_multiset_prod]

theorem norm_prod_one (a : Multiset ℂ) (h : ∀ z ∈ a, ‖z‖ = 1) : ‖a.prod‖ = 1 :=
  Multiset.prod_induction (fun z : ℂ => ‖z‖ = 1) a (fun x y hx hy => by rw [norm_mul, hx, hy, mul_one]) norm_one h

theorem norm_sum_le' (a : Multiset ℂ) (h : ∀ z ∈ a, ‖z‖ = 1) : ‖a.sum‖ ≤ a.card := by
  refine (norm_multiset_sum_le a).trans ?_
  have := Multiset.sum_le_card_nsmul (a.map fun x => ‖x‖) 1 fun x hx => by
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
    exact (h z hz).le
  simpa using this

theorem top {n : ℕ} (a : Multiset ℂ) (s : (Fin n → ℤ) → ℂ) (l : Fin n → ℤ) (c : a.card = n)
    (h : ∑ I ∈ Finset.powersetCard n Finset.univ, s (l + fun j => if j ∈ I then 1 else 0) = a.esymm n * s l) : s (l + 1) = a.prod * s l := by
  have e : Finset.powersetCard n (Finset.univ : Finset (Fin n)) = {Finset.univ} := by
    have := Finset.powersetCard_self (Finset.univ : Finset (Fin n))
    rwa [Finset.card_fin] at this
  have e' : a.esymm n = a.prod := by rw [← c, Multiset.esymm, Multiset.powersetCard_self]; simp
  rw [e, Finset.sum_singleton, e'] at h
  rw [← h]; congr 2; funext j; simp

theorem factor {r : ℕ} (hr : 1 ≤ r) (m : Multiset ℂ) (α β L : ℂ) (s t : (Fin (r + 1) → ℤ) → ℂ) (X : ℝ) (hX : 0 < X) (hX1 : X ≤ 1 / 2) (h : ∀ z ∈ m, ‖z‖ = 1)
    (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) (s0 : ∀ l, ¬Antitone l → s l = 0) (s1 : ∀ l, Antitone l → s (l + 1) = α * s l) (t1 : ∀ l, Antitone l → t (l + 1) = β * t l)
    (cau : ∀ L, HasSum (fun μ : Fin (r + 1) → ℕ => s (fun i => μ i) * t (fun i => μ i) * (X : ℂ) ^ ∑ i, μ i) L → L * (m.map fun z : ℂ => 1 - z * (X : ℂ)).prod = 1)
    (hL : HasSum (fun l : Fin r → ℤ => s (Fin.snoc l 0) * t (Fin.snoc l 0) * (X : ℂ) ^ ∑ j, l j) L) :
    Real.exp (m.sum.re * X - (m.card + 2) * X ^ 2) ≤ ‖L‖ := by
  have X0 : (X : ℂ) ≠ 0 := ofReal_ne_zero.2 hX.ne'
  have n : ‖α * β * (X : ℂ) ^ (r + 1)‖ ≤ X ^ 2 := by
    rw [norm_mul, norm_mul, hα, hβ, one_mul, one_mul, norm_pow, norm_real, Real.norm_of_nonneg hX.le]
    exact pow_le_pow_of_le_one hX.le (by linarith) (by omega)
  have g := geo (fun l => s l * t l * (X : ℂ) ^ ∑ j, l j) (α * β * (X : ℂ) ^ (r + 1)) L (n.trans_lt (by nlinarith)) (fun l a => by simp [s0 l a])
    (fun l a => by
      have : ∑ j, (l + 1) j = ∑ j, l j + ((r + 1 : ℕ) : ℤ) := by simp [Finset.sum_add_distrib]
      simp only [s1 l a, t1 l a, this, zpow_add₀ X0, zpow_natCast]; ring)
    (by simpa only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, add_zero] using hL)
  have c := cau _ (by simpa only [← Nat.cast_sum, zpow_natCast] using g)
  rw [mul_assoc] at c
  rw [eq_inv_of_mul_eq_one_left c]
  exact factor_ge m _ X hX.le hX1 h n

theorem term (Q σ y : ℝ) (hQ : 0 < Q) (a b W W' : ℂ) (R N : ℤ) :
    a / (√Q : ℂ) ^ (R + N) * W * conj (b / (√Q : ℂ) ^ (R + N) * W') * (Real.exp ((σ - 1) * (-(N : ℝ) * Real.log Q + y)) : ℝ) =
      a * conj b * ((Q ^ (-σ) : ℝ) : ℂ) ^ N / (Q : ℂ) ^ R * (W * conj W' * (Real.exp ((σ - 1) * y) : ℝ)) := by
  have h0 : (√Q : ℂ) ^ (R + N) ≠ 0 := zpow_ne_zero _ (ofReal_ne_zero.2 (Real.sqrt_pos.2 hQ).ne')
  have Q0 : (Q : ℂ) ≠ 0 := ofReal_ne_zero.2 hQ.ne'
  have h1 : (√Q : ℂ) ^ (R + N) * (√Q : ℂ) ^ (R + N) = (Q : ℂ) ^ R * (Q : ℂ) ^ N := by
    rw [← mul_zpow, ← ofReal_mul, Real.mul_self_sqrt hQ.le, zpow_add₀ Q0]
  have h2 : Real.exp ((σ - 1) * (-(N : ℝ) * Real.log Q + y)) = (Q ^ (-σ)) ^ N * Q ^ N * Real.exp ((σ - 1) * y) := by
    rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_mul hQ.le, Real.rpow_def_of_pos hQ, Real.rpow_def_of_pos hQ, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have h3 : (Q : ℂ) ^ R ≠ 0 := zpow_ne_zero _ Q0
  have h4 : (Q : ℂ) ^ N = (√Q : ℂ) ^ (R + N) * (√Q : ℂ) ^ (R + N) / (Q : ℂ) ^ R := by rw [h1]; field_simp
  rw [h2, map_mul, map_div₀, map_zpow₀, conj_ofReal, ofReal_mul, ofReal_mul, ofReal_zpow, ofReal_zpow, h4]
  field_simp

theorem tail {P : Type} (S : Finset P) (f g e : P → ℝ) (A B : ℝ) (hB : 0 ≤ B) (hg : Summable g) (he : Summable e) (g1 : ∀ v, g v ≤ 1) (e0 : ∀ v, 0 ≤ e v)
    (hA : 0 ≤ A) (h : ∀ v, |f v| ≤ A * g v) :
    ∃ σ, HasSum (fun v : {v // v ∉ S} => f v - B * e v) σ ∧ ∑' v, f v ≤ σ + (B * ∑' v, e v + S.card * A) := by
  have sf : Summable f := Summable.of_norm_bounded (hg.mul_left A) h
  have sp := sf.sub (he.mul_left B)
  refine ⟨_, (sp.subtype _).hasSum, ?_⟩
  have a := sp.sum_add_tsum_subtype_compl S
  rw [sf.tsum_sub (he.mul_left B), tsum_mul_left] at a
  have b : ∑ v ∈ S, (f v - B * e v) ≤ S.card • A := Finset.sum_le_card_nsmul _ _ _ fun v _ => by
    nlinarith [le_abs_self (f v), h v, g1 v, mul_nonneg hB (e0 v)]
  rw [nsmul_eq_mul] at b
  show _ ≤ ∑' v : {v // v ∉ S}, (f v - B * e v) + _
  linarith

theorem num (C₁ K V T : ℝ) (N : ℕ) (hN : 0 < N) (hK : 0 ≤ K) (hV : 0 ≤ V) (hT : 0 ≤ T) : ∃ C : ℝ, ∀ p D D' w w' m a b : ℝ, 0 ≤ m → 0 ≤ a → 0 ≤ b → 0 ≤ D → 0 ≤ D' →
    1 ≤ D * w → 1 ≤ D' * w' → D ≤ Real.exp (C₁ * (1 + m + a)) → D' ≤ Real.exp (C₁ * (1 + m + b)) →
    w * w' * Real.exp p ≤ K * ((N * (2 * D * D') ^ N + 2 * D * D' * V) * N * T) → p ≤ C * (1 + m + a + b) := by
  refine ⟨K * ((N * 2 ^ N + 2 * V) * N * T) + (2 * N + 2 : ℕ) * |C₁|, fun p D D' w w' m a b hm ha hb d0 d0' h1 h1' h2 h2' h => ?_⟩
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (|C₁| * (1 + m + a + b)) := ⟨_, rfl⟩
  have c0 := abs_nonneg C₁
  have E1 : 1 ≤ E := hE ▸ Real.one_le_exp (by positivity)
  have e1 : D ≤ E := h2.trans (hE ▸ Real.exp_le_exp.2 (mul_le_mul (le_abs_self _) (by linarith) (by linarith) c0))
  have e2 : D' ≤ E := h2'.trans (hE ▸ Real.exp_le_exp.2 (mul_le_mul (le_abs_self _) (by linarith) (by linarith) c0))
  have e3 : D * D' ≤ E ^ 2 := by rw [sq]; exact mul_le_mul e1 e2 d0' (by linarith)
  have e4 : (2 * D * D') ^ N ≤ 2 ^ N * (E ^ 2) ^ N := by rw [mul_assoc, mul_pow]; gcongr
  have e5 : D * D' ≤ (E ^ 2) ^ N := e3.trans (le_self_pow₀ (one_le_pow₀ E1) hN.ne')
  have e6 : N * (2 * D * D') ^ N + 2 * D * D' * V ≤ (N * 2 ^ N + 2 * V) * (E ^ 2) ^ N := by
    nlinarith [mul_le_mul_of_nonneg_left e4 (Nat.cast_nonneg N), mul_le_mul_of_nonneg_left e5 hV]
  obtain ⟨M, hM⟩ : ∃ M, M = K * ((N * 2 ^ N + 2 * V) * N * T) := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by rw [hM]; positivity
  have e7 : w * w' * Real.exp p ≤ M * (E ^ 2) ^ N := h.trans (by
    calc _ ≤ K * ((N * 2 ^ N + 2 * V) * (E ^ 2) ^ N * N * T) := by gcongr
      _ = _ := by rw [hM]; ring)
  have e8 : Real.exp p ≤ D * D' * (w * w' * Real.exp p) := by
    have := one_le_mul_of_one_le_of_one_le h1 h1'
    nlinarith [Real.exp_pos p]
  have e9 : Real.exp p ≤ M * E ^ (2 * N + 2) := e8.trans (by
    calc _ ≤ D * D' * (M * (E ^ 2) ^ N) := by gcongr
      _ ≤ E ^ 2 * (M * (E ^ 2) ^ N) := by gcongr
      _ = _ := by ring)
  have e10 : M ≤ Real.exp (M * (1 + m + a + b)) := by nlinarith [Real.add_one_le_exp (M * (1 + m + a + b)), mul_nonneg M0 (by linarith : 0 ≤ m + a + b)]
  rw [← hM, ← Real.exp_le_exp, add_mul, Real.exp_add, mul_assoc, Real.exp_nat_mul, ← hE]
  exact e9.trans (by gcongr)

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.Rankin
