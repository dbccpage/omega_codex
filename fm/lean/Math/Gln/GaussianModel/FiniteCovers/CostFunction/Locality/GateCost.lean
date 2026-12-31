import Gln.GaussianModel.FiniteCovers.CostFunction.Locality.LocalSum
import Gln.GaussianModel.FiniteCovers.CostFunction.Crossings.LowCostFlags

noncomputable section
namespace FiniteCoverTheory.Cost.Locality
open GaussianFoundations GaussianFoundations.Flag MeasureTheory Set Filter Plane.Band

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} [Linear Z] {P : Plane L Z} (T : Target P)

theorem chebyshev (g : P.Gates) (Y : T.B.BandFlag) (t : ℝ) : t ^ 2 * dist (Y t) (g • Y t) ≤ 2 * ‖Y‖ ^ 2 := by
  have k := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => sq_nonneg x) Y.integrable_sq (t ^ 2)
  suffices dist (Y t) (g • Y t) ≤ 2 * Y.law.real {x | t ^ 2 ≤ x ^ 2} by
    grw [this, show ‖Y‖ ^ 2 = _ from Real.sq_sqrt (by positivity)]; linarith
  have a := dist_eq_rk (Y t) (g • Y t); have b := rk_sup_add_inf (Y t) (g • Y t)
  rw [Plane.Band.rk_smul, ← Y.law_Ici] at b
  obtain p | p := le_total 0 t
  · linarith [rk_nonneg (Y t ⊓ g • Y t), measureReal_mono (μ := Y.law) (s₁ := Ici t) (s₂ := {x | t ^ 2 ≤ x ^ 2}) fun x m => show t ^ 2 ≤ x ^ 2 by gcongr; exact m]
  have := measureReal_mono (μ := Y.law) (s₁ := (Ici t)ᶜ) (s₂ := {x | t ^ 2 ≤ x ^ 2}) fun x m => show t ^ 2 ≤ x ^ 2 by nlinarith [notMem_Ici.1 m]
  rw [measureReal_compl measurableSet_Ici, Y.law_univ, T.B.rk_top] at this
  linarith [Jets.rk_le_one (Y t ⊔ g • Y t)]

theorem exists_majorant : ∃ C > 0, ∀ (g : P.Gates) (Y : T.B.BandFlag), ∀ b > 0, ‖Y‖ ≤ b →
    ∃ φ v, Integrates φ v ∧ v ≤ C * b ∧ ∀ t, dist (Y t) (g • Y t) ^ (2 / 3 : ℝ) ≤ φ t := by
  let φ (t : ℝ) : ℝ := (4 / (1 + t ^ 2)) ^ (2 / 3 : ℝ)
  have i : Integrable φ := by
    convert (integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 4 / 3) (by norm_num)).const_mul (4 ^ (2 / 3 : ℝ)) with t
    rw [neg_div, Real.rpow_neg (by positivity), ← div_eq_mul_inv]
    exact (Real.div_rpow (by norm_num) (by positivity) _).trans (by norm_num)
  refine ⟨max (∫ t, φ t) 1, by positivity, fun g Y b p l => ⟨_, _, ⟨i.comp_div p.ne', rfl⟩, ?_, fun t => ?_⟩⟩
  · grw [Measure.integral_comp_div, abs_of_pos p, smul_eq_mul, mul_comm, ← le_max_left]
  refine Real.rpow_le_rpow dist_nonneg ((le_div_iff₀ (by positivity)).2 ?_) (by norm_num)
  have : (t / b) ^ 2 * dist (Y t) (g • Y t) ≤ 2 := by grw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity), chebyshev, l]; simp
  linarith [dist_le_one T (Y t) (g • Y t)]

theorem integrates_simple {α : Type*} (q : SimpleFunc ℝ α) (a b : ℝ) (F : α → ℝ) :
    Integrates ((Icc a b).indicator fun t => F (q t)) (∑ X ∈ q.range, volume.real (Icc a b ∩ q ⁻¹' {X}) * F X) := by
  classical
  have m (X) := (measurableSet_Icc (a := a) (b := b)).inter (q.measurableSet_fiber X)
  refine (Integrates.sum q.range fun X => ⟨(integrable_indicator_iff (m X)).2 (continuous_const.integrableOn_Icc.mono_set inter_subset_left),
    integral_indicator_const (F X) (m X)⟩).congr (fun t => ?_) rfl
  rw [Finset.sum_eq_single_of_mem (q t) (q.mem_range_self t) fun X _ n => indicator_of_notMem (fun m => n m.2.symm) _]
  simp [indicator]

theorem exists_steps (Y : T.B.BandFlag) {F : T.B.J → ℝ} {M ε : ℝ} (b : ∀ X, Bdl X.1 → F X ≤ M) (p : 0 < ε) :
    ∃ q : SimpleFunc ℝ T.B.J, (∀ X ∈ q.range, Bdl X.1) ∧ ∀ t, Bdl (Y t).1 → dist (q t) (Y t) ≤ ε ∧ F (Y t) ≤ F (q t) + ε := by
  have key (k : ℤ) : ∃ X : T.B.J, Bdl X.1 ∧ ∀ t ∈ {t | Bdl (Y t).1 ∧ ⌊rk (Y t) / ε⌋ = k}, dist X (Y t) ≤ ε ∧ F (Y t) ≤ F X + ε := by
    obtain e | n := eq_empty_or_nonempty {t | Bdl (Y t).1 ∧ ⌊rk (Y t) / ε⌋ = k}
    · exact ⟨⊤, Bdl.top, by simp [e]⟩
    have u := isLUB_csSup (n.image fun t => F (Y t)) ⟨M, forall_mem_image.2 fun t m => b _ m.1⟩
    obtain ⟨_, ⟨s, m, rfl⟩, l, -⟩ := u.exists_between_sub_self p
    refine ⟨Y s, m.1, fun t i => ⟨?_, (u.1 ⟨t, i, rfl⟩).trans (sub_le_iff_le_add.1 l.le)⟩⟩
    have := Int.abs_sub_lt_one_of_floor_eq_floor (m.2.trans i.2.symm)
    rw [← sub_div, abs_div, abs_of_pos p, div_lt_one p, abs_lt] at this
    obtain k | k := le_total s t <;> linarith [dist_of_le (Y.antitone k), dist_comm (Y s) (Y t)]
  choose X bdl h using key
  have m : Measurable fun t => ⌊rk (Y t) / ε⌋ := ((Antitone.measurable fun _ _ l => rk_mono (Y.antitone l)).div_const ε).floor
  refine ⟨.map X ⟨fun t => ⌊rk (Y t) / ε⌋, fun _ => m (.singleton _), (finite_Icc 0 ⌊1 / ε⌋).subset (range_subset_iff.2 fun t => ?_)⟩,
    SimpleFunc.forall_mem_range.2 fun _ => bdl _, fun t b => h _ t ⟨b, rfl⟩⟩
  exact ⟨Int.floor_nonneg.2 (div_nonneg (rk_nonneg _) p.le), by grw [Jets.rk_le_one]⟩

variable [P.HasInfinity]

theorem functionalBoundedBy_gate_smul : ∃ C > 0, ∀ x ≥ 1, ∀ (g : P.Gates) (c Y), Fine 2 x g.1 → T.FunctionalBoundedBy c Y → ∀ b > 0, ‖Y‖ ≤ b → ∀ η > 0, moves g Y ≤ b * η ^ 4 →
    T.FunctionalBoundedBy (c + C * b * x * η) (g • Y) := by
  obtain ⟨C, p, h⟩ := step_le T
  obtain ⟨D, q, k⟩ := exists_majorant T
  refine ⟨C * (1 + D), by positivity, fun x one g c Y F a b pb l η pη m => ?_⟩
  obtain ⟨φ, v, i, u, d⟩ := k g Y b pb l
  have j := (((integrates_dist Y (g • Y)).mul (η ^ 3)⁻¹).add (i.mul η)).mul (C * x)
  refine (a.gate j.1 (ae_of_all _ fun t k => ⟨(tame T F).bundle_smul₂ .rfl k.2, sub_le_iff_le_add'.1 ((h x one g _ F k.2 η pη).trans ?_)⟩)).mono ?_
  · gcongr; split_ifs; exacts [by positivity, (div_eq_inv_mul ..).le, d t]
  · grw [j.eq, u, dist_comm, ← moves, m]; exact le_of_eq (by field_simp)

theorem bounded_gate_smul_local : ∃ C > 0, ∀ (ι : Type) (f : Z → ι), ∀ x ≥ 1, ∀ (g : P.Gates) (c Y), Fine 2 x f → g.1.FactorsThrough f → T.FunctionalBoundedBy c Y →
    ∀ b ≥ 1, ‖Y‖ ≤ b → ∀ d ≥ 0, (∀ γ ∈ T.H, ∃ h : P.Gates, h.1.FactorsThrough f ∧ dist (h • Y) (g • Y) ≤ d ∧
      ∀ u, volume (cellChangeSet T h.1 (γ * P.ι u * γ⁻¹)) ≤ .ofReal (x ^ 7)⁻¹) → T.FunctionalBoundedBy (c + C * (b + x * d)) (g • Y) := by
  obtain ⟨A, pA, sum⟩ := sum_le T
  obtain ⟨C, p, h⟩ := step_le T
  obtain ⟨D, pD, k⟩ := exists_majorant T
  refine ⟨A * (D + 92) + 1 + C * D, by positivity, fun ι f x one g c Y F factors a b big l d pd H => ?_⟩
  have pb : 0 < b := by positivity
  obtain ⟨φ, v, i, u, major⟩ := k g Y b pb l
  have G : Fine 2 x g.1 := by obtain ⟨τ, e⟩ := (Function.factorsThrough_iff _).1 factors; exact e ▸ F.comp τ
  obtain ⟨q, bdl, near⟩ := exists_steps T Y (F := fun X => ht (g • X).1 - ht X.1) (M := C * x) (ε := (4 * b * x ^ 7)⁻¹) (fun X k => by
    grw [h x one g X G k 1 one_pos, ite_eq_left (by simp [dist_le_one]), dist_le_one T X]; simp) (by positivity)
  have I := integrates_simple q (-(2 * b * x ^ 6)) (2 * b * x ^ 6)
  have W := (I fun _ => 1).eq
  rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (neg_le_self (by positivity))] at W
  simp only [smul_eq_mul, mul_one, sub_neg_eq_add] at W
  have E := (I fun _ => (4 * b * x ^ 7)⁻¹).congr (v := x⁻¹) (fun _ => rfl) (by rw [← Finset.sum_mul, ← W]; field_simp; ring)
  have j := ((I fun X => ht (g • X).1 - ht X.1).add E).add (i.mul C)
  refine (a.gate j.1 (ae_of_all _ fun t k => ⟨(tame T F).bundle_smul₂ factors k.2, sub_le_iff_le_add'.1 ?_⟩)).mono ?_
  · grw [← major]
    by_cases m : t ∈ Icc (-(2 * b * x ^ 6)) (2 * b * x ^ 6)
    · simp only [indicator_of_mem m]; exact le_add_of_le_of_nonneg (near t k.2).2 (by positivity)
    simp only [indicator_of_notMem m]
    grw [h x one g _ G k.2 x⁻¹ (by positivity), ite_eq_left]
    · exact le_of_eq (by field_simp; ring)
    have := chebyshev T g Y t
    grw [← sq_abs t, ← (not_le.1 (mt abs_le.1 m)).le, pow_le_pow_left₀ Y.norm_nonneg l] at this
    rw [inv_pow, ← one_div, le_div_iff₀ (by positivity)]
    exact le_of_mul_le_mul_left (by linarith [sq_nonneg b]) (pow_pos pb 2)
  have close (h : P.Gates) : ∑ X ∈ q.range, volume.real (Icc (-(2 * b * x ^ 6)) (2 * b * x ^ 6) ∩ q ⁻¹' {X}) * dist (h • X) (g • X) ≤
      dist (h • Y) (g • Y) + 2 * x⁻¹ := by
    have j := (integrates_dist (h • Y) (g • Y)).add (E.mul 2)
    have i := I fun X => dist (h • X) (g • X)
    refine i.eq.ge.trans ((integral_mono_ae i.1 j.1 (a.weighs.ae.mono fun t k => ?_)).trans j.eq.le)
    have e (g : P.Gates) : dist (g • q t) (g • Y t) = dist (q t) (Y t) := by simp only [dist_eq_rk, ← Plane.Band.smul_sup, ← Plane.Band.smul_inf, Plane.Band.rk_smul]
    simp only [indicator, gate_smul_apply]; split_ifs
    · linarith [dist_triangle4 (h • q t) (h • Y t) (g • Y t) (g • q t), e g, e h, dist_comm (g • q t) (g • Y t), (near t k.2).1]
    · positivity
  have log : Real.log (4 * (2 ^ x * 2 * x ^ 7)) ≤ 15 * x := by
    rw [show 4 * (2 ^ x * 2 * x ^ 7) = 8 * 2 ^ x * x ^ 7 by ring, Real.log_mul, Real.log_mul, Real.log_pow, Real.log_rpow] <;> try positivity
    grw [Real.log_le_self (x := x) (by positivity), Real.log_le_sub_one_of_pos two_pos, Real.log_le_sub_one_of_pos (x := 8) (by norm_num)]
    push_cast; linarith
  have e : 2 ^ x * (2 / (2 ^ x * 2 * x ^ 7)) = (x ^ 7)⁻¹ := by field_simp
  have whole := close 1
  simp only [one_smul] at whole
  grw [(integrates_dist Y (g • Y)).le i fun t => (Real.self_le_rpow_of_le_one dist_nonneg (dist_le_one ..) (by norm_num)).trans (major t)] at whole
  grw [j.eq, sum ι f x (2 ^ x * 2 * x ^ 7) (d + 2 * x⁻¹) g _ _ F (one_le_mul_of_one_le_of_one_le
    (by linarith [Real.one_le_rpow one_le_two (zero_le_one.trans one)]) (one_le_pow₀ one)) (by positivity) factors (fun _ => measureReal_nonneg) bdl
    fun γ m => (H γ m).imp fun h k => ⟨k.1, (close h).trans (add_le_add k.2.1 le_rfl), e ▸ k.2.2⟩, whole, ← W, e, log, u]
  rw [show 15 * x * (d + 2 * x⁻¹ + (2 * b * x ^ 6 + 2 * b * x ^ 6) * (x ^ 7)⁻¹) = 15 * x * d + 30 + 60 * b by field_simp; ring]
  grw [(inv_le_one_of_one_le₀ one).trans big]
  linarith [show 0 ≤ (A * (D + 77) + 1 + C * D) * (x * d) by positivity, le_mul_of_one_le_right pA.le big]

end FiniteCoverTheory.Cost.Locality
