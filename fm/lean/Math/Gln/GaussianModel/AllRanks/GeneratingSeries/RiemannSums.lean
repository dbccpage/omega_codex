import Gln.GaussianModel.AllRanks.GeneratingSeries.PoissonConverse.Main

noncomputable section

namespace Grand.Series

open 𝔸 Converse MeasureTheory Filter Topology
open scoped SchwartzMap

variable {ι B X : Type} {k N : ℕ}

def adjoin : (ι × Fin k → X) × (ι → X) ≃ (ι × Fin (k + 1) → X) where
  toFun x p := Fin.snoc (α := fun _ => X) (fun c => x.1 (p.1, c)) (x.2 p.1) p.2
  invFun x := (fun p => x (p.1, p.2.castSucc), fun i => x (i, .last k))
  left_inv x := by simp
  right_inv x := funext fun ⟨i, c⟩ => by cases c using Fin.lastCases <;> simp

@[simp] theorem adjoin_castSucc (x : (ι × Fin k → X) × (ι → X)) (i) (c : Fin k) : adjoin x (i, c.castSucc) = x.1 (i, c) := by simp [adjoin]
@[simp] theorem adjoin_last (x : (ι × Fin k → X) × (ι → X)) (i) : adjoin x (i, .last k) = x.2 i := by simp [adjoin]

def front (x : ι × Fin (k + 1) → X) : ι × Fin k → X := fun p => x (p.1, p.2.castSucc)
def back (x : ι × Fin (k + 1) → X) : ι → X := fun i => x (i, .last k)

@[simp] theorem front_adjoin_eq_fst (x : (ι × Fin k → X) × (ι → X)) : front (adjoin x) = x.1 := by ext; simp [front]
@[simp] theorem back_adjoin (x : (ι × Fin k → X) × (ι → X)) : back (adjoin x) = x.2 := by ext; simp [back]

theorem map_adjoin {Y : Type} (f : X → Y) (t : ι × Fin k → X) (v) : f ∘ adjoin (t, v) = adjoin (f ∘ t, f ∘ v) :=
  funext fun ⟨i, c⟩ => by cases c using Fin.lastCases <;> simp

@[fun_prop] theorem continuous_adjoin [TopologicalSpace X] : Continuous (adjoin (ι := ι) (k := k) (X := X)) :=
  continuous_pi fun ⟨i, c⟩ => by cases c using Fin.lastCases <;> simp only [adjoin_castSucc, adjoin_last] <;> fun_prop

variable [Fintype ι] [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]

theorem Level.hasSum_iff {h : (ι → 𝔸f) → ℂ} (l : Level h N) {f : (ι → ℝ) → B} {v : B} :
    HasSum (fun t => h (ratToFinite t) • f (real (rat t))) v ↔ HasSum (fun m => h (ratToFinite (frac N m)) • f ((N : ℝ)⁻¹ • zr m)) v := by
  rw [← (frac_injective l.ne_zero).hasSum_iff fun t n => by rw [not_not.1 (mt l.support (mt ratToFinite_mem_iff_frac.1 n)), zero_smul]]
  simp only [Function.comp_def, real_frac]

def collapse (s : Bool) (f : (ι → ℝ) → B) : B := bif s then ∫ v, f v else f 0

variable (ι B) in
theorem tendsto_sum_probe_collapse (s : Bool) : ∃ (d : ℕ) (C : ℝ), ∀ (f : (ι → ℝ) → B) (A : ℝ), Continuous f → (∀ v, (1 + ‖v‖) ^ d * ‖f v‖ ≤ A) → ∃ I : ℕ → B,
    Tendsto I atTop (𝓝 (collapse s f)) ∧ ∀ N ≠ 0, ‖I N‖ ≤ C * A ∧ HasSum (fun t => probe s N 0 (ratToFinite t) • f (real (rat t))) (I N) := by
  classical
  cases s
  · obtain ⟨d, S, s⟩ := exists_summable ι
    refine ⟨d + 1, S, fun f A c l => ?_⟩
    have dom {N : ℕ} (n : N ≠ 0) (m) : ‖f ((N : ℝ) • zr m)‖ ≤ ((1 + ‖zr m‖) ^ d)⁻¹ * A := by
      refine (le_inv_mul_iff₀ (by positivity)).2 (le_trans ?_ (l ((N : ℝ) • zr m)))
      rw [norm_smul_of_nonneg N.cast_nonneg]
      gcongr ?_ * _
      grw [← show (1 : ℝ) ≤ N from Nat.one_le_cast.2 (by omega), one_mul]
      exact pow_le_pow_right₀ (by simp) d.le_succ
    refine ⟨fun N => ∑' m, f ((N : ℝ) • zr m), ?_, fun N n => ⟨tsum_of_norm_bounded (s.mul_right A) (dom n), (level_coset n 0).hasSum_iff.2 ?_⟩⟩
    · rw [show collapse false f = ∑' m : ι → ℤ, if m = 0 then f 0 else 0 by simp [collapse]]
      refine tendsto_tsum_of_dominated_convergence (s.summable.mul_right A) (fun m => ?_) ((eventually_ne_atTop 0).mono fun _ => dom)
      split_ifs with e
      · simp [e]
      have p : 0 < ‖zr m‖ := norm_pos_iff.2 fun q => e (funext fun i => by simpa using congrFun q i)
      refine squeeze_zero_norm (fun N => ?_) ((tendsto_atTop_add_const_left _ 1 (tendsto_natCast_atTop_atTop.atTop_mul_const p)).const_div_atTop A)
      rw [← norm_smul_of_nonneg N.cast_nonneg, le_div_iff₀' (by positivity)]
      exact le_trans (mul_le_mul_of_nonneg_right (le_self_pow₀ (by simp) d.succ_ne_zero) (norm_nonneg _)) (l _)
    · refine ((smul_right_injective (ι → ℤ) (r := (N ^ 2 : ℤ)) (by simpa)).hasSum_iff fun m q => ?_).1
        (((s.summable.mul_right A).of_norm_bounded (dom n)).hasSum.congr_fun fun m => ?_)
      · rw [coset_frac n, ite_eq_right fun d => q ⟨fun i => m i / N ^ 2, funext fun i => Int.mul_ediv_cancel' (by simpa using d i)⟩, zero_smul]
      · rw [Function.comp, coset_frac n, ite_eq_left (by simp), one_smul]
        congr 1; ext; simp; field_simp
  · obtain ⟨d, i⟩ := Measure.HasTemperateGrowth.exists_integrable (μ := (volume : Measure (ι → ℝ)))
    refine ⟨d, (∫ v : ι → ℝ, (1 + ‖v‖) ^ (-d : ℝ)) * 2 ^ d, fun f A c l => ?_⟩
    let r (N : ℕ) (v : ι → ℝ) : ι → ℤ := fun i => ⌊N * v i⌋
    have meas (N) : Measurable (r N) := measurable_pi_iff.2 fun i => (by fun_prop : Measurable fun v : ι → ℝ => N * v i).floor
    have near {N : ℕ} (n : N ≠ 0) (v) : ‖(N : ℝ)⁻¹ • zr (r N v) - v‖ ≤ (N : ℝ)⁻¹ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
      rw [show ((N : ℝ)⁻¹ • zr (r N v) - v) i = -((N : ℝ)⁻¹ * Int.fract (N * v i)) by simp [r, ← Int.self_sub_floor]; field_simp; ring]
      simpa [Int.abs_fract] using mul_le_of_le_one_right (a := (N : ℝ)⁻¹) (by positivity) (Int.fract_lt_one (N * v i)).le
    have dom {N : ℕ} (n : N ≠ 0) : ∀ᵐ v, ‖f ((N : ℝ)⁻¹ • zr (r N v))‖ ≤ (1 + ‖v‖) ^ (-d : ℝ) * (2 ^ d * A) := .of_forall fun v => by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, le_inv_mul_iff₀ (by positivity)]
      grw [← l ((N : ℝ)⁻¹ • zr (r N v)), ← mul_assoc, ← mul_pow]
      gcongr
      linarith [near n v, Nat.cast_inv_le_one (α := ℝ) N, norm_le_insert ((N : ℝ)⁻¹ • zr (r N v)) v, norm_nonneg ((N : ℝ)⁻¹ • zr (r N v))]
    have sm (N : ℕ) : StronglyMeasurable fun m => f ((N : ℝ)⁻¹ • zr m) := .of_discrete
    have sm' (N : ℕ) := ((sm N).comp_measurable (meas N)).aestronglyMeasurable (μ := volume)
    refine ⟨fun N => ∫ v, f ((N : ℝ)⁻¹ • zr (r N v)), ?_, fun N n => ⟨?_, (level_char n 0).hasSum_iff.2 ?_⟩⟩
    · exact tendsto_integral_filter_of_dominated_convergence _ (.of_forall sm') ((eventually_ne_atTop 0).mono fun _ => dom) (i.mul_const _)
        (.of_forall fun v => (c.tendsto v).comp (tendsto_sub_nhds_zero_iff.1
          (squeeze_zero_norm' ((eventually_ne_atTop 0).mono fun _ n => near n v) tendsto_inv_atTop_nhds_zero_nat)))
    · exact (norm_integral_le_of_norm_le (i.mul_const _) (dom n)).trans_eq (by rw [integral_mul_const, mul_assoc])
    have p : (0 : ℝ) < N := by positivity
    have := (integrable_map_measure (sm N).aestronglyMeasurable (meas N).aemeasurable).2 ((i.mul_const _).mono' (sm' N) (dom n))
    have t := hasSum_integral_iUnion (s := fun m : ι → ℤ => {m}) (fun _ => .singleton _) (fun _ _ => Set.disjoint_singleton.2) this.integrableOn
    rw [Set.iUnion_of_singleton, Measure.restrict_univ, integral_map (meas N).aemeasurable (sm N).aestronglyMeasurable] at t
    refine t.congr_fun fun m => ?_
    have e : r N ⁻¹' {m} = Set.univ.pi fun i => Set.Ico (m i / N : ℝ) ((m i + 1) / N) := by
      ext v; simp [r, funext_iff, Int.floor_eq_iff, div_le_iff₀' p, lt_div_iff₀' p]
    rw [integral_singleton, map_measureReal_apply (meas N) (.singleton m), e, Measure.real, Real.volume_pi_Ico, char_frac, ← Complex.coe_smul]
    simp [← sub_div, p.le]

theorem sup_le_size (F : 𝓢(Euc ι, B)) (k : ℕ) (x : ι → ℝ) : (1 + ‖x‖) ^ k * ‖F (WithLp.toLp 2 x)‖ ≤ Schwartz.size k F :=
  le_trans (by gcongr; exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (PiLp.norm_apply_le (WithLp.toLp 2 x))) (Schwartz.apply_le_size F k (WithLp.toLp 2 x))

theorem schwartz_falls (F : 𝓢(Euc ι, B)) : Falls fun x : ι → ℝ => F (WithLp.toLp 2 x) := fun k => ⟨_, sup_le_size F k⟩

theorem atoms_unique [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [T2Space X] {b : ℕ} (hb : 2 ≤ b) (L : B →L[ℂ] X) (F : 𝓢(Euc ι, B))
    (z : ∀ e h, Level h (b ^ (e + 1)) → HasSum (fun t => h (ratToFinite t) • L (F (real (rat t)))) 0) (x) : L (F x) = 0 := by
  have ne (e : ℕ) : b ^ e ≠ 0 := by positivity
  have key (e : ℕ) (m : ι → ℤ) : L (F (real (rat (frac (b ^ e) m)))) = 0 := by
    obtain ⟨d, C, lim⟩ := tendsto_sum_probe_collapse ι B false
    let G := F.compSubConstCLM ℂ (-real (rat (frac (b ^ e) m)))
    obtain ⟨I, t, s⟩ := lim _ _ (G.continuous.comp (PiLp.continuous_toLp 2 _)) (schwartz_falls G d).choose_spec
    have t := (L.continuous.tendsto _).comp (t.comp ((tendsto_pow_atTop_atTop_of_one_lt hb).comp (tendsto_add_atTop_nat (e + 1))))
    refine Eq.trans (by simp [collapse, G]) (tendsto_nhds_unique t (tendsto_const_nhds.congr fun f => ?_))
    have q : frac (b ^ (f + e + 1)) (fun i => b ^ (f + 1) * m i) = frac (b ^ e) m := by ext; simp [frac]; field_simp; ring
    refine ((Equiv.addRight (frac (b ^ e) m)).hasSum_iff.2 (z (f + e) _ (level_coset (ne _) fun i => b ^ (f + 1) * m i))).unique
      ((L.hasSum (s _ (ne (f + e + 1))).2).congr_fun fun t => ?_)
    have o (N) : frac N (0 : ι → ℤ) = 0 := by ext; simp [frac]
    rw [Function.comp, Equiv.coe_addRight, probe, cond_false, coset, coset, q, o, ← map_sub, ← map_sub, add_sub_cancel_right, sub_zero, map_smul]
    simp [G]
  choose t d near using fun e : ℕ => exists_den (N := b ^ e) (by positivity) x.ofLp
  have : Tendsto t atTop (𝓝 x.ofLp) := tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm
    (fun e => (le_div_iff₀' (by positivity)).2 (norm_sub_rev _ (t e) ▸ near e)) ((tendsto_level hb).const_div_atTop 1))
  refine tendsto_nhds_unique (((L.continuous.comp (F.continuous.comp (PiLp.continuous_toLp 2 _))).tendsto _).comp this) (tendsto_const_nhds.congr fun e => ?_)
  obtain ⟨m, q⟩ := d e
  simpa [real_frac, q] using (key e m).symm

theorem Level.exists_summable {h : (ι → 𝔸f) → ℂ} (l : Level h N) : ∃ d : ℕ, Summable fun t => ‖h (ratToFinite t)‖ * ((1 + ‖(real (rat t)).ofLp‖) ^ d)⁻¹ := by
  classical
  obtain ⟨d, s⟩ := Converse.exists_summable ι
  have n := l.ne_zero
  refine ⟨d, ((frac_injective n).summable_iff fun t n => by simp [not_not.1 (mt l.support (mt ratToFinite_mem_iff_frac.1 n))]).1 ?_⟩
  refine ((s.mul_left (N ^ d : ℝ)).mul_left (∑ a : ι → Fin (N ^ 2), ‖h (ratToFinite (frac N fun i => a i))‖)).of_nonneg_of_le
    (fun _ => mul_nonneg (norm_nonneg _) (by positivity)) fun m => mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · obtain ⟨a, u⟩ := exists_residues (pow_ne_zero 2 n) m
    rw [l.frac_eq ((u a).2 rfl)]
    exact Finset.single_le_sum (f := fun a : ι → Fin (N ^ 2) => ‖h (ratToFinite (frac N fun i => a i))‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ a)
  · rw [real_frac, ← inv_pow, ← inv_pow, ← mul_pow, ← div_eq_mul_inv, ← inv_div, norm_smul_of_nonneg (by positivity), add_div, one_div, div_eq_inv_mul]
    gcongr
    exact N.cast_inv_le_one

def side (s : Bool) (F : Euc (ι × Fin (k + 1)) → B) (t : Euc (ι × Fin k)) : B := collapse s fun v => F (WithLp.toLp 2 (adjoin (t.ofLp, v)))

theorem tendsto_side (s : Bool) (F : (ι × Fin k → ℚ) → 𝓢(Euc (ι × Fin (k + 1)), B)) (u : ∀ K, ∃ A, ∀ t, Schwartz.size K (F t) ≤ A) {h : (ι × Fin k → 𝔸f) → ℂ}
    (l : Level h N) {M : ℕ → ℕ} (top : Tendsto M atTop atTop) (ne : ∀ e, M e ≠ 0) {W : ℕ → B}
    (sum : ∀ e, HasSum (fun t => (h (front (ratToFinite t)) * probe s (M e) 0 (back (ratToFinite t))) • F (front t) (real (rat t))) (W e)) :
    Tendsto W atTop (𝓝 (∑' t, h (ratToFinite t) • side s (F t) (real (rat t)))) := by
  obtain ⟨d, C, lim⟩ := tendsto_sum_probe_collapse ι B s
  obtain ⟨d', summable⟩ := l.exists_summable
  obtain ⟨A, a⟩ := u (d' + d)
  choose I t i using fun q (t : ι × Fin k → ℝ) => lim (fun v => F q (WithLp.toLp 2 (adjoin (t, v)))) (((1 + ‖t‖) ^ d')⁻¹ * A) (by fun_prop) fun v => by
    rw [le_inv_mul_iff₀ (by positivity), ← mul_assoc]
    refine le_trans ?_ ((sup_le_size (F q) _ (adjoin (t, v))).trans (a q))
    rw [pow_add]
    gcongr <;> refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun p => ?_
    · simpa using norm_le_pi_norm (adjoin (t, v)) (p.1, p.2.castSucc)
    · simpa using norm_le_pi_norm (adjoin (t, v)) (p, .last k)
  refine (tendsto_tsum_of_dominated_convergence (f := fun e t => h (ratToFinite t) • I t (real (rat t)) (M e)) (summable.mul_right (C * A))
    (fun x => ((t _ _).comp top).const_smul _) (.of_forall fun e t => ?_)).congr fun e => ?_
  · grw [norm_smul, (i _ _ _ (ne e)).1]; exact le_of_eq (by ring)
  refine ((adjoin.hasSum_iff.2 (sum e)).prod_fiberwise fun t => ((i t (real (rat t)) _ (ne e)).2.const_smul (h (ratToFinite t))).congr_fun fun v => ?_).tsum_eq
  have a : ratToFinite (adjoin (t, v)) = adjoin (ratToFinite t, ratToFinite v) := map_adjoin (algebraMap ℚ 𝔸f) t v
  have b : real (rat (adjoin (t, v))) = WithLp.toLp 2 (adjoin ((real (rat t)).ofLp, (real (rat v)).ofLp)) := congrArg _ (map_adjoin (algebraMap ℚ ℝ) t v)
  simp only [Function.comp, a, b, front_adjoin_eq_fst, back_adjoin, mul_smul]

end Grand.Series
