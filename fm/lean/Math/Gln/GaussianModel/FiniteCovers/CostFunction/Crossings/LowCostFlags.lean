import Gln.GaussianModel.FiniteCovers.CostFunction.Crossings.ShortIntervalPrimes
import Gln.GaussianModel.FiniteCovers.CostFunction.Crossings.FlagDefectLeak

noncomputable section
namespace FiniteCoverTheory.Cost.Target
open Plane.Band
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives MeasureTheory Set Filter
open Integers (placesOver)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} (T : Target P)

abbrev Good (N : T.B.J) : Prop := P.Rat N.1 ∧ Bdl N.1

structure FunctionalBoundedBy (c : ℝ) (Y : T.B.BandFlag) : Prop where
  out (X : T.B.Crossing) : Weighs T.Good (fun N => T.cost N + X.len * X.spill 1 N) c Y

theorem width : mass T.B.ψ + 1 < T.B.w := by
  have : (4 : ℝ) ≤ T.w := mod_cast T.le_w
  change mass (targetProfileOn T.H) + 1 < (T.w : ℝ); linarith [(mass_targetProfileOn T.H).2]

def empty : T.B.Crossing where
  β := constIndicatorProfile 1 (Z.pos ⁻¹' Ioo 1 (1 + Real.log 2))
  profile := Motives.Local.isOpenProfile_constIndicatorProfile_Icc zero_le_one (isOpen_Ioo.preimage Z.continuous_pos) (preimage_mono Ioo_subset_Icc_self)
  mass_mem := by
    rw [mass, constIndicatorProfile, integral_indicator_const _ (measurableSet_Ioo.preimage Z.continuous_pos.measurable), Measure.real,
      Z.volume_preimage_pos measurableSet_Ioo, Real.volume_Ioo, add_sub_cancel_left, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_one]
    exact ⟨by positivity, by linarith [Real.log_two_lt_d9]⟩
  width := T.width
  low := ⟨-1 / 20, by norm_num, fun _ n => Ioo_subset_Ioo_right (by linarith [Real.log_two_gt_d9]) (targetProfileOn_ne_zero.1 n).2⟩
  high := ⟨1, le_rfl, fun _ n => (mem_of_indicator_ne_zero n :)⟩
  S := ∅
  Δ := 0
  good := by simp
  pos := by simp
  le := by simp

variable [Linear Z]

theorem bundle_ambient₂ : Bdl T.B.K := P.isBundle_K _ T.fin_target

theorem isLat : IsLat T.Good :=
  ⟨⟨P.rat_K _ _, T.bundle_ambient₂⟩, ⟨P.Rat.top, Bdl.top⟩, fun a b => ⟨P.Rat.inf a.1 b.1, Bdl.inf a.2 b.2⟩, fun a b => ⟨P.Rat.sup a.1 b.1, Bdl.sup a.2 b.2⟩⟩

theorem exists_nonneg_add_margin_rpow : ∃ C ≥ 0, ∀ N : T.B.J, Bdl N.1 → 0 ≤ T.cost N + C * margin N ^ (2 / 3 : ℝ) := by
  obtain ⟨C, h⟩ := T.jets
  have k := Degrees.ht_nonneg T.bundle_ambient₂
  refine ⟨max C (ht T.B.K), le_max_of_le_right k, fun N b => ?_⟩
  have r := rk_nonneg N
  have r' := sub_nonneg.2 (Jets.rk_le_one N)
  rw [cost, margin, T.B.rk_top]; rcases min_choice (rk N) (1 - rk N) with e | e <;> rw [e]
  · have : ht T.B.K - ht N.1 ≤ C * rk N ^ (2 / 3 : ℝ) := h N b
    grw [← le_max_left]; nlinarith
  · grw [← le_max_right, ← Real.self_le_rpow_of_le_one r' (by linarith) (by norm_num)]; linarith [Degrees.ht_nonneg b]

theorem gauge (X : T.B.Crossing) (g) {l : ℝ} (n : 0 ≤ l) (h : ∀ N M : T.B.J, Bdl N.1 → Bdl M.1 →
    l * (X.spill g (N ⊓ M) + X.spill g (N ⊔ M) - X.spill g N - X.spill g M) ≤ ht N.1 + ht M.1 - ht (N.1 ⊓ M.1) - ht (N.1 ⊔ M.1)) :
    Gauge T.Good fun N => T.cost N + l * X.spill g N where
  one := T.B.rk_top
  lat := T.isLat
  bot := by simp [-B_ψ, -B_w, cost, rk_bot]
  top := by simp [-B_ψ, -B_w, cost, Degrees.ht_top]
  closed c := by
    have s := X.continuous_spill g
    let f (N : T.B.J) := c + (1 - rk N) * ht T.B.K - l * X.spill g N
    have k : Continuous f := by fun_prop
    convert ((P.c.closed_alg Unit).preimage Jets.continuous_val).inter ((isClosed_le continuous_zero k).inter
      (lowerSemicontinuous_eheight.isClosed_epigraph.preimage (Jets.continuous_val.prodMk (ENNReal.continuous_ofReal.comp k)))) using 1
    ext N
    have e : T.cost N + l * X.spill g N ≤ c ↔ ht N.1 ≤ f N := by simp only [cost, f]; constructor <;> intro <;> linarith
    exact ⟨fun ⟨q, l⟩ => have n := (Degrees.ht_nonneg q.2).trans (e.1 l); ⟨q.1, n, (eheight_le_iff n).2 ⟨q.2, e.1 l⟩⟩,
      fun ⟨r, n, l⟩ => have l := (eheight_le_iff n).1 l; ⟨⟨r, l.1⟩, e.2 l.2⟩⟩
  submodular {N M} a b := by
    simp only [cost, Jets.val_inf, Jets.val_sup, eq_sub_of_add_eq (rk_sup_add_inf N M)]; linarith [h N M a.2 b.2]
  lower := by
    obtain ⟨C, c, k⟩ := T.exists_nonneg_add_margin_rpow
    have := X.ratio_pos
    refine ⟨C + l * (2 * X.ratio + 1), by positivity, fun N q => ?_⟩
    have : |X.spill g N| ≤ (2 * X.ratio + 1) * margin N ^ (2 / 3 : ℝ) := by
      grw [← Real.self_le_rpow_of_le_one (margin_nonneg N) ((margin_le_rk N).trans N.rk_le_one) (by norm_num)]
      have a := X.abs_spill_le g N
      simp only [dist_zero_step] at a
      rw [margin, mul_min_of_nonneg _ _ (by positivity)]; exact le_min (by simpa only [one_pos.not_ge, ite_false] using a 1) (by simpa only [le_rfl, ite_true] using a 0)
    nlinarith [k N q.2, (abs_le.1 this).1]

theorem gauge_one (X : T.B.Crossing) : Gauge T.Good fun N => T.cost N + X.len * X.spill 1 N :=
  T.gauge X 1 X.len_nonneg fun _ _ => X.spill_one_inf_add_sup

variable {T} {b c c' t : ℝ} {Y Y' : T.B.BandFlag} {h : P.Gates} {f : ℝ → ℝ}

namespace FunctionalBoundedBy

theorem weighs (a : T.FunctionalBoundedBy c Y) : Weighs T.Good T.cost c Y := by
  simpa only [show T.empty.len = 0 from mul_zero _, zero_mul, add_zero] using a.out T.empty

theorem mono (a : T.FunctionalBoundedBy c Y) (l : c ≤ c') : T.FunctionalBoundedBy c' Y := ⟨fun X => (a.out X).mono l⟩
theorem add (a : T.FunctionalBoundedBy c Y) (b : T.FunctionalBoundedBy c' Y') : T.FunctionalBoundedBy (c + c') (Y + Y') := ⟨fun X => (T.gauge_one X).add (a.out X) (b.out X)⟩
theorem smul (a : T.FunctionalBoundedBy c Y) (p : 0 ≤ t) : T.FunctionalBoundedBy (t * c) (t • Y) := ⟨fun X => (T.gauge_one X).smul (a.out X) p⟩
theorem mid (a : T.FunctionalBoundedBy c Y) (b : T.FunctionalBoundedBy c Y') : T.FunctionalBoundedBy c (mid Y Y') := ((a.add b).smul (t := 2⁻¹) (by norm_num)).mono (by linarith)
theorem zero : T.FunctionalBoundedBy 0 0 := ⟨fun X => (T.gauge_one X).zero⟩
theorem shift (a : T.FunctionalBoundedBy c Y) (s) : T.FunctionalBoundedBy c (Y.shift s) := ⟨fun X => (a.out X).shift s⟩

theorem gate (a : T.FunctionalBoundedBy c Y) (i : Integrable f) (l : ∀ᵐ t, T.Good (Y t) → Bdl (h • Y t).1 ∧ ht (h • Y t).1 ≤ ht (Y t).1 + f t) :
    T.FunctionalBoundedBy (c + ∫ t, f t) (h • Y) := ⟨fun X => by
  have j := Integrates.add ⟨(a.out X).2, rfl⟩ ⟨i, rfl⟩
  refine ((T.gauge_one X).of_le j.1 ?_).mono (by linarith [j.2, (a.out X).3])
  filter_upwards [l, a.weighs.1] with t l q
  exact ⟨⟨rat_smul h q.1, (l q).1⟩, by simp only [gate_smul_apply, cost, rk_smul, X.spill_one_gate_smul]; linarith [(l q).2]⟩⟩

theorem bounded_smul_of_gate_const (a : T.FunctionalBoundedBy c Y) (e : ∀ y z, h.1 y = h.1 z) : T.FunctionalBoundedBy c (h • Y) :=
  (a.gate (integrable_zero ..) (.of_forall fun t q => by rw [val_smul_const (e · 1), Aut.bundle_smul_iff₂, Aut.ht_smul _ q.2]; exact ⟨q.2, by simp⟩)).mono (by simp)

theorem of_jet {V : L.SubspaceFlag} (i : Integrable f) (l : ∀ᵐ t, P.Rat (V t) ∧ Bdl (V t) ∧ ht (V t) + sh T.B.K (V t) * ht T.B.K - ht (V t ⊓ T.B.K) ≤ f t)
    (s : ∀ (X : T.B.Crossing) t, sh X.K (V t) ≤ sh T.B.K (V t)) : T.FunctionalBoundedBy (∫ t, f t) (V.map (jet T.B.K)) := ⟨fun X =>
  (T.gauge_one X).of_le i <| l.mono fun t ⟨r, b, l⟩ => ⟨⟨P.Rat.sup r (P.rat_K _ _), Bdl.sup b T.bundle_ambient₂⟩, by
    have k : X.spill 1 (jet T.B.K (V t)) ≤ X.mean fun p => X.share p (V t ⊔ T.B.K) - X.span p (V t) T.B.K := by
      rw [X.spill_one]; refine X.mean_mono fun p m => ?_
      rw [X.span_K m, val_jet, rk_jet]; linarith [X.share_le m (V t), s X t]
    have := (mul_le_mul_of_nonneg_left k X.len_nonneg).trans (X.liouville b T.bundle_ambient₂)
    simp only [GaussianFoundations.Flag.map_apply, cost, val_jet, rk_jet]; linarith⟩⟩

theorem const {y : L.SubspaceFlag} (a : y.In P.ConstW) : T.FunctionalBoundedBy 0 (T.B.cells fun _ => y) := by
  have e t : sh T.B.K (y t) = _ := T.B.fibred.sh_eq T.B.pos (a t).2
  rw [cells, T.B.fibred.cellFlag_const]
  refine (of_jet (integrable_zero ..) (.of_forall fun t => ?_) fun X t => ((X.probe.fibred.sh_eq X.probe.pos (a t).2).trans (e t).symm).le).mono (by simp)
  have n := P.neutral_of_const (a t).1
  refine ⟨P.rat_of_const (a t).1, n.1, ?_⟩
  rw [inf_comm, Indep.ht_inf ⟨_, P.on_K .., (a t).2⟩ T.bundle_ambient₂ n.1, e, n.2]; simp [-B_w]

end FunctionalBoundedBy

variable (T)

theorem exists_majorant : ∃ C > 0, ∀ (c b : ℝ) (Y), T.FunctionalBoundedBy c Y → ‖Y‖ ≤ b → 0 < b → ∃ u, Integrates u ((∫ t, T.cost (Y t)) + C * b) ∧
    ∀ᵐ t, 0 ≤ u t ∧ T.Good (Y t) ∧ (|t| ≤ b → ht (Y t).1 ≤ u t) := by
  obtain ⟨C, c, h⟩ := T.exists_nonneg_add_margin_rpow
  have k := Degrees.ht_nonneg T.bundle_ambient₂
  refine ⟨(C + ht T.B.K + 1) * 8, by positivity, fun c b Y a n p => ⟨_, mul_assoc _ 8 b ▸ Integrates.add ⟨a.weighs.2, rfl⟩ ((integrates_cap p).mul _),
    a.weighs.1.mono fun t q => ⟨(h _ q.2).trans ?_, q, fun l => ?_⟩⟩⟩
  · grw [margin_le_cap T.B.rk_top n p t]; nlinarith [cap_pos b t]
  · rw [cap_eq_one p l, cost]; nlinarith [rk_nonneg (Y t)]

theorem exists_near_flag_height_le : ∃ C > 0, ∀ (c b : ℝ) (Y), T.FunctionalBoundedBy c Y → ‖Y‖ ≤ b → 1 ≤ b → ∀ ε ∈ Ioc (0 : ℝ) 1, ∃ Y' : T.B.BandFlag, dist Y Y' ≤ ε ∧
    ∀ t, P.Rat (Y' t).1 ∧ Bdl (Y' t).1 ∧ ht (Y' t).1 ≤ C * (|c| + b ^ 2) / ε ^ 2 := by
  obtain ⟨C, C0, h⟩ := T.exists_majorant
  have k := Degrees.ht_nonneg T.bundle_ambient₂
  refine ⟨68 * C + 4 + ht T.B.K, by positivity, fun c b Y a n b1 ε ⟨e0, e1⟩ => ?_⟩
  have R : b ≤ b ^ 2 / ε := by rw [le_div_iff₀ e0]; nlinarith
  have b2 : 1 ≤ b ^ 2 := one_le_pow₀ b1
  obtain ⟨u, i, q⟩ := h c (17 * (b ^ 2 / ε)) Y a (by linarith) (by linarith)
  refine (exists_steps (Q := fun N : T.B.J => P.Rat N.1 ∧ Bdl N.1 ∧ ht N.1 ≤ (68 * C + 4 + ht T.B.K) * (|c| + b ^ 2) / ε ^ 2) (δ := ε / 4)
    (R := 16 * (b ^ 2 / ε)) T.B.rk_top ⟨P.rat_K _ _, T.bundle_ambient₂, ?_⟩ ⟨P.Rat.top, Bdl.top, Degrees.ht_top.trans_le (by positivity)⟩ n (by positivity) (by linarith)
      fun s m => ?_).imp fun Y' ⟨_, s, d⟩ => ⟨d.trans_eq (by field_simp; ring), s⟩
  · change ht T.B.K ≤ _; grw [e1, ← b2, ← abs_nonneg c]; linarith
  obtain ⟨t, z, l⟩ := exists_notMem_null_le_average (μ := volume.restrict (Ioc s (s + ε / 4))) (by simpa) i.1.restrict
    (ae_iff.1 ((ae_restrict_mem measurableSet_Ioc).and (ae_restrict_of_ae q)))
  obtain ⟨j, -, g, z⟩ := not_not.1 z
  refine ⟨t, j, g.1, g.2, (z (abs_le.2 ⟨by linarith [m.1, j.1], by linarith [m.2, j.2]⟩)).trans (l.trans ?_)⟩
  rw [setAverage_eq, Real.volume_real_Ioc_of_le (by linarith), add_sub_cancel_left, smul_eq_mul]
  have : ∫ t in Ioc s (s + ε / 4), u t ≤ |c| / ε + C * (17 * (b ^ 2 / ε)) := by
    linarith [setIntegral_le_integral (s := Ioc s (s + ε / 4)) i.1 (q.mono fun _ q => q.1), i.2, a.weighs.3, le_abs_self c, le_div_self (abs_nonneg c) e0 e1]
  grw [this, ← k]; field_simp; nlinarith [abs_nonneg c]

theorem leak_exists_defect_add_le : ∃ C > 0, ∀ (X : T.B.Crossing) (g) (c c' b : ℝ) (Y Y'), T.FunctionalBoundedBy c Y → T.FunctionalBoundedBy c' Y' → ‖Y + Y'‖ ≤ b → 0 < b →
    X.len * (X.crossingFlagDefectLeak g (Y + Y') - X.crossingFlagDefectLeak g Y - X.crossingFlagDefectLeak g Y') ≤ 2 * (c + c' + C * b) := by
  obtain ⟨C, C0, h⟩ := T.exists_majorant
  refine ⟨C, C0, fun X g c c' b Y Y' a a' n p => ?_⟩
  obtain ⟨u, i, q⟩ := h _ b _ (a.add a') n p
  have j {c Y} (a : T.FunctionalBoundedBy c Y) := Integrates.add ⟨a.weighs.2, rfl⟩ ((X.integrates_spill g Y).mul (X.len / 2))
  have := (T.gauge X g (l := X.len / 2) (by linarith [X.len_nonneg]) fun N M n m => by linarith [X.spill_inf_add_sup g n m]).add
    ⟨a.weighs.1, (j a).1, (j a).2.le⟩ ⟨a'.weighs.1, (j a').1, (j a').2.le⟩
  linarith [this.3, (j (a.add a')).2, a.weighs.3, a'.weighs.3, i.2, integral_nonneg_of_ae (f := u) (q.mono fun _ q => q.1)]

theorem exists_defect_leak_one_mem_Icc : ∃ C > 0, ∀ (X : T.B.Crossing) (c b : ℝ) (Y), T.FunctionalBoundedBy c Y → ‖Y‖ ≤ b → 0 < b → X.len * X.crossingFlagDefectLeak 1 Y ≤ c + C * b := by
  obtain ⟨C, C0, h⟩ := T.exists_majorant
  refine ⟨C, C0, fun X c b Y a n p => ?_⟩
  obtain ⟨u, i, q⟩ := h _ b _ a n p
  linarith [(a.out X).3, (Integrates.add ⟨a.weighs.2, rfl⟩ ((X.integrates_spill 1 Y).mul X.len)).2, i.2,
    integral_nonneg_of_ae (f := u) (q.mono fun _ q => q.1)]

theorem exists_moves_le : ∃ C > 0, ∀ (X : T.B.Crossing) (e κ c b R : ℝ) (h : P.Gates) (Y), X.deg ≠ 0 → 0 ≤ e → 0 ≤ κ →
    (∀ N M : T.B.J, Bdl N.1 → Bdl M.1 → rk (N ⊔ M) ≤ X.mean (X.span · N.1 M.1) + e + κ * (ht N.1 + ht M.1)) →
      T.FunctionalBoundedBy c Y → T.FunctionalBoundedBy c (h • Y) → Size b Y → b ≤ R → 0 < R →
        moves h Y ≤ 2 * X.crossingFlagDefectLeak (fun _ => h) Y + 4 * κ * (c + C * R) + (2 * e + 4 * (X.ratio + 1) * (b / R) ^ 4) * (8 * R) := by
  obtain ⟨C, C0, H⟩ := T.exists_majorant
  refine ⟨C, C0, fun X e κ c b R h Y d e0 k0 st a a' s l p => ?_⟩
  obtain ⟨u, i, q⟩ := H _ R _ a (s.norm_le.trans l) p
  obtain ⟨u', i', q'⟩ := H _ R _ a' ((s.gate h).norm_le.trans l) p
  have j := (((X.integrates_spill (fun _ => h) Y).mul 2).add ((i'.add i).mul (2 * κ))).add ((integrates_cap p).mul (2 * e + 4 * (X.ratio + 1) * (b / R) ^ 4))
  have r := X.ratio_pos
  refine (integrates_dist ..).2.ge.trans ((integral_mono_ae (integrates_dist ..).1 j.1 ?_).trans (j.2.trans_le ?_))
  swap; · grw [a.weighs.3, a'.weighs.3]; linarith
  filter_upwards [q, q'] with t ⟨u0, g, z⟩ ⟨u0', g', z'⟩
  rcases le_total |t| R with l | l
  · have := st _ _ g'.2 g.2
    grw [z l, z' l] at this
    rw [cap_eq_one p l, dist_eq_two_mul_excess, exc, Crossing.spill, X.mean_sub, X.mean_const d]
    simp only [gate_smul_apply, rk_smul] at this ⊢
    linarith [(by positivity : 0 ≤ 4 * (X.ratio + 1) * (b / R) ^ 4)]
  · have x := s.dist_step_le p l
    have y := (abs_le.1 (X.abs_spill_le (fun _ => h) (Y t) t)).1
    have w := dist_triangle_right ((h • Y) t) (Y t) ((0 : T.B.BandFlag) t)
    rw [dist_zero_step ((h • Y) t), gate_smul_apply, rk_smul, ← dist_zero_step] at w
    rw [gate_smul_apply]
    linarith [mul_le_mul_of_nonneg_left x (by positivity : 0 ≤ 4 * (X.ratio + 1)), mul_nonneg e0 (cap_pos R t).le, mul_nonneg k0 (add_nonneg u0' u0)]

end FiniteCoverTheory.Cost.Target
