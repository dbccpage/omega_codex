import Gln.GaussianModel.FiniteCovers.CostFunction.FourthMoments
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
namespace FiniteCoverTheory.Cost
open GaussianFoundations GaussianFoundations.Flag MeasureTheory Set Filter Topology
open scoped ENNReal

def cap (b t : ℝ) : ℝ := max 1 |t / b| ^ (-(4 / 3) : ℝ)

variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {y z : GaussianFoundations.Flag α} {b c c' t R : ℝ} {Q : α → Prop} {Φ Ψ : α → ℝ}

theorem cap_pos (b t) : 0 < cap b t := by unfold cap; positivity

theorem cap_eq_one (p : 0 < b) (h : |t| ≤ b) : cap b t = 1 := by
  rw [cap, max_eq_left (by rwa [abs_div, abs_of_pos p, div_le_one p]), Real.one_rpow]

theorem cap_eq (p : 0 < b) (h : b ≤ |t|) : cap b t = (b / |t|) ^ (4 / 3 : ℝ) := by
  rw [cap, abs_div, abs_of_pos p, max_eq_right ((one_le_div p).2 h), Real.rpow_neg_eq_inv_rpow, inv_div]

theorem pow_le_cap (p : 0 < b) (h : b ≤ |t|) {k : ℕ} (l : 2 ≤ k) : (b / |t|) ^ k ≤ cap b t := by
  rw [cap_eq p h, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge (div_pos p (p.trans_le h)) (div_le_one_of_le₀ h (abs_nonneg _))
    (le_trans (by norm_num) (Nat.cast_le.2 l))

theorem integrates_cap (p : 0 < b) : Integrates (cap b) (8 * b) := by
  have a : EqOn (fun t : ℝ => max 1 t ^ (-(4 / 3) : ℝ)) (fun _ => 1) (Ioc 0 1) := fun t m => by simp [m.2]
  have c : EqOn (fun t : ℝ => max 1 t ^ (-(4 / 3) : ℝ)) (· ^ (-(4 / 3) : ℝ)) (Ioi 1) := fun t m => by simp [le_of_lt m.out]
  have e : ∫ t, cap b t = 8 * b := by
    unfold cap
    rw [Measure.integral_comp_div fun t : ℝ => max 1 |t| ^ (-(4 / 3) : ℝ), integral_comp_abs (f := fun t : ℝ => max 1 t ^ (-(4 / 3) : ℝ)),
      ← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (continuous_const.integrableOn_Ioc.congr_fun a.symm measurableSet_Ioc)
        ((integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).congr_fun c.symm measurableSet_Ioi),
      setIntegral_congr_fun measurableSet_Ioc a, setIntegral_congr_fun measurableSet_Ioi c, integral_Ioi_rpow_of_lt (by norm_num) one_pos, abs_of_pos p]
    norm_num [mul_comm]
  exact ⟨.of_integral_ne_zero (by rw [e]; positivity), e⟩

def margin (X : α) : ℝ := min (rk X) (rk (⊤ : α) - rk X)

theorem margin_nonneg (X : α) : 0 ≤ margin X := le_min (rk_nonneg _) (jetCorank_nonneg X)
theorem margin_le_rk (X : α) : margin X ≤ rk X := min_le_left ..
@[fun_prop] theorem continuous_margin : Continuous (margin : α → ℝ) := by unfold margin; fun_prop

theorem dist_zero_step (X : α) (t) : dist X ((0 : GaussianFoundations.Flag α) t) = if t ≤ 0 then rk (⊤ : α) - rk X else rk X := by
  rw [GaussianFoundations.Flag.zero_apply]; split
  · exact dist_of_le le_top
  · rw [dist_comm, dist_of_le bot_le, rk_bot, sub_zero]

theorem margin_le_dist (X : α) (t) : margin X ≤ dist X ((0 : GaussianFoundations.Flag α) t) := by rw [dist_zero_step]; split <;> simp [margin]

theorem mul_dist_step_le {k : ℕ} (e : Even k) (i : Integrable (· ^ k) y.law) (t) : |t| ^ k * dist (y t) ((0 : GaussianFoundations.Flag α) t) ≤ ∫ x, x ^ k ∂y.law := by
  refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg (.of_forall fun x => e.pow_nonneg x) i (|t| ^ k))
  have h {x : ℝ} (l : |t| ≤ |x|) : |t| ^ k ≤ x ^ k := by rw [← e.pow_abs x]; gcongr
  gcongr; rw [dist_zero_step, ← y.law_Ici, ← y.law_univ]; split_ifs with l
  · rw [← measureReal_compl measurableSet_Ici]
    exact measureReal_mono fun x m => h (abs_le_abs_of_nonpos l (le_of_not_ge m))
  · exact measureReal_mono fun x m => h (abs_le_abs_of_nonneg (le_of_not_ge l) m)

theorem dist_step_le (n : ‖y‖ ≤ b) (p : 0 < |t|) : dist (y t) ((0 : GaussianFoundations.Flag α) t) ≤ (b / |t|) ^ 2 := by
  rw [div_pow, le_div_iff₀' (by positivity)]
  exact (mul_dist_step_le even_two y.integrable_sq t).trans (y.norm_sq ▸ pow_le_pow_left₀ (Real.sqrt_nonneg _) n 2)

theorem dist_step_le_cap (n : ‖y‖ ≤ b) (p : 0 < R) (h : R ≤ |t|) : dist (y t) ((0 : GaussianFoundations.Flag α) t) ≤ (b / R) ^ 2 * cap R t := by
  grw [dist_step_le n (p.trans_le h), ← pow_le_cap p h le_rfl, ← mul_pow, div_mul_div_cancel₀ p.ne']

theorem Size.dist_step_le (n : Size b y) (p : 0 < R) (h : R ≤ |t|) : dist (y t) ((0 : GaussianFoundations.Flag α) t) ≤ (b / R) ^ 4 * cap R t := by
  have := p.trans_le h
  grw [← pow_le_cap p h (k := 4) (by norm_num)]
  rw [← mul_pow, div_mul_div_cancel₀ p.ne', div_pow, le_div_iff₀' (by positivity)]
  exact (mul_dist_step_le (by decide) n.integral_le.1 t).trans n.integral_le.2

theorem margin_le_cap (one : rk (⊤ : α) = 1) (n : ‖y‖ ≤ b) (p : 0 < b) (t) : margin (y t) ^ (2 / 3 : ℝ) ≤ cap b t := by
  rcases le_total |t| b with h | h
  · rw [cap_eq_one p h]; exact Real.rpow_le_one (margin_nonneg _) ((margin_le_rk _).trans (one ▸ rk_mono le_top)) (by norm_num)
  · refine (Real.rpow_le_rpow (margin_nonneg _) ((margin_le_dist _ t).trans (dist_step_le n (p.trans_le h))) (by norm_num)).trans_eq ?_
    rw [cap_eq p h, ← Real.rpow_natCast_mul (by positivity)]; norm_num

theorem measurable_step {f : α → ℝ} (c : Continuous f) (y : GaussianFoundations.Flag α) : Measurable fun t => f (y t) :=
  measurable_of_isOpen fun _ o => y.measurableSet_step (o.preimage c)

theorem integral_margin_le (one : rk (⊤ : α) = 1) (n : ‖y‖ ≤ b) (p : 0 < b) :
    Integrable (fun t => margin (y t) ^ (2 / 3 : ℝ)) ∧ ∫ t, margin (y t) ^ (2 / 3 : ℝ) ≤ 8 * b :=
  have i : Integrable fun t => margin (y t) ^ (2 / 3 : ℝ) := (integrates_cap p).1.mono'
    ((measurable_step continuous_margin y).pow_const _).aestronglyMeasurable <| .of_forall fun t => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (margin_nonneg _) _)]; exact margin_le_cap one n p t
  ⟨i, Integrates.le ⟨i, rfl⟩ (integrates_cap p) (margin_le_cap one n p)⟩

structure Weighs (Q : α → Prop) (Φ : α → ℝ) (c : ℝ) (y : GaussianFoundations.Flag α) : Prop where
  ae : ∀ᵐ t, Q (y t)
  integrable : Integrable fun t => Φ (y t)
  le : ∫ t, Φ (y t) ≤ c

namespace Weighs

theorem mono (h : Weighs Q Φ c y) (l : c ≤ c') : Weighs Q Φ c' y := ⟨h.1, h.2, h.3.trans l⟩

theorem shift (h : Weighs Q Φ c y) (s) : Weighs Q Φ c (y.shift s) := by
  constructor <;> simp only [shift_apply]
  exacts [(measurePreserving_sub_right volume s).quasiMeasurePreserving.ae h.1, h.2.comp_sub_right s,
    (integral_sub_right_eq_self (fun t => Φ (y t)) s).trans_le h.3]

theorem smul (h : Weighs Q Φ c y) (p : 0 < t) : Weighs Q Φ (t * c) (t • y) := by
  constructor <;> simp only [GaussianFoundations.Flag.smul_apply y p]
  · simpa [div_eq_inv_mul] using (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero p.ne')).ae h.1
  · exact h.2.comp_div p.ne'
  · rw [Measure.integral_comp_div fun t => Φ (y t), abs_of_pos p]; exact mul_le_mul_of_nonneg_left h.3 p.le

end Weighs

structure Gauge (Q : α → Prop) (Φ : α → ℝ) : Prop where
  one : rk (⊤ : α) = 1
  lat : IsLat Q
  bot : Φ ⊥ = 0
  top : Φ ⊤ = 0
  closed (c : ℝ) : IsClosed {X | Q X ∧ Φ X ≤ c}
  submodular {X Y} : Q X → Q Y → Φ (X ⊓ Y) + Φ (X ⊔ Y) ≤ Φ X + Φ Y
  lower : ∃ C ≥ 0, ∀ X, Q X → 0 ≤ Φ X + C * margin X ^ (2 / 3 : ℝ)

theorem variance_inf_add_sup (y z : GaussianFoundations.Flag α) :
    ‖y ⊓ z‖ ^ 2 - (y ⊓ z).mean ^ 2 + (‖y ⊔ z‖ ^ 2 - (y ⊔ z).mean ^ 2) ≤ ‖y‖ ^ 2 - y.mean ^ 2 + (‖z‖ ^ 2 - z.mean ^ 2) := by
  have e : (y ⊓ z).law + (y ⊔ z).law = y.law + z.law := ext_tail _ _ fun t => by
    rw [measureReal_add_apply, measureReal_add_apply]; simpa [add_comm] using rk_sup_add_inf (y t) (z t)
  have a := congrArg (∫ x, x ^ 2 ∂·) e
  have b : (y ⊓ z).mean + (y ⊔ z).mean = y.mean + z.mean := by
    simpa only [integral_add_measure (GaussianFoundations.Flag.integrable _) (GaussianFoundations.Flag.integrable _), mean] using congrArg (∫ x, x ∂·) e
  simp only [integral_add_measure (integrable_sq _) (integrable_sq _), ← GaussianFoundations.Flag.norm_sq] at a
  rw [eq_sub_of_add_eq' b]
  nlinarith [mean_mono (inf_le_left : y ⊓ z ≤ y), mean_mono (inf_le_right : y ⊓ z ≤ z)]

namespace Gauge
variable (G : Gauge Q Φ)
include G

theorem zero : Weighs Q Φ 0 0 := by
  have e t : Φ ((0 : GaussianFoundations.Flag α) t) = 0 := by rw [GaussianFoundations.Flag.zero_apply]; split; exacts [G.top, G.bot]
  exact ⟨.of_forall fun t => by rw [GaussianFoundations.Flag.zero_apply]; split; exacts [G.lat.top, G.lat.bot], by simp only [e]; simp, by simp only [e]; simp⟩

theorem smul (h : Weighs Q Φ c y) (p : 0 ≤ t) : Weighs Q Φ (t * c) (t • y) := by
  rcases p.eq_or_lt with rfl | p
  exacts [by simpa using G.zero, h.smul p]

theorem measurableSet (z : GaussianFoundations.Flag α) (a) : MeasurableSet {t | Q (z t) ∧ Φ (z t) ≤ a} := .of_compl (z.measurableSet_step (G.closed a).isOpen_compl)

theorem measurable (q : ∀ᵐ t, Q (z t)) : AEStronglyMeasurable fun t => Φ (z t) :=
  AEMeasurable.aestronglyMeasurable <| NullMeasurable.aemeasurable <| measurable_of_Iic (δ := NullMeasurableSpace ℝ volume) fun a =>
    (G.measurableSet z a).nullMeasurableSet.congr (q.mono fun _ q => propext (and_iff_right q))

theorem of_le {f : ℝ → ℝ} (i : Integrable f) (h : ∀ᵐ t, Q (y t) ∧ Φ (y t) ≤ f t) : Weighs Q Φ (∫ t, f t) y := by
  obtain ⟨C, -, low⟩ := G.lower
  obtain ⟨q, l⟩ := eventually_and.1 h
  have := integrable_of_le_of_le (G.measurable q) (q.mono fun t p => neg_le_iff_add_nonneg.2 (low _ p)) l
    ((integral_margin_le G.one (le_max_left ‖y‖ 1) (by positivity)).1.const_mul C).neg i
  exact ⟨q, this, integral_mono_ae this i l⟩

theorem of_closure (p : 0 < b) (n : ‖z‖ ≤ b) (h : z ∈ closure {y | Weighs Q Φ c y ∧ ‖y‖ ≤ b}) : Weighs Q Φ c z := by
  classical
  obtain ⟨C, C0, low⟩ := G.lower
  obtain ⟨y, m, lim⟩ := exists_ae_tendsto h
  have u := (integrates_cap p).mul C
  have nn {y : GaussianFoundations.Flag α} (n : ‖y‖ ≤ b) (q : ∀ᵐ t, Q (y t)) : 0 ≤ᵐ[volume] fun t => Φ (y t) + C * cap b t :=
    q.mono fun t q => (low _ q).trans (by dsimp only; grw [margin_le_cap G.one n p t])
  let F (t : ℝ) (X : α) : ℝ≥0∞ := if Q X then .ofReal (Φ X + C * cap b t) else ∞
  have lsc t : LowerSemicontinuous (F t) := lowerSemicontinuous_iff_isClosed_preimage.2 fun a => by
    rcases eq_or_ne a ∞ with rfl | f
    · simp
    · convert G.closed (a.toReal - C * cap b t) using 1; ext X
      by_cases q : Q X <;> simp [F, q, f, ENNReal.ofReal_le_iff_le_toReal f, le_sub_iff_add_le]
  have eq {y : GaussianFoundations.Flag α} (q : ∀ᵐ t, Q (y t)) : (fun t => F t (y t)) =ᵐ[volume] fun t => .ofReal (Φ (y t) + C * cap b t) :=
    q.mono fun _ q => by simp [F, q]
  have j k := Integrates.add ⟨(m k).1.2, rfl⟩ u
  have key : ∫⁻ t, F t (z t) ≤ .ofReal (c + C * (8 * b)) := by
    refine (lintegral_mono_ae (lim.mono fun t l => ((lsc t).le_liminf _).trans (liminf_le_liminf_of_le l))).trans <|
      (lintegral_liminf_le' (u := atTop) fun k => (j k).1.aemeasurable.ennreal_ofReal.congr (eq (m k).1.1).symm).trans
        (liminf_le_of_frequently_le' (.of_forall fun k => ?_))
    rw [lintegral_congr_ae (eq (m k).1.1), ← ofReal_integral_eq_lintegral_ofReal (j k).1 (nn (m k).2 (m k).1.1), (j k).2]; grw [(m k).1.3]
  have mq : MeasurableSet {t | Q (z t)} := by
    convert MeasurableSet.iUnion fun k : ℕ => G.measurableSet z k using 1; ext; simp [exists_nat_ge]
  have q : ∀ᵐ t, Q (z t) := by
    have : ∫⁻ t, {t | Q (z t)}ᶜ.indicator (fun _ => ∞) t ≤ _ := le_trans (lintegral_mono fun t => by by_cases q : Q (z t) <;> simp [F, q]) key
    by_contra k; rw [lintegral_indicator_const mq.compl, ENNReal.top_mul k] at this; simp at this
  rw [lintegral_congr_ae (eq q)] at key
  have i : Integrable fun t => Φ (z t) + C * cap b t :=
    ⟨(G.measurable q).add u.1.1, (hasFiniteIntegral_iff_ofReal (nn n q)).2 (key.trans_lt ENNReal.ofReal_lt_top)⟩
  have k := (Integrates.sub ⟨i, rfl⟩ u).congr (fun _ => add_sub_cancel_right ..) rfl
  rw [← ofReal_integral_eq_lintegral_ofReal i (nn n q),
    ENNReal.ofReal_le_ofReal_iff (by linarith [integral_nonneg_of_ae (nn (m 0).2 (m 0).1.1), (j 0).2, (m 0).1.3])] at key
  exact ⟨q, k.1, by linarith [k.2]⟩

theorem fold (h : Weighs Q Φ c y) (k : Weighs Q Φ c' z) : ∃ a, Weighs Q Φ a (y ⊓ z) ∧ Weighs Q Φ (c + c' - a) (y ⊔ z) := by
  obtain ⟨C, -, low⟩ := G.lower
  have s := Integrates.add ⟨h.2, rfl⟩ ⟨k.2, rfl⟩
  have a := G.of_le (y := y ⊓ z) (s.1.add ((integral_margin_le G.one (le_max_left ‖y ⊔ z‖ 1) (by positivity)).1.const_mul C)) <| by
    filter_upwards [h.1, k.1] with t p q
    exact ⟨G.lat.inf p q, by simp only [Pi.add_apply, GaussianFoundations.Flag.inf_apply, GaussianFoundations.Flag.sup_apply]; linarith [low _ (G.lat.sup p q), G.submodular p q]⟩
  have u := s.sub ⟨a.2, rfl⟩
  refine ⟨_, ⟨a.1, a.2, le_rfl⟩, (G.of_le u.1 ?_).mono (by linarith [u.2, h.3, k.3])⟩
  filter_upwards [h.1, k.1] with t p q using ⟨G.lat.sup p q, le_sub_iff_add_le'.2 (G.submodular p q)⟩

theorem add [CompleteSpace α] (h : Weighs Q Φ c y) (k : Weighs Q Φ c' z) : Weighs Q Φ (c + c') (y + z) := by
  obtain ⟨V, hV⟩ : ∃ V : GaussianFoundations.Flag α → ℝ, ∀ y, V y = ‖y‖ ^ 2 - y.mean ^ 2 := ⟨_, fun _ => rfl⟩
  have sh (y : GaussianFoundations.Flag α) s : V (y.shift s) = V y := by rw [hV, hV, norm_shift_sq, mean_shift, G.one]; ring
  have nn (y : GaussianFoundations.Flag α) : 0 ≤ V y := by rw [← sh y (-y.mean), hV, mean_shift, G.one]; simp [sq_nonneg]
  refine G.of_closure (b := max (max ‖y + z‖ 1) (2 * √(V y + V z + (|(y + z).mean| + 1) ^ 2))) (by positivity) (by simp)
    (Metric.mem_closure_iff.2 fun ε p => ?_)
  obtain ⟨a, b, ⟨e, v, s, i, j⟩, d⟩ := exists_fold (y := y) (z := z)
    (p := fun a b => a + b = y + z ∧ V a + V b ≤ V y + V z ∧ ∃ s, Weighs Q Φ s a ∧ Weighs Q Φ (c + c' - s) b)
    (fun a b t ⟨e, v, s, i, j⟩ => ⟨by simp [shift_add, add_shift, GaussianFoundations.Flag.inf_add_sup, e], le_trans (by simpa only [sh, ← hV] using variance_inf_add_sup a b) v,
      have ⟨r, i, j⟩ := G.fold i j; ⟨r, i.shift _, (j.shift _).mono (by linarith)⟩⟩) ⟨rfl, le_rfl, c, h, by simpa⟩ (lt_min p one_pos)
  wlog l : 2 * s ≤ c + c' generalizing a b s
  · exact this b a (by rwa [dist_comm]) (by rwa [add_comm]) (by rwa [add_comm]) _ j (by simpa) (by linarith)
  have near : dist (y + z) (a + a) < min ε 1 := by rw [← e, add_comm a]; exact (dist_add_le ..).trans_lt (by rwa [dist_comm])
  refine ⟨a + a, ⟨add_self a ▸ (i.smul two_pos).mono l, le_max_of_le_right ?_⟩, near.trans_le (min_le_left ..)⟩
  have m := abs_le.1 ((abs_mean_sub_le ..).trans (near.le.trans (min_le_right ..)))
  rw [mean_add a] at m
  have : a.mean ^ 2 ≤ (|(y + z).mean| + 1) ^ 2 := sq_le_sq' (by linarith [neg_abs_le (y + z).mean, abs_nonneg (y + z).mean])
    (by linarith [le_abs_self (y + z).mean, abs_nonneg (y + z).mean])
  have : ‖a‖ ≤ √(V y + V z + (|(y + z).mean| + 1) ^ 2) := Real.le_sqrt_of_sq_le (by linarith [hV a, nn b])
  linarith [GaussianFoundations.Flag.norm_add_le a a]

end Gauge

theorem exists_steps (one : rk (⊤ : α) = 1) (bot : Q ⊥) (top : Q ⊤) (n : ‖y‖ ≤ b) {δ : ℝ} (p : 0 < δ) (r : 0 < R)
    (h : ∀ a ∈ Icc (-R) (R + δ), ∃ t ∈ Ioc a (a + δ), Q (y t)) : ∃ z : GaussianFoundations.Flag α, z.IsFinite ∧ z.In Q ∧ dist y z ≤ 2 * δ + 8 * b ^ 2 / R := by
  choose! s m q using h
  let X (a : ℝ) : α := if a < -R then ⊤ else if R + δ < a then ⊥ else y (s a)
  obtain ⟨z, f, e⟩ := exists_stairs (X := fun k : ℤ => X (k * δ)) (a := ⌊-R / δ⌋ - 1) (b := ⌈(R + δ) / δ⌉ + 1) (antitone_int_of_succ_le fun k => by
      simp only [X, Int.cast_add, Int.cast_one, add_mul, one_mul]
      split_ifs <;> first | exact le_top | exact bot_le | (exfalso; linarith) | skip
      exact y.antitone ((m _ ⟨by linarith, by linarith⟩).2.trans (m _ ⟨by linarith, by linarith⟩).1.le))
    (ite_eq_left (by rw [← lt_div_iff₀ p]; push_cast; linarith [Int.floor_le (-R / δ)]))
    (by
      have : R + δ < (⌈(R + δ) / δ⌉ + 1 : ℤ) * δ := by rw [← div_lt_iff₀ p]; push_cast; linarith [Int.le_ceil ((R + δ) / δ)]
      exact (ite_eq_right (by linarith)).trans (ite_eq_left this)) p
  refine ⟨z, f, fun t => ?_, ((integrates_dist y z).le ((integrates_rk_sub y (y.shift (-(2 * δ)))).add ((integrates_cap r).mul ((b / R) ^ 2)))
    fun t => ?_).trans_eq ?_⟩
  · simp only [e, X]; split_ifs; exacts [top, bot, q _ ⟨by linarith, by linarith⟩]
  · have l : t ≤ ⌈t / δ⌉ * δ := (div_le_iff₀ p).1 (Int.le_ceil _)
    have u : (⌈t / δ⌉ - 1) * δ < t := (lt_div_iff₀ p).1 (by linarith [Int.ceil_lt_add_one (t / δ)])
    have a : 0 ≤ rk (y t) - rk (y (t + 2 * δ)) := sub_nonneg.2 (rk_mono (y.antitone (by linarith)))
    simp only [e, X, shift_apply, sub_neg_eq_add]; split_ifs
    · refine le_add_of_nonneg_of_le a ?_
      simpa [GaussianFoundations.Flag.zero_apply, show t ≤ 0 by linarith] using dist_step_le_cap n r (t := t) (by linarith [neg_le_abs t])
    · refine le_add_of_nonneg_of_le a ?_
      simpa [GaussianFoundations.Flag.zero_apply, show ¬t ≤ 0 by linarith] using dist_step_le_cap n r (t := t) (by linarith [le_abs_self t])
    · obtain ⟨i, j⟩ := m (⌈t / δ⌉ * δ) ⟨by linarith, by linarith⟩
      refine le_add_of_le_of_nonneg ?_ (mul_nonneg (sq_nonneg _) (cap_pos ..).le)
      rw [dist_comm, dist_of_le (y.antitone (by linarith))]; gcongr; linarith
  · rw [mean_shift, one]; field_simp; ring

end FiniteCoverTheory.Cost
