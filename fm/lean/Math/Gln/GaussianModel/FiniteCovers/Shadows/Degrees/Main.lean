import Gln.GaussianModel.FiniteCovers.Shadows.Degrees.Heights
import Gln.GaussianModel.FiniteCovers.Averages.AveragesOverPlaces
import Gln.GaussianModel.Foundations.Motives.Averages.Bundle
import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Flatness
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

noncomputable section
namespace FiniteCoverTheory.Shadows
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Galois GaussianFoundations.Sheaf GaussianFoundations.Places GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Set Filter Topology
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {Ω : SubField L} {P : Probe L Z} {A y : L.SubspaceFlag} {m m' : Z → L.SubspaceFlag} {a b : ℝ}

namespace Raise

theorem apply_eq_sum {α β : Type*} [MeasurableSpace α] (f : SimpleFunc α β) (φ : β → ℝ) (x) :
    φ (f x) = ∑ b ∈ f.range, (f ⁻¹' {b}).indicator (fun _ => 1) x * φ b := by classical simp [indicator_apply]

theorem galois_of_tendsto {f : ℕ → L.Place → ℝ} {g} (h : ∀ n, P.Galois (f n)) (t : ∀ v, Tendsto (f · v) atTop (𝓝 (g v))) : P.Galois g := by
  choose k m e using h
  refine ⟨fun z => limsup (k · z) atTop, .limsup m, (ae_all_iff.2 e).mono fun v e => ?_⟩
  simp only [← e]; exact (t v).limsup_eq.symm

theorem abs_response_sub_response_le (v a) (y y' z z' : L.SubspaceFlag) : |response v a y z - response v a y' z'| ≤ d2 y y' * ‖z‖ + ‖y'‖ * d2 z z' :=
  (abs_sub_le _ (response v a y' z) _).trans <| add_le_add
    ((abs_rampPairing_sub_left ..).trans (mul_le_mul_of_nonneg_right (rampDist_le_l2Dist ..) (Real.sqrt_nonneg _))) (abs_rampPairing_sub_right ..)

theorem response_indicator_bot (v a) (y : L.SubspaceFlag) : response v a y (ind ⊥) = 0 := by
  have : ‖(ind ⊥ : L.SubspaceFlag)‖ ^ 2 = 0 := by rw [← pair_self, pair_ind, meanOn_bot]
  simpa [sq_eq_zero_iff.1 this] using abs_rampPairing_le v a y (ind ⊥)

theorem tendsto_rampPairing {x z : ℕ → L.SubspaceFlag} (s : Converges x atTop y) (t : Converges z atTop A) (v a) :
    Tendsto (fun n => response v a (x n) (z n)) atTop (𝓝 (response v a y A)) :=
  tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg) (fun _ => abs_response_sub_response_le ..) <| by
    simpa using (Tendsto.mul s t.norm).add (Tendsto.const_mul ‖y‖ t)

theorem galois_ind (o : P.Over Ω) (h : Closure Ω) (s : y.Simple) (n : y.In (Neutral ·)) {X : L.Sub Unit} (x : Ω X) :
    P.Galois fun v => response v (order P.J v) y (ind X) := by
  choose Y alg bdl d using fun n : ℕ => h.dense x (Nat.one_div_pos_of_nat (n := n))
  have t : Converges (fun n => ind (Y n)) atTop (ind X) := by
    simpa [Converges, d2_ind, dist_comm] using (squeeze_zero (fun _ => dist_nonneg) (fun n => (d n).le) tendsto_one_div_add_atTop_nhds_zero_nat).sqrt
  refine galois_of_tendsto (fun i => ?_) fun v => tendsto_rampPairing (.const y) t v _
  obtain ⟨T, b, f⟩ := RampLaws.exists_fits (finite_singleton y) (by simpa using s)
  specialize f y rfl
  have m : P.sheaves Ω (sheaf (Y i) ⊓ rampSheaf P.J T b y) := Class.inf _ (P.sheaves_sheaf (alg i)) <| Class.finsetSup _ fun τ k =>
    Class.inf _ (P.sheaves_sheaf (h.const (n τ))) (P.isDiv_self.smul (sub_nonneg.2 (f.bound τ k).2)).sheaves
  refine ((o.galois m (add_pos f.pos f.pos)).sub (.const (b * rk (Y i)))).congr (P.ae_good.mono fun v g => ?_)
  rw [Probe.len, f.lenTo_eq g.hasOrder (bdl i), mul_div_cancel_left₀ _ g.pos.ne']; ring

theorem galois_flag (o : P.Over Ω) (h : Closure Ω) (n : y.In (Neutral ·)) (alg : A.In (Ω ·)) : P.Galois fun v => response v (order P.J v) y A := by
  obtain ⟨x, s, j⟩ := exists_bounded y
  obtain ⟨z, t, k⟩ := exists_bounded A
  refine galois_of_tendsto (fun i => ?_) fun v => tendsto_rampPairing s t v _
  obtain ⟨fin, ⟨a, b, l, sc⟩, -, mem⟩ := k i
  have neutral := (j i).2.2.2 Neutral n
  let f : SimpleFunc ℝ (L.Sub Unit) := ⟨z i, fun X => ((z i).measurableSet_step (isOpen_compl_singleton (x := X))).of_compl, fin⟩
  have g : P.Galois fun v => ∑ X ∈ f.range, (∫ t in Ioc a b, (f ⁻¹' {X}).indicator (fun _ => 1) t) * response v (order P.J v) (x i) (ind X) :=
    .sum (f.forall_mem_range.2 fun t => .mul (.const _) (galois_ind o h ((j i).1.simple fun t => (neutral t).1) neutral (mem Ω.toClass alg t)))
  refine (g.add (.const (a * (x i).mean))).congr (.of_forall fun v => ?_)
  have e : ∫ t in Ioc a b, response v (order P.J v) (x i) (ind (f t)) = _ :=
    (integral_steps (φ := fun X => response v (order P.J v) (x i) (ind X)) (integrates_rampPairing v _ (x i) (z i)) l sc (response_indicator_bot ..)).2
  simp only [apply_eq_sum f fun X => response v (order P.J v) (x i) (ind X)] at e
  rw [integral_finsetSum _ fun X _ => ((integrable_const _).indicator (f.measurableSet_fiber X)).mul_const _] at e
  simp only [integral_mul_const] at e
  linarith

variable (P) in
def markedPlaces : MarkedPlaceFamily L L.Place where
  μ := P.μ
  place v := v
  order := order P.J
  scale := 1
  pos := one_pos
  measurable_place := measurable_id
  measurable_order := measurable_order _
  regular := P.ae_good.mono fun _ g => ⟨g.regular, g.pos⟩
  integralStrengthLeBudget {δ} _ p i := by
    rw [div_one, ofReal_integral_eq_lintegral_ofReal i (.of_forall p)]
    refine (lintegral_withDensity_le_lintegral_mul _ (measurable_order _).ennreal_ofReal _).trans (lintegral_mono fun v => ?_)
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (order_nonneg ..)]
    by_cases e : order P.J v = 0
    · simp [e]
    · rw [mul_div_cancel₀ _ e]

variable (P) in
def total (m : Z → L.SubspaceFlag) (y : L.SubspaceFlag) : ℝ := ∫ v, response v (order P.J v) (m (P.ζ v)) y ∂P.μ

variable (P) in
theorem integrable_rampPairing (k : BddFlags m) (y : L.SubspaceFlag) : Integrable (fun v => response v (order P.J v) (m (P.ζ v)) y) P.μ :=
  (markedPlaces P).integrable_resp (k.comp P.measurable) y

variable (P) in
theorem abs_total_sub (k : BddFlags m) (k' : BddFlags m') (y z : L.SubspaceFlag) :
    |total P m y - total P m' z| ≤ (∫ v, d2 (m (P.ζ v)) (m' (P.ζ v)) ∂P.μ) * ‖y‖ + (∫ v, ‖m' (P.ζ v)‖ ∂P.μ) * d2 y z := by
  have i := (((k.d2 k').comp P.measurable).integrable (μ := P.μ)).mul_const ‖y‖
  have j := ((k'.norm.comp P.measurable).integrable (μ := P.μ)).mul_const (d2 y z)
  rw [total, total, ← integral_sub (integrable_rampPairing P k y) (integrable_rampPairing P k' z), ← integral_mul_const, ← integral_mul_const, ← integral_add i j]
  exact norm_integral_le_of_norm_le (G := ℝ) (i.add j) (.of_forall fun v => abs_response_sub_response_le ..)

theorem simple_le (o : P.Over Ω) (h : Closure Ω) (g : SimpleFunc Z L.SubspaceFlag) (k : BddFlags g) (fin : ∀ z, (g z).IsFinite) (n : ∀ z, (g z).In (Neutral ·))
    (l : a ≤ b) (s : A.LawSupportedIn (Icc a b)) (f : A.height ≠ ∞) : total P g A - total P g (shade Ω A) ≤ A.height.toReal - (shade Ω A).height.toReal := by
  obtain ⟨T, c, fits⟩ := RampLaws.exists_fits g.finite_range (forall_mem_range.2 fun z => (fin z).simple fun t => (n z t).1)
  rw [forall_mem_range] at fits
  have c0 := (add_pos (fits 1).pos (fits 1).pos).le
  choose V p e using fun y => P.part (g.measurableSet_fiber y)
  have q (y) := smul_nonneg c0 (p y)
  have key {X : L.Sub Unit} (x : Bdl X) := Motives.Averages.height_finsetInf (I := g.range) (F := fun y => rampSheaf (V y) T c y) q (fun y z ne => by
    refine (integral_order (le_inf (q y) (q z))).symm.trans (integral_eq_zero_of_ae ?_)
    filter_upwards [order_inf (q y) (q z), order_smul (p y) c0, order_smul (p z) c0, e y, e z] with v a b c d e
    have := mul_nonneg c0 (order_nonneg P.J v)
    rw [a, b, c, d, e]
    by_cases i : g (P.ζ v) = y <;> by_cases j : g (P.ζ v) = z <;> first | exact (ne (i.symm.trans j)).elim | simp [indicator, i, j, ne, ne.symm, this])
    (g.forall_mem_range.2 fun z => (fits z).ideal_le (p _) le_rfl) x
  have sum (z : L.SubspaceFlag) : total P g z = ∑ y ∈ g.range, ∫ v, order (V y) v * response v (order (V y) v) y z := by
    rw [total, integral_weight, ← integral_finsetSum _ fun y _ => (integrable_order (V y)).mul_bdd
      (measurable_id'.response (measurable_order (V y))).aestronglyMeasurable (.of_forall fun v => abs_rampPairing_le v _ y z)]
    refine integral_congr_ae ((g.range.eventually_all.2 fun y _ => e y).mono fun v e => ?_)
    beta_reduce
    rw [Finset.sum_eq_single_of_mem _ (g.mem_range_self (P.ζ v)) fun y i ne => by simp [e y i, ne.symm]]
    simp [e _ (g.mem_range_self _)]
  let C := ∑ y ∈ g.range, c * ddeg (V y)
  have gain := (markedPlaces P).isGain (k.comp P.measurable)
  have int {y : L.SubspaceFlag} (s : y.LawSupportedIn (Icc a b)) :
      ∫ τ in a..b, (C * rk (y τ) - total P g (ind (y τ))) = C * y.mean - total P g y - a * (C - ∫ v, (g (P.ζ v)).mean ∂P.μ) := by
    rw [intervalIntegral.integral_of_le l]
    refine (integral_steps (φ := fun X => C * rk X - total P g (ind X))
      (((y.integrates_mean.mul C).sub ((markedPlaces P).integrates_resp (k.comp P.measurable) y)).congr (fun t => ?_) rfl) l s (by simp [total, rk_bot, response_indicator_bot])).2
    split_ifs <;> simp [total, markedPlaces, MarkedPlaceFamily.resp]; ring
  have i := o.shade_le h (F := g.range.inf fun y => rampSheaf (V y) T c y) (g := fun X => C * rk X - total P g (ind X))
    (Class.finsetInf _ <| g.forall_mem_range.2 fun z => Class.finsetSup _ fun τ i => Class.inf _ (P.sheaves_sheaf (h.const (n z τ)))
      ((Probe.isDiv_part (g.measurableSet_fiber _) (p _) (e _)).smul (sub_nonneg.2 ((fits z).bound τ i).2)).sheaves)
    (RampLaws.sat_of_ideal_le (key Bdl.top).1) ((continuous_const.mul continuous_rk).sub gain.continuous) (fun X x => by
      rw [(key x).2, sum, Finset.sum_mul, ← Finset.sum_sub_distrib, add_right_inj]
      exact Finset.sum_congr rfl (g.forall_mem_range.2 fun z => Motives.Averages.height_rampSheaf (p _) (fits z) x)) l s f
  rw [int s, int (shade_lawSupportedIn_Icc s), mean_shade] at i
  linarith

theorem bounded_le (o : P.Over Ω) (h : Closure Ω) (k : BddFlags m) (n : ∀ z, (m z).In (Neutral ·)) (l : a ≤ b) (s : A.LawSupportedIn (Icc a b))
    (f : A.height ≠ ∞) : total P m A - total P m (shade Ω A) ≤ A.height.toReal - (shade Ω A).height.toReal := by
  have bdd (g : SimpleFunc Z L.SubspaceFlag) : BddFlags g := ⟨(g.map Sq.mk).stronglyMeasurable, (g.map (‖·‖)).exists_forall_le⟩
  have lim {m : Z → L.SubspaceFlag} (k : BddFlags m) {g : ℕ → SimpleFunc Z L.SubspaceFlag} (t : Tendsto (fun n => ∫ v, d2 (g n (P.ζ v)) (m (P.ζ v)) ∂P.μ) atTop (𝓝 0)) (y) :
      Tendsto (fun n => total P (g n) y) atTop (𝓝 (total P m y)) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun _ => abs_total_sub P (bdd _) k y y) (by simpa using t.mul_const ‖y‖))
  obtain ⟨g, t⟩ := SlidingFunctions.Averages.exists_samples k P.μ P.measurable
  have t := lim k (g := fun n => (g n).map m) t
  refine le_of_tendsto' ((t _).sub (t _)) fun i => ?_
  choose y fin d _ _ mem using fun (j : ℕ) z => exists_isFinite (m z) (Nat.one_div_pos_of_nat (n := j))
  have t := lim (bdd ((g i).map m)) (g := fun j => (g i).map (y j)) <|
    squeeze_zero_norm (fun j => norm_integral_le_of_norm_le_const (.of_forall fun v => (Real.norm_of_nonneg (d2_nonneg ..)).trans_le (d j _)))
      (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (P.μ.real univ))
  exact le_of_tendsto' ((t _).sub (t _)) fun j =>
    simple_le o h _ (bdd _) (fun _ => fin ..) (fun _ => mem _ _ _ (isLat_class Neutral) (n _)) l s f

theorem total_le (o : P.Over Ω) (h : Closure Ω) (k : BddFlags m) (n : ∀ z, (m z).In (Neutral ·)) (f : A.height ≠ ∞) :
    total P m A - total P m (shade Ω A) ≤ A.height.toReal - (shade Ω A).height.toReal := by
  obtain ⟨z, t, j⟩ := exists_bounded A
  have lim {z : ℕ → L.SubspaceFlag} {y} (t : Converges z atTop y) : Tendsto (fun n => total P m (z n)) atTop (𝓝 (total P m y)) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun _ => abs_total_sub P k k ..) (by simpa using Tendsto.const_mul _ t))
  rw [le_sub_comm]
  refine le_of_forall_gt_imp_ge_of_dense fun C c => ?_
  have e : ∀ᶠ i in atTop, (shade Ω (z i)).height ≠ ∞ ∧ (shade Ω (z i)).height.toReal ≤ C := by
    filter_upwards [(((lim t).sub (lim (converges_shade Ω t))).const_sub _).eventually_lt_const c] with i e
    obtain ⟨-, ⟨a, b, l, s⟩, low, -⟩ := j i
    exact ⟨ne_top_of_le_ne_top f ((h.height_shade_le _).trans low), by
      linarith [bounded_le o h k n l s (ne_top_of_le_ne_top f low), ENNReal.toReal_mono f low]⟩
  have p : 0 ≤ C := e.exists.elim fun _ l => ENNReal.toReal_nonneg.trans l.2
  exact ENNReal.toReal_le_of_le_ofReal p
    (height_le_of_tendsto (converges_shade Ω t).tendsto (e.mono fun _ l => (ENNReal.le_ofReal_iff_toReal_le l.1 p).2 l.2))

theorem mixture_le {α β I : Type*} [MeasurableSpace α] [B : MeasurableSpace β] {μ : Measure α} [IsFiniteMeasure μ] {ζ : α → β} (z : Measurable ζ)
    {C : Set (α → ℝ)} {Δ R : ℝ} (zero : 0 ∈ C) (glue : ∀ U, MeasurableSet U → ∀ f ∈ C, ∀ g ∈ C, (ζ ⁻¹' U).indicator f + (ζ ⁻¹' U)ᶜ.indicator g ∈ C)
    (h : ∀ f ∈ C, Integrable f μ ∧ ∫ x, f x ∂μ ≤ Δ) {s : Finset I} {κ : I → β → ℝ} {f : I → α → ℝ} (m : ∀ i, f i ∈ C) (j : ∀ i, Measurable (κ i))
    (p : ∀ i z, 0 ≤ κ i z) (price : ∀ z, ∑ i ∈ s, κ i z ≤ R) (R0 : 0 ≤ R) : ∑ i ∈ s, ∫ x, κ i (ζ x) * f i x ∂μ ≤ R * Δ := by
  classical
  have best (t : Finset I) : ∃ g ∈ C, ∀ᵐ x ∂μ, 0 ≤ μ[g | B.comap ζ] x ∧ ∀ i ∈ t, μ[f i | B.comap ζ] x ≤ μ[g | B.comap ζ] x := by
    induction t using Finset.induction with
    | empty => exact ⟨0, zero, by simp⟩
    | insert i t _ ih =>
      obtain ⟨g, c, l⟩ := ih
      have k : MeasurableSet[B.comap ζ] {x | μ[f i | B.comap ζ] x ≤ μ[g | B.comap ζ] x} :=
        stronglyMeasurable_condExp.measurableSet_le stronglyMeasurable_condExp
      obtain ⟨U, u, e⟩ := id k
      refine ⟨_, glue U u g c _ (m i), ?_⟩
      rw [e]
      filter_upwards [l, condExp_add ((h g c).1.indicator (z.comap_le _ k)) ((h _ (m i)).1.indicator (z.comap_le _ k.compl)) (B.comap ζ),
        condExp_indicator (h g c).1 k, condExp_indicator (h _ (m i)).1 k.compl] with x l a b c
      rw [a, Pi.add_apply, b, c]
      simp only [indicator_apply, mem_compl_iff, mem_ofPred_eq, Finset.forall_mem_insert]
      clear * - l; grind
  obtain ⟨g, c, l⟩ := best s
  have int {i} (k : i ∈ s) {g : α → ℝ} (h : Integrable g μ) : Integrable (fun x => κ i (ζ x) * g x) μ :=
    h.bdd_mul ((j i).comp z).aestronglyMeasurable (.of_forall fun x =>
      (Real.norm_of_nonneg (p ..)).trans_le ((Finset.single_le_sum (fun i _ => p i (ζ x)) k).trans (price _)))
  calc _ = ∑ i ∈ s, ∫ x, κ i (ζ x) * μ[f i | B.comap ζ] x ∂μ := Finset.sum_congr rfl fun i k => (integral_condExp z.comap_le).symm.trans <|
        integral_congr_ae (condExp_mul_of_stronglyMeasurable_left ((j i).comp (comap_measurable ζ)).stronglyMeasurable (int k (h _ (m i)).1) (h _ (m i)).1)
    _ ≤ ∫ x, R * μ[g | B.comap ζ] x ∂μ := by
        rw [← integral_finsetSum _ fun i k => int k integrable_condExp]
        refine integral_mono_ae (integrable_finsetSum _ fun i k => int k integrable_condExp) (integrable_condExp.const_mul R) (l.mono fun x l => ?_)
        refine (Finset.sum_le_sum fun i k => mul_le_mul_of_nonneg_left (l.2 i k) (p ..)).trans ?_
        rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (price _) l.1
    _ ≤ _ := by rw [integral_const_mul, integral_condExp z.comap_le]; exact mul_le_mul_of_nonneg_left (h g c).2 R0

end Raise

theorem Probe.Over.galois_response_order (o : P.Over Ω) (h : Closure Ω) (k : SqMeasurable m) (n : ∀ z, (m z).In (Neutral ·)) (alg : A.In (Ω ·)) :
    P.Galois fun v => response v (order P.J v) (m (P.ζ v)) A := by
  obtain ⟨g, t⟩ := k
  have t (z) := Raise.converges_shade (Integers.constants L) ((converges_iff (y := fun n => (g n z).1)).2 (t z))
  simp only [fun z => shade_eq_self (Ω := Integers.constants L) (n z)] at t
  refine Raise.galois_of_tendsto (fun i => ?_) fun v => Raise.tendsto_rampPairing (t (P.ζ v)) (.const A) v _
  exact .congr (.sum fun y _ => .mul ⟨_, measurable_const.indicator ((g i).measurableSet_fiber y), .of_forall fun _ => rfl⟩
    (Raise.galois_flag o h (shade_mem (Ω := Integers.constants L)) alg))
      (.of_forall fun v => Raise.apply_eq_sum (g i) (fun y => response v (order P.J v) (shade (Integers.constants L) y.1) A) (P.ζ v))

theorem Probe.Over.gain_le (o : P.Over Ω) (h : Closure Ω) {I : Type} {s : Finset I} {κ : I → Z → ℝ} {m : I → Z → L.SubspaceFlag} {R : ℝ}
    (j : ∀ i, Measurable (κ i)) (p : ∀ i z, 0 ≤ κ i z) (price : ∀ z, ∑ i ∈ s, κ i z ≤ R) (k : ∀ i, BddFlags (m i))
    (n : ∀ i z, (m i z).In (Neutral ·)) (f : A.height ≠ ∞) :
    ∑ i ∈ s, ∫ v, κ i (P.ζ v) * response v (order P.J v) (m i (P.ζ v)) A ∂P.μ - R * A.height.toReal ≤
      ∑ i ∈ s, ∫ v, κ i (P.ζ v) * response v (order P.J v) (m i (P.ζ v)) (shade Ω A) ∂P.μ - R * (shade Ω A).height.toReal := by
  classical
  let D (m : Z → L.SubspaceFlag) (v) := response v (order P.J v) (m (P.ζ v)) A - response v (order P.J v) (m (P.ζ v)) (shade Ω A)
  have key := Raise.mixture_le (μ := P.μ) P.measurable (C := D '' {m | BddFlags m ∧ ∀ z, (m z).In (Neutral ·)}) (f := fun i => D (m i))
    (Δ := A.height.toReal - (shade Ω A).height.toReal)
    ⟨fun _ => 0, ⟨.const 0, fun _ => GaussianFoundations.Flag.height_eq_zero.1 height_zero⟩, by ext; simp [D]⟩ (by
      rintro U u _ ⟨m, k, rfl⟩ _ ⟨m', k', rfl⟩
      refine ⟨fun z => if z ∈ U then m z else m' z, ⟨.ite u k.1 k'.1, fun z => ?_⟩, funext fun v => ?_⟩
      · beta_reduce; split; exacts [k.2 z, k'.2 z]
      · by_cases i : P.ζ v ∈ U <;> simp [D, i]) (by
      rintro _ ⟨m, k, rfl⟩
      have i := Raise.integrable_rampPairing P k.1
      exact ⟨(i _).sub (i _), (integral_sub (i _) (i _)).trans_le (Raise.total_le o h k.1 k.2 f)⟩)
    (fun i => ⟨_, ⟨k i, n i⟩, rfl⟩) j p price ((Finset.sum_nonneg fun i _ => p i 1).trans (price 1))
  have int {i} (h : i ∈ s) (y) := (Raise.integrable_rampPairing P (k i) y).bdd_mul (f := fun v => κ i (P.ζ v)) ((j i).comp P.measurable).aestronglyMeasurable
    (.of_forall fun v => (Real.norm_of_nonneg (p ..)).trans_le ((Finset.single_le_sum (fun i _ => p i (P.ζ v)) h).trans (price _)))
  simp only [D, mul_sub] at key
  rw [Finset.sum_congr rfl fun i h => integral_sub (int h _) (int h _), Finset.sum_sub_distrib] at key
  linarith

end FiniteCoverTheory.Shadows
