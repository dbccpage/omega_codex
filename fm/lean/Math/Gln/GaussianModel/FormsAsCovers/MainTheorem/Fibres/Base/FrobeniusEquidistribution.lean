import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Base.CrossingOrder
import Mathlib.MeasureTheory.Integral.Layercake

noncomputable section
namespace FormsAsCovers.Summit.Cover
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Graphs GaussianFoundations.Sheaf Lin.Sub FormsAsCovers.Close FormsAsCovers.Period.Fast LanglandsGroupTheory Filter Topology MeasureTheory Set
open FormsAsCovers.Graph.Base (Moves HasZeros)
open LanglandsGroupTheory.Primes (placesOf)
open GaussianFoundations.Ideles (DegOne pnorm)
open GaussianFoundations.Zeros (haar)

section
variable {Y : Flow} {θ y : Y} {f : Y → ℝ} {ε : ℝ}

theorem exists_ker (h : IsConj θ y) : ∃ g : Y.ker, g * θ * (g : Y)⁻¹ = y := by
  obtain ⟨g, rfl⟩ := isConj_iff.1 h
  exact ⟨⟨g * Y.real (-Y.pos g), show Y.pos _ = 0 by simp⟩, by dsimp only; rw [mul_assoc g, Y.real_comm]; group⟩

theorem isCompact_class (θ : Y) : IsCompact {y | IsConj θ y} := by
  convert isCompact_range (f := fun g : Y.ker => g * θ * (g : Y)⁻¹) (by fun_prop)
  exact Subset.antisymm (fun _ => exists_ker) fun _ ⟨g, e⟩ => isConj_iff.2 ⟨g, e⟩

theorem classMean_conj (h : IsConj θ y) : classMean f y = classMean f θ := by
  obtain ⟨g, rfl⟩ := exists_ker h
  simpa [classMean_eq, mul_assoc] using integral_mul_right_eq_self (μ := haar Y) (fun g => f (g * θ * (g : Y)⁻¹)) g

theorem near_classMean {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {F : X → Y} (meas : Measurable F)
    (h : ∀ (g : Y) K K', IsClosed K → IsClosed K' → (∀ y, IsConj θ y → y ∈ K ∨ y ∈ K') → 1 - ε ≤ μ.real {v | F v ∈ K} + μ.real {v | g * F v * g⁻¹ ∈ K'})
    (c : Continuous f) (range : ∀ y, f y ∈ Icc 0 1) : |integral μ (f <| F ·) - classMean f θ| ≤ 2 * ε := by
  have i {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {f : Y → ℝ} (c : Continuous f) (range : ∀ y, f y ∈ Icc 0 1) (F : X → Y) (m : Measurable F) :
    Integrable (f <| F ·) μ := .of_mem_Icc 0 1 (by fun_prop) (.of_forall fun _ => range _)
  suffices k : ∀ f : Y → ℝ, Continuous f → (∀ y, f y ∈ Icc 0 1) → integral μ (f <| F ·) ≤ classMean f θ + 2 * ε by
    have := k (1 - f ·) (by fun_prop) fun y => Icc.one_sub_mem (range y)
    rw [classMean_eq, integral_sub (by simp) (i μ c range F meas), integral_sub (by simp) (i _ c range _ (by fun_prop)), ← classMean_eq] at this
    exact abs_sub_le_iff.2 ⟨by linarith [k f c range], by simp at this; linarith⟩
  intro f c range
  have move (g : Y) : integral μ (f <| F ·) - ε ≤ integral μ fun v => f (g * F v * g⁻¹) := by
    have j (u : X → ℝ) : IntegrableOn (fun t => μ.real {v | t ≤ u v}) (Ioc 0 1) :=
      have k : Antitone fun t => μ.real {v | t ≤ u v} := fun _ _ l => measureReal_mono (fun _ => l.trans) (measure_ne_top μ _)
      (k.intervalIntegrable (μ := volume) (a := 0) (b := 1)).1
    rw [(i μ c range F meas).integral_eq_integral_Ioc_meas_le (M := 1) (.of_forall fun _ => (range _).1) (.of_forall fun _ => (range _).2),
      (i μ c range (g * F · * g⁻¹) (by fun_prop)).integral_eq_integral_Ioc_meas_le (M := 1) (.of_forall fun _ => (range _).1) (.of_forall fun _ => (range _).2)]
    refine le_trans (by rw [integral_sub' (j _) (by simp)]; simp) (integral_mono_ae ((j (f <| F ·)).integrable.sub (integrable_const ε)) (j _) ?_)
    filter_upwards [meas_le_ae_eq_meas_lt μ _ (f <| F ·)] with t e
    have a := h g {y | f y ≤ t} {y | t ≤ f y} (isClosed_le c continuous_const) (isClosed_le continuous_const c) fun _ _ => le_total _ t
    have b := probReal_compl_eq_one_sub (μ := μ) (s := {v | f (F v) ≤ t}) (measurableSet_le (by fun_prop) (by simp))
    simp only [compl_ofPred, not_le, Measure.real, mem_ofPred_eq, Pi.sub_apply, e] at a b ⊢; linarith
  have j := i ((haar Y).prod μ) c range (fun x => x.1 * F x.2 * (x.1 : Y)⁻¹) (by fun_prop)
  have m := meas (isCompact_class θ).measurableSet
  have a := h 1 _ ∅ (isCompact_class θ).isClosed isClosed_empty fun _ => .inl
  have b := (integral_mono (integrable_const _) j.integral_prod_left fun g => move g).trans ((integral_integral_swap j).trans_le
    (integral_mono j.integral_prod_right ((integrable_const (classMean f θ)).add ((integrable_const 1).indicator m.compl)) fun v => by
      refine (classMean_eq f (F v)).ge.trans ?_
      by_cases k : IsConj θ (F v)
      · exact (classMean_conj k).trans_le (le_add_of_nonneg_right (indicator_nonneg (by simp) _))
      refine le_add_of_nonneg_of_le (integral_nonneg fun _ => (range _).1) ?_
      rw [indicator_of_mem (by exact k), classMean_eq]
      simpa using integral_mono (i (haar Y) c range (fun g => g * F v * (g : Y)⁻¹) (by fun_prop)) (integrable_const 1) fun _ => (range _).2))
  rw [integral_add' (by simp) ((integrable_const 1).indicator m.compl), integral_indicator_const _ m.compl, probReal_compl_eq_one_sub m] at b
  simp [-isConj_iff] at a b; linarith

end

section
variable {L D : Lin} [World L] [Sheaves L] [Places L] [World D] [Sheaves D] [Places D] {Θ : Integers.Theta L} {Z : Flow} {N : Integers.Cover Θ Z} {V : L.Div}
  {ι : Type} [Fintype ι] {X Y : ι → L.Sub Unit} {δ r : ℝ} {g : Z}

theorem places_ext (φ : Ext L D) (p : 0 ≤ V) (one : ddeg V = 1) (x : ∀ i, Bdl (X i)) (y : ∀ i, Bdl (Y i)) :
    placesOf (order (φ.div V)) {v | ∃ i, dist (val v (φ (X i))) (val v (φ (Y i))) ≤ δ} = placesOf (order V) {v | ∃ i, dist (val v (X i)) (val v (Y i)) ≤ δ} := by
  have q := φ.div_nonneg p
  have i : Primes.IsImage (φ.toFieldEmbedding.toPartialFieldEmb ⊤) (order V) (order (φ.div V)) :=
    ⟨fun _ _ _ _ b => ⟨φ.bdl_iff.2 b, φ.ht_eq b⟩, ⟨order_nonneg _, (integral_order p).trans one⟩,
      ⟨order_nonneg _, by rw [integral_order q, φ.divisorDegree_div, one]⟩, fun f X t _ b n => by
      have := φ.lenAt_eq (t • V) f X
      rw [map_smul, lenAt_eq_lenMod _ (smul_nonneg n p) b, lenAt_eq_lenMod _ (smul_nonneg n q) (φ.bdl_iff.2 b)] at this
      exact (lenMod_congr (order_smul q n) _).symm.trans (this.trans (lenMod_congr (order_smul p n) _))⟩
  exact i.joint_law (fun i => ⟨trivial, x i⟩) (fun i => ⟨trivial, y i⟩) (s := {f | ∃ i, f i ≤ δ}) (by measurability)

variable [Integers.Large L] {F : Type} [Field F] [NumberField F] {Λ : Labels N F} (h : IsRational Λ V) (p : 0 ≤ V) (k : g ∈ Λ.group)
include h p k

theorem places_act (e : Z.pos g = 0) (x : ∀ i, N.field (X i) ∧ Bdl (X i)) (y : ∀ i, N.field (Y i) ∧ Bdl (Y i)) :
    placesOf (order V) {v | ∃ i, dist (val v (X i)) (val v (Y i)) < δ} ≤ placesOf (order V) {v | ∃ i, dist (val v (N.act g (X i))) (val v (N.act g (Y i))) ≤ δ} := by
  have d (i) := (N.act g).dist_eq (x i).1 (y i).1
  by_cases! l : ∃ i, dist (X i) (Y i) ≤ δ
  · exact measure_mono fun v _ => l.imp fun i l => ((val v).dist_le ..).trans ((d i).trans_le l)
  let t (i) := 1 - (rk (X i) + rk (Y i) + δ) / 2
  have key {X Y : ι → L.Sub Unit} (x : ∀ i, Bdl (X i)) (y : ∀ i, Bdl (Y i)) (l : ∀ i, δ < dist (X i) (Y i)) (r : ∀ i, t i = 1 - (rk (X i) + rk (Y i) + δ) / 2) :
      (∀ i, sheafCorank (sheaf (X i) ⊔ sheaf (Y i)) < t i) ∧ placesOf (order V) {v | 0 < (∑ i, quantile (sheaf (X i) ⊔ sheaf (Y i)) (t i)) v} =
        placesOf (order V) {v | ∃ i, dist (val v (X i)) (val v (Y i)) < δ} := by
    have k (i) : sheafCorank (sheaf (X i) ⊔ sheaf (Y i)) < t i := by
      specialize l i
      rw [dist_eq_excess_add_excess, exc, exc, sup_comm (Y i)] at l
      rw [sheafCorank_unit, Hom.map_sup, sat_sheaf (x i), sat_sheaf (y i)]; linarith [r i]
    refine ⟨k, measure_congr ((withDensity_absolutelyContinuous ..).ae_eq (eventuallyEqSet_iff.2 ?_))⟩
    simp only [Finset.sum_apply, Finset.sum_pos_iff_of_nonneg fun _ _ => quantile_nonneg .., Finset.mem_univ, true_and]
    refine (eventually_all.2 fun i => ?_).mono fun _ => exists_congr
    filter_upwards [ae_lt_quantile_iff (sheaf (X i) ⊔ sheaf (Y i)), ae_excAt_zero (X i) (Y i), ae_excAt_zero (Y i) (X i)] with v q a b
    rw [q _ (k i) 0 le_rfl, dist_eq_excess_add_excess, ← a, ← b, excessAtDepth_swap (X i) (Y i), excAt_eq (x i) (y i), Nat.card_unique, Nat.cast_one]
    constructor <;> intro <;> linarith [r i]
  have s := stretches N g
  rw [Flow.exp, e, Real.exp_zero] at s
  have a := key (x · |>.2) (y · |>.2) l fun _ => rfl
  have a' := key (X := (N.act g <| X ·)) (Y := (N.act g <| Y ·)) (s.isBundleCondition <| x ·) (s.isBundleCondition <| y ·) (fun i => d i ▸ l i) fun i => by simp [t, (x i).1, (y i).1]
  have lim (S : ι → L.Sheaf Unit) := tendsto_integral_min (V := V) (A := ∑ i, quantile (S i) (t i))
    (by rw [Finset.sum_fn]; exact Finset.measurable_sum _ fun _ _ => measurable_quantile ..) (Finset.sum_nonneg fun _ _ => quantile_nonneg _ _)
  refine le_trans (le_of_eq ?_) (a'.2.trans_le (measure_mono fun _ => Exists.imp fun _ => le_of_lt))
  refine a.2 ▸ tendsto_nhds_unique_of_eventuallyEq (lim _) (lim _) ((eventually_gt_atTop 0).mono fun r n => ?_)
  replace n := inv_pos.2 n
  have sum {P σ} (s : Graph.Base.Stretches (L := L) (P := P) σ 1) {A A' : ι → _} (h : ∀ i, Moves σ (A i) (A' i)) : Moves σ (∑ i, A i) (∑ i, A' i) :=
    Finset.sum_hom_rel ⟨_, _, fun _ => .top, Vanishing.top_zero, Vanishing.top_zero⟩ fun i _ _ => s.add (h i)
  have := s.integral_min_of_near ((integrable_order V).const_mul r⁻¹)
    (sum s fun i => s.quantile ((twin_sheaf (x i)).sup s.1 (twin_sheaf (y i))) (a.1 i) (a'.1 i)) fun ε e' => by
      obtain ⟨δ, pos, med⟩ := exists_median p n.le e'
      obtain ⟨x, z, m, fix⟩ := h _ n δ pos
      obtain ⟨B, b, d⟩ := exists_subbundle_dist_lt₂ m pos
      have q := med z b.2 d
      have q' := med z (A := N.act g B) (s.isBundleCondition b) (by rwa [← fix g k e, (N.act g).dist_eq m b.1])
      exact ⟨1, _, _, one_pos, s.quantile ((twin_sheaf b).map .snd) q.1 q'.1, by simpa using q.2.le, by simpa using! q'.2.le⟩
  simp only [one_mul] at this
  exact congrArg (ENNReal.ofReal <| r * ·) this.symm

theorem places_stab (R : Realisation N D) (one : ddeg V = 1) {A : Set Z} (compact : IsCompact A) (pos : 0 < r) :
    placesOf (order V) {v | ∃ z ∈ A, z ∈ N.act.periods v} ≤ placesOf (order (R.ext.div V)) {v | ∃ z ∈ A, ∃ u ∈ R.curve.stab v, dist u (g⁻¹ * (z * g)) < r} := by
  wlog e : Z.pos g = 0 generalizing g
  · convert this (mul_mem (RayClassTheory.real_mem Λ.isOpen (-Z.pos g)) k) (by simp) using 11 with _ z
    rw [← mul_assoc z, ← Z.real_comm _ z]; group
  obtain ⟨K, δ, expr, -, δ0, near, -⟩ := R.curve.exists_near_recurrence pos
  obtain ⟨s, div, inv, copy⟩ := Motives.GaloisCurveConstruction.exists_span R (TopologicalSpace.isSeparable_range (R.curve.continuous_tr K)) fun _ : Unit => V
  obtain ⟨W, w, i, rfl⟩ : ∃ W, 0 ≤ W ∧ s.i.div W = R.ext.div V ∧ s.j.div W = V := (div ()).elim fun W h =>
    ⟨W ⊔ 0, le_sup_right, by simp [Ext.div_sup, h, p, R.ext.div_nonneg p]⟩
  obtain ⟨mem, act⟩ := copy K ⟨1, by simp⟩ (R.curve.alg_of_expr expr)
  replace inv u := inv (R.curve.tr u K) ⟨u, rfl⟩
  have b u : Bdl (s.inv (R.curve.tr u K)) := s.i.bdl_iff.1 ((inv u).symm ▸ R.curve.isBundle_of_expr (R.curve.expr_tr u expr))
  obtain ⟨I, cover⟩ := compact.elim_nhds_subcover' _ fun z _ => Metric.tendsto_nhds.1 ((N.act.continuous mem).tendsto z) δ δ0
  rw [s.j.divisorDegree_div] at one
  have eq := (places_ext (δ := δ) s.j w one (fun _ : I => b g) fun z => b (z * g)).trans (places_ext s.i w one (fun _ : I => b g) fun z => b (z * g)).symm
  simp only [inv, i] at eq; simp only [← act, N.act.mul_apply _ _ mem] at eq
  refine le_trans (measure_mono ?_) ((places_act h p k e (fun _ : I => ⟨mem, s.j.bdl_iff.2 (by simpa using b 1)⟩) fun z => ⟨N.act.mem z.1.1 mem, act z ▸ s.j.bdl_iff.2 (b z)⟩).trans
    (eq.trans_le (measure_mono fun v ⟨z, l⟩ => ⟨z, z.1.2, near v _ _ l⟩)))
  rintro v ⟨u, m, per⟩
  obtain ⟨z, m, l⟩ := mem_iUnion₂.1 (cover m)
  exact ⟨⟨z, m⟩, per _ _ mem ▸ ((val v).dist_le ..).trans_lt l⟩

end

open Grand (Arith thetaCode HasField Fld fdeg)

variable {L L' : Lin} [World L] [Arith L] [World L'] [Sheaves L'] [Places L'] {Y Z : Flow} {N : Integers.Cover (thetaCode L) Z} {M : Integers.Cover (thetaCode L) Y}
  (R : Realisation M L') {n : ℕ} [HasField n] {Λ : Labels N (Fld n)} {Γ : Labels M (Fld n)}

def IsEven (Fr : DegOne (Fld n) → flow Γ) : Prop := ∀ ε > 0, ∀ᶠ v : DegOne (Fld n) in cofinite, ∀ F : L'.Place → flow Γ, Measurable F →
  (∀ᵐ x, 0 < prime R v.1 x → ∀ u ∈ R.curve.stab x, |Y.pos u - Real.log (pnorm v.1)| < 1 / 2 → u = incl Γ (F x)) →
    ∀ f : flow Γ → ℝ, Continuous f → (∀ y, f y ∈ Icc 0 1) → |(∫ x, fdeg n * prime R v.1 x * f (F x)) - classMean f (Fr v)| ≤ ε

variable [Sheaves L] [Places L] {Fr : DegOne (Fld n) → flow Λ} {q : flow Λ →ₜ* flow Γ} (h : IsOrdinary Λ (ordinary L n)) (frob : AreFrobenius Λ Fr)
  (res : IsRestriction q) (lie : Y.Lie)
include h frob res lie

theorem likely_conj {ε : ℝ} (pos : 0 < ε) : ∀ᶠ v : DegOne (Fld n) in cofinite,
    placesOf (order ((fdeg n : ℝ) • ordinary L n v.1)) {x | ∃ θ, IsConj (q (Fr v)) θ ∧ incl Γ θ ∈ M.act.periods x}ᶜ ≤ .ofReal ε := by
  have d := FormsAsCovers.Cover.Link.field_degree_pos (n := n)
  have small := (likely_iff.1 ((LanglandsGroupTheory.likely_hasLength N).and h.isTrue)).eventually_le_const (ENNReal.ofReal_pos.2 (div_pos pos d))
  suffices k : ∀ᶠ 𝔭 in cofinite, ∀ v : DegOne (Fld n), v.1 = 𝔭 → Λ.IsFrob v (flowEquiv Λ (Fr v)) →
      placesOf (order ((fdeg n : ℝ) • ordinary L n v.1)) {x | ∃ θ, IsConj (q (Fr v)) θ ∧ incl Γ θ ∈ M.act.periods x}ᶜ ≤ .ofReal ε from
    frob.large.mp ((Subtype.val_injective.tendsto_cofinite.eventually k).mono fun v k => k v rfl)
  refine Maass.Legs.eventually_primesAbove.1 ?_
  filter_upwards [small, h.factors.ae_selects_iff, Maass.Legs.eventually_primesAbove.2 (Λ.eventually_conj (H := flow Γ) q (lie_flow Γ lie))] with p small selects conj
  rintro _ m v rfl fr
  have eq := order_smul (h.factors.nonneg v.1) d.le
  have le : placesOf (order ((fdeg n : ℝ) • ordinary L n v.1)) ≤ ENNReal.ofReal (fdeg n) • placesOver (thetaCode L).primes p := by
    rw [placesOver, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    refine withDensity_mono ((eq.and selects).mono fun x k => (ENNReal.ofReal_le_ofReal (k.1.trans_le ?_)).trans_eq (ENNReal.ofReal_mul d.le))
    gcongr _ * ?_
    obtain z | z := (order_nonneg (ordinary L n v.1) x).eq_or_lt
    · exact z.ge.trans (order_nonneg ..)
    · exact (le_mul_of_one_le_left z.le (Maass.Legs.logb_pnorm_mem m).1).trans (k.2.1 _ m z).order_eq.ge
  rw [← mul_div_cancel₀ ε d.ne', ENNReal.ofReal_mul d.le]
  refine (measure_mono_ae ((ae_withDensity_iff (measurable_order _).ennreal_ofReal).2 ?_)).trans ((le _).trans (mul_le_mul_right small _))
  filter_upwards [eq, selects] with x eq s z no ⟨l, t⟩
  obtain ⟨θ, a, pos⟩ := l.mem
  obtain ⟨u, e, fu⟩ := t v.1 (s.1 _ m (pos_of_mul_pos_right (eq ▸ ENNReal.ofReal_ne_zero_iff.1 z) d.le)) θ a pos
  replace a := e ▸ pow_mem a (primeDegree v.1)
  obtain ⟨⟨g, k⟩, f, res, e'⟩ := And.intro (show ∃ g, q u = q (g * Fr v * g⁻¹) from conj _ m _ _ fr fu) res
  exact no ⟨q u, isConj_iff.2 ⟨q g, by rw [k]; simp⟩, e' u ▸ res.periods a⟩

theorem isEven : IsEven R (q ∘ Fr) := fun ε pos => by
  filter_upwards [likely_conj h frob res lie (half_pos pos), Subtype.val_injective.tendsto_cofinite.eventually h.rational] with v likely rat F meas only f c range
  have d := FormsAsCovers.Cover.Link.field_degree_pos (n := n); have p := smul_nonneg d.le (h.factors.nonneg v.1)
  have eq := map_smul R.ext.div (fdeg n : ℝ) _ ▸ order_smul (R.ext.div_nonneg (h.factors.nonneg v.1)) d.le
  have one : ddeg ((fdeg n : ℝ) • ordinary L n v.1) = 1 := by rw [map_smul, h.factors.divisorDegree_div]; exact mul_inv_cancel₀ d.ne'
  replace rat : IsRational Γ ((fdeg n : ℝ) • ordinary L n v.1) := fun t z => by rw [smul_smul]; exact rat.restrict res _ (mul_pos z d)
  generalize (fdeg n : ℝ) • ordinary L n v.1 = V at *
  have prob {L : Lin} [World L] [Sheaves L] [Places L] {V : L.Div} (p : 0 ≤ V) (one : ddeg V = 1) : IsProbabilityMeasure (placesOf (order V)) := ⟨by
    simp [placesOf, ← ofReal_integral_eq_lintegral_ofReal (integrable_order V) (.of_forall (order_nonneg V)), integral_order p, one]⟩
  have := prob p one; have := prob (R.ext.div_nonneg p) ((R.ext.divisorDegree_div V).trans one)
  have key (g : flow Γ) {K} (closed : IsClosed K) : (placesOf (order V)).real {x | ∃ z ∈ incl Γ '' ({y | IsConj (q (Fr v)) y} ∩ K), z ∈ M.act.periods x} ≤
      (placesOf (order (R.ext.div V))).real {x | g * F x * g⁻¹ ∈ K} := by
    have m : Measurable (g * F · * g⁻¹) := by fun_prop
    refine ENNReal.toReal_mono (by simp) (le_of_le_of_eq (ge_of_tendsto (tendsto_measure_thickening_of_isClosed ⟨1, by simp⟩ closed) ?_) (Measure.map_apply m closed.measurableSet))
    filter_upwards [Ioo_mem_nhdsGT one_half_pos] with r k
    rw [Measure.map_apply m Metric.isOpen_thickening.measurableSet]
    refine (places_stab rat p (g := incl Γ g) g.2 R one (((isCompact_class _).inter_right closed).image (isOpenEmbedding_incl Γ).continuous) k.1).trans
      (measure_mono_ae ((ae_withDensity_iff (measurable_order _).ennreal_ofReal).2 ?_))
    filter_upwards [eq, only] with x eq only z
    rintro ⟨_, ⟨y, ⟨c, i⟩, rfl⟩, u, s, l⟩
    obtain rfl := only (pos_of_mul_pos_right (eq ▸ ENNReal.ofReal_ne_zero_iff.1 z) d.le) u s (lt_of_eq_of_lt (by
      obtain ⟨_, rfl⟩ := isConj_iff.1 c; simp [res.pos, frob.pos]) ((Y.abs_pos_sub_le ..).trans_lt (l.trans k.2)))
    exact Metric.mem_thickening_iff.2 ⟨y, i, by rw [← dist_mul_right _ _ g, ← dist_mul_left g⁻¹, inv_mul_cancel_right, inv_mul_cancel_left]; exact l⟩
  convert near_classMean (μ := placesOf (order (R.ext.div V))) (θ := q (Fr v)) (ε := ε / 2) meas (fun g K K' a b sub => ?_) c range using 1
  · rw [placesOf, integral_withDensity_eq_integral_toReal_smul (measurable_order _).ennreal_ofReal (by simp)]
    exact congrArg (|· - _|) (integral_congr_ae (eq.mono fun x e => by dsimp only; rw [ENNReal.toReal_ofReal (order_nonneg ..), e]; rfl))
  · ring
  have a := key 1 a
  simp only [one_mul, inv_one, mul_one] at a
  grw [← a, ← key g b, sub_le_iff_le_add, ← ENNReal.toReal_le_of_le_ofReal (half_pos pos).le likely, ← Measure.real, ← measureReal_union_le, ← measureReal_union_le]
  refine probReal_univ.ge.trans (measureReal_mono fun x _ => or_iff_not_imp_right.2 fun k => ?_)
  obtain ⟨y, c, per⟩ := not_not.1 k
  exact (sub y c).imp (⟨_, ⟨y, ⟨c, ·⟩, rfl⟩, per⟩) (⟨_, ⟨y, ⟨c, ·⟩, rfl⟩, per⟩)

end FormsAsCovers.Summit.Cover
