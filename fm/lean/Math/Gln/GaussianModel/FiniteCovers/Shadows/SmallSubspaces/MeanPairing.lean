import Gln.GaussianModel.FiniteCovers.Shadows.SmallSubspaces.Layer
import Gln.GaussianModel.FiniteCovers.Shadows.SmallSubspaces.IntegralFlags
import Gln.GaussianModel.FiniteCovers.Shadows.Degrees.Main
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Height

noncomputable section
namespace FiniteCoverTheory.Shadows
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Sheaf GaussianFoundations.Places GaussianFoundations.Motives Lin.Sub MeasureTheory Set Filter Topology
open scoped ENNReal
variable {L : Lin} [World L] {Z : Flow} {Ω : SubField L} {A : L.SubspaceFlag} {X Y : L.Sub Unit} {t R b c e : ℝ} {n m : ℕ}

theorem integral_steps {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {A : GaussianFoundations.Flag α} (s : A.LawSupportedIn (Icc 0 b)) (p : 0 ≤ b) (f : α → ℝ)
    (z : f ⊥ = 0) (h : Flag.Integrates (fun t => f (A t) - if t ≤ 0 then f ⊤ else 0) c) : ∫ t in 0..b, f (A t) = c := by
  rw [intervalIntegral.integral_of_le p]; obtain ⟨top, bot⟩ := Flag.lawSupportedIn_Icc_iff.1 s
  refine (h.on measurableSet_Ioc fun t => ?_).2
  have (l : t ≤ 0) : A t = ⊤ := top_unique (top ▸ A.antitone l)
  rw [indicator_apply]; grind

theorem integral_rk_inf (s : A.LawSupportedIn (Icc 0 1)) (X) : ∫ t in 0..1, rk (A t ⊓ X) = A.meanOn X :=
  integral_steps s zero_le_one (rk <| · ⊓ X) (by simp) (by simpa using A.integrates_meanOn X)

theorem integrable_steps (A : L.SubspaceFlag) {f : L.Sub Unit → ℝ} (m : Monotone f) (a b) : IntervalIntegrable (fun t => f (A t)) volume a b :=
  (m.comp_antitone A.antitone).intervalIntegrable

theorem exists_step (f : A.height ≠ ∞) (r : 0 ≤ R) {g : ℝ → ℝ} {a : ℝ} (i : IntervalIntegrable g volume a (a + 1)) :
    ∃ t ∈ Ioc a (a + 1), Bdl (A t) ∧ g t + R * ht (A t) ≤ (∫ t in a..a + 1, g t) + R * A.height.toReal := by
  have : IsProbabilityMeasure (volume.restrict (Ioc a (a + 1))) := ⟨by simp⟩
  have m : Measurable fun t => Flag.extendedHeight (A t) := by fun_prop
  have j := integrable_toReal_of_lintegral_ne_top m.aemeasurable f
  obtain ⟨t, k, l⟩ := exists_notMem_null_le_integral (Integrable.add i.1 (j.restrict.const_mul R))
    (ae_iff.1 ((ae_restrict_mem measurableSet_Ioc).and (ae_restrict_of_ae (Flag.ae_finiteHeight f))))
  obtain ⟨k, b⟩ := not_not.1 k
  refine ⟨t, k, b, ?_⟩
  grw [integral_add' i.1 (j.restrict.const_mul R), integral_const_mul, setIntegral_le_integral j (.of_forall fun _ => ENNReal.toReal_nonneg),
    integral_toReal m.aemeasurable (ae_lt_top m f)] at l
  rw [intervalIntegral.integral_of_le (by simp)]; exact le_trans (by simp [Flag.extendedHeight, b, ht_nonneg b]) l

theorem IsCeilStepFlag.height {X : ℕ → L.Sub Unit} (s : IsCeilStepFlag n X A) (x : ∀ j, Bdl (X j)) : A.height = .ofReal (∑ j ∈ .Icc 1 n, ht (X j)) := by
  have i := s.integrates ht (by simp); have b t : Bdl (A t) := s.eq t ▸ x _
  simp only [Degrees.ht_top, ite_self, sub_zero] at i
  rw [← i.2, ofReal_integral_eq_lintegral_ofReal i.1 (.of_forall fun t => ht_nonneg (b t))]; simp [Flag.height, Flag.extendedHeight, b]

theorem Closure.height_le (h : Closure Ω) (p : 0 ≤ c) (e : A.height = .ofReal c) : (shade Ω A).height ≠ ∞ ∧ (shade Ω A).height.toReal ≤ c :=
  have l := (h.height_shade_le A).trans e.le
  ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top l, ENNReal.toReal_le_of_le_ofReal p l⟩

theorem height_ind_eq (x : Bdl X) : (Flag.ind X).height = .ofReal (ht X) := by simp [Flag.extendedHeight, x]

theorem Closure.exists_near (h : Closure Ω) (x : Ω X) (y : Bdl Y) : ∃ W, Ω W ∧ Bdl W ∧ dist W X + ht W ≤ dist Y X + ht Y := by
  have s := shade_lawSupportedIn_Icc (Ω := Ω) (Nullstellensatz.Shadow.lawSupportedIn_ind Y)
  obtain ⟨f, l⟩ := h.height_le (ht_nonneg y) (height_ind_eq y)
  have i (X : L.Sub Unit) := integrable_steps (shade Ω (.ind Y)) (f := (rk <| · ⊓ X)) (fun _ _ l => rk_mono (inf_le_inf_right _ l)) 0 (0 + 1)
  obtain ⟨t, -, b, k⟩ := exists_step f zero_le_one ((i ⊤).sub ((i X).const_mul 2))
  rw [intervalIntegral.integral_sub (i ⊤) ((i X).const_mul 2), intervalIntegral.integral_const_mul, zero_add, integral_rk_inf s, integral_rk_inf s] at k
  refine ⟨_, shade_mem t, b, ?_⟩
  have := (isShadow_shade Ω (.ind Y)).le x
  simp [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂] at k this ⊢; linarith

theorem Closure.exists_near_pow (h : Closure Ω) {ι : Type} [Finite ι] {X Y : L.Sub ι} (x : Ω X) (y : Bdl Y) :
    ∃ W, Ω W ∧ Bdl W ∧ dist W X + ht W ≤ dist Y X + Nat.card ι * ht Y := by
  obtain _ | _ := isEmpty_or_nonempty ι
  · exact ⟨⊥, Class.bot _, Class.bot _, by simp [show X = ⊥ from rk_eq_zero.1 (le_antisymm (by simpa using rk_le_card X) (rk_nonneg X))]⟩
  obtain ⟨S, c, a, b⟩ := Site.exists_large ((eventually_on X).and (eventually_on Y))
  obtain ⟨Φ, p, bd, z, o⟩ := exists_fresh_packing L ι c
  have n : Neutral Φ := neutral_iff.2 ⟨bd, z⟩; have m := h.const n
  have i {X : L.Sub ι} (a : On S X) : Indep X Φ := ⟨S, a, o⟩
  have low {ι κ : Type} [Finite ι] [Finite κ] {Ψ : L.Sub (ι ⊕ κ)} (n : Neutral Ψ) {α β : Type} [Finite α] [Finite β] {Y : L.Sub α} (y : Bdl Y) f (g : Mat _ β) :
      ht ((Ψ ⊓ Y.comap f).map g) ≤ ht Y := by
    obtain ⟨b, z⟩ := neutral_iff.1 n
    grw [ht_map_le _ (by in_class), ht_inf_le b (by in_class), z, zero_add, ht_comap_le _ y]
  obtain ⟨W, w, u, l⟩ := h.exists_near (X := pack Φ X) (Y := pack Φ Y) (by unfold pack; in_class) (by unfold pack; in_class)
  have bu : Bdl (unpack Φ W) := by unfold unpack; in_class
  refine ⟨pack (packAlong ι Φ) ((unpack Φ W).left ι), by unfold pack packAlong unpack; in_class, by unfold pack packAlong; in_class, ?_⟩
  have e : pack (packAlong ι Φ) ((unpack Φ (pack Φ X)).left ι) = X := by
    conv_rhs => rw [← p.pack_left (i a), ← (p.along ι).pack_inf_base]
    rw [p.packs.unpack_pack]; congr 1; ext; simp [forall_and]; tauto
  have d : dist (pack (packAlong ι Φ) ((unpack Φ W).left ι)) X ≤ Nat.card ι * dist W (pack Φ X) := by
    nth_rw 1 [← e]; rw [← p.packs.dist_unpack, ← dist_left]
    exact (dist_map_le ..).trans ((dist_inf_inf ..).trans (by rw [dist_self, zero_add]; exact dist_comap_le ..))
  have k : ht (pack (packAlong ι Φ) ((unpack Φ W).left ι)) ≤ Nat.card ι * ht W :=
    (low (by unfold packAlong; in_class) (by in_class) _ _).trans (by grw [ht_left bu, unpack, low n u])
  grw [d, k, ← mul_add, l, p.dist_pack (i b) (i a), pack, low n y, mul_add, mul_div_cancel₀ _ (mod_cast Nat.card_pos.ne')]

namespace Probe
variable [Sheaves L] [Places L] (P : Probe L Z) {U : Set Z} {F : ℕ → L.Sheaf Unit} {G : L.Sheaf Unit} {v : L.Place}

def meet (t : ℝ) (n : ℕ) (F : ℕ → L.Sheaf Unit) (X : L.Sub Unit) (v : L.Place) : ℝ := score n (fun j => P.layer t v (F j)) (redAt v _ X)

def meets (U : Set Z) (t : ℝ) (n : ℕ) (F : ℕ → L.Sheaf Unit) (X : L.Sub Unit) : ℝ := ∫ v in P.ζ ⁻¹' U, P.meet t n F X v ∂P.μ

variable {P} in
theorem Good.meet_eq (h : P.Good v) (p : 0 < t) (x : Bdl X) :
    P.meet t n F X v = ∑ j ∈ .Icc 1 n, (rk X - P.layerCorank 1 t (F j ⊓ ideal P.J) v + P.layerCorank 1 t (F j ⊓ ideal P.J ⊔ sheaf X) v) := by
  unfold meet score; refine Finset.sum_congr rfl fun j _ => ?_
  have e := rk_sup_add_inf (P.layer t v (F j ⊓ (ideal P.J).pow Unit)) (P.layer t v (sheaf X))
  rw [← h.layer_sup p inf_le_right, h.rk_layer p, h.rk_layer p, h.layer_inf_ideal p, h.layer_sheaf p x, pow_unit, Spec.rk_eq] at e; linarith

theorem integrable_meet (p : 0 < t) (n F X) : Integrable (P.meet t n F X) P.μ := by
  obtain ⟨Y, y, l⟩ := mem_closure_iff_seq_limit.1 (Degrees.dense X)
  refine .of_mem_Icc 0 (n * rk X) (aemeasurable_of_tendsto_metrizable_ae' (f := fun i => P.meet t n F (Y i)) (fun i => ?_) (.of_forall fun v => ?_))
    (.of_forall fun v => ⟨integralFlag_score_nonneg .., (score_le_mul_rank ..).trans (by simp)⟩)
  · exact ⟨_, by fun_prop, P.ae_good.mono fun _ g => g.meet_eq p (y i)⟩
  · exact ((by unfold meet score; fun_prop : Continuous fun X => P.meet t n F X v).tendsto X).comp l

variable {P} in
theorem Over.meet (o : P.Over Ω) (p : 0 < t) (f : ∀ j, P.sheaves Ω (F j)) (m : Ω X) (x : Bdl X) : P.Galois (P.meet t n F X) :=
  have k j := Class.inf _ (f j) P.isDiv_self.sheaves
  (Galois.sum fun j _ => ((Galois.const _).sub (o.galois_layerCorank (k j) 1 t)).add (o.galois_layerCorank (Class.sup _ (k j) (P.sheaves_sheaf m)) 1 t)).congr
    (P.ae_good.mono fun _ g => g.meet_eq p x)

theorem meets_le (p : 0 < t) (X Y) : P.meets U t n F X ≤ P.meets U t n F Y + P.μ.real (P.ζ ⁻¹' U) * n * exc X Y := by
  rw [mul_assoc, ← smul_eq_mul, ← setIntegral_const, meets, meets, ← integral_add (P.integrable_meet p ..).restrict (integrable_const _)]
  exact integral_mono (P.integrable_meet p ..).restrict ((P.integrable_meet p ..).restrict.add (integrable_const _)) fun v =>
    (score_le_add_mul_excess _ _ _ (redAt v _ Y)).trans (by grw [Spec.excess_spec_le]; rfl)

theorem meets_mono (p : 0 < t) : Monotone (P.meets U t n F) := fun X Y l => by simpa [excess_eq_zero₂.2 l] using P.meets_le p X Y

theorem continuous_meets (p : 0 < t) : Continuous (P.meets U t n F) :=
  (LipschitzWith.of_le_add_mul' (P.μ.real (P.ζ ⁻¹' U) * n) fun X Y => by grw [P.meets_le p X Y, excess_le_dist₂]).continuous

theorem exists_lattice (u : MeasurableSet U) (p : 0 < t) (f : P.sheaves Ω G) : ∃ H, P.sheaves Ω H ∧ sat H = ⊤ ∧ ∃ c, ∀ X, Bdl X →
    Sheaf.height (sheaf X ⊓ H) = ht X + (c * rk X - t * P.meets U t 1 (fun _ => G) X) := by
  obtain ⟨V, n, e⟩ := P.part u
  have d := P.isDiv_self.add ((isDiv_part u n e).smul p.le)
  refine ⟨G ⊓ ideal P.J ⊔ ideal (P.J + t • V), Class.sup _ (Class.inf _ f P.isDiv_self.sheaves) d.sheaves, by simp [sat_ideal],
    P.μ.real univ + t * P.μ.real (P.ζ ⁻¹' U), fun X x => ?_⟩
  have i := P.integrable_meet p 1 (fun _ => G) X
  have k : lenMod (order (P.J + t • V)) (G ⊓ ideal P.J ⊔ sheaf X) - lenMod (order (P.J + t • V)) (G ⊓ ideal P.J) =
      ∫ v, rk X + t * (P.ζ ⁻¹' U).indicator (fun v => rk X - P.meet t 1 (fun _ => G) X v) v ∂P.μ := by
    rw [lenMod_sub (integrable_order _), integral_weight]; refine integral_congr_ae ?_
    filter_upwards [e, order_add P.nonneg (smul_nonneg p.le n), order_smul n p.le, ae_weight.1 P.ae_good] with v e a s g
    rw [a, s, e]; obtain o | o := (order_nonneg P.J v).eq_or_lt
    · by_cases m : P.ζ v ∈ U <;> simp [m, ← o]
    have r := (g o).regular
    have z : imAt v (order P.J v) (G ⊓ ideal P.J) = ⊥ :=
      le_bot_iff.1 ((Lax.mono _ inf_le_right).trans (by rw [r.imAt_ideal o (g o).hasOrder, twistAt_eq_bot o le_rfl]))
    by_cases m : P.ζ v ∈ U <;> simp [m, (g o).meet_eq p x, layerCorank_eq, ← r.rk_imAt o, z, x, add_mul]
    field_simp; ring
  rw [lenMod_order d.nonneg, lenMod_order d.nonneg, integral_add (integrable_const _) ((((integrable_const _).sub' i).indicator (P.measurable u)).const_mul _),
    integral_const_mul, integral_indicator (P.measurable u), integral_sub (integrable_const _) i.restrict] at k
  have h := height_sup_add_inf (sheaf X) (G ⊓ ideal P.J ⊔ ideal (P.J + t • V))
  rw [← sup_assoc, sup_comm (sheaf X)] at h
  simp [Sheaf.len, x, meets] at k h ⊢; linarith

variable {P} (o : P.Over Ω) (h : Closure Ω) (u : MeasurableSet U) (p : 0 < t) (f : ∀ j, P.sheaves Ω (F j))
include o h u p f
namespace Over

theorem meets_shade (s : A.LawSupportedIn (Icc 0 b)) (l : 0 ≤ b) (fin : A.height ≠ ∞) :
    (∫ τ in 0..b, P.meets U t n F (A τ)) - ∫ τ in 0..b, P.meets U t n F (shade Ω A τ) ≤ n * ((A.height.toReal - (shade Ω A).height.toReal) / t) := by
  have e (A : L.SubspaceFlag) : ∫ τ in 0..b, P.meets U t n F (A τ) = ∑ j ∈ .Icc 1 n, ∫ τ in 0..b, P.meets U t 1 (fun _ => F j) (A τ) := by
    rw [← intervalIntegral.integral_finsetSum fun _ _ => integrable_steps _ (P.meets_mono p) ..]; congr! 2
    unfold meets; rw [← integral_finsetSum _ fun _ _ => (P.integrable_meet p ..).restrict]; simp [Probe.meet, score]
  rw [e, e, ← Finset.sum_sub_distrib]
  refine (Finset.sum_le_card_nsmul _ _ ((A.height.toReal - (shade Ω A).height.toReal) / t) fun j _ => ?_).trans (by simp)
  obtain ⟨H, m, full, c, e⟩ := P.exists_lattice u p (f j)
  have k := o.shade_le h m full (by have := P.continuous_meets (U := U) (n := 1) (F := fun _ => F j) p; fun_prop) e l s fin
  have e {A : L.SubspaceFlag} (s : A.LawSupportedIn (Icc 0 b)) : ∫ τ in 0..b, c * rk (A τ) - t * P.meets U t 1 (fun _ => F j) (A τ) =
      c * A.mean - t * ∫ τ in 0..b, P.meets U t 1 (fun _ => F j) (A τ) := by
    rw [intervalIntegral.integral_sub ((integrable_steps _ rk_strictMono.monotone ..).const_mul _) ((integrable_steps _ (P.meets_mono p) ..).const_mul _)]
    simp [integral_steps s l rk rk_bot A.integrates_mean]
  rw [e s, e (shade_lawSupportedIn_Icc s), mean_shade] at k; rw [le_div_iff₀ p]; linarith

theorem meets_le (r : n / t ≤ R) (k : ∀ Y, Ω Y → Bdl Y → P.meets U t n F Y ≤ c * rk Y + e + R * ht Y) (x : Bdl X) :
    P.meets U t n F X ≤ c * rk X + e + R * ht X := by
  have s := Nullstellensatz.Shadow.lawSupportedIn_ind X
  have a := o.meets_shade (n := n) h u p f s zero_le_one (by simp [height_ind_eq x])
  obtain ⟨fin, l⟩ := h.height_le (ht_nonneg x) (height_ind_eq x)
  have i := (integrable_steps (shade Ω (.ind X)) rk_strictMono.monotone 0 (0 + 1)).const_mul c
  have j := integrable_steps (shade Ω (.ind X)) (P.meets_mono (U := U) (n := n) (F := F) p) 0 (0 + 1)
  obtain ⟨τ, -, b, g⟩ := exists_step fin (le_trans (by positivity) r) (i.sub j)
  rw [intervalIntegral.integral_sub i j, intervalIntegral.integral_const_mul, zero_add,
    integral_steps (shade_lawSupportedIn_Icc s) zero_le_one rk rk_bot (Flag.integrates_mean _), mean_shade, Flag.mean_ind] at g
  rw [intervalIntegral.integral_congr_ae (g := fun _ => P.meets U t n F X) (.of_forall fun τ m => by
    rw [uIoc_of_le zero_le_one] at m; simp [Flag.ind_apply, m.1.not_ge, m.2]), height_ind_eq x, ENNReal.toReal_ofReal (ht_nonneg x), ← mul_comm_div] at a
  simp only [intervalIntegral.integral_const, sub_zero, one_smul] at a
  have := mul_le_mul_of_nonneg_right r (sub_nonneg.2 l)
  have := k _ (shade_mem τ) b; grind

theorem sum_meets_le {N : ℕ} {X Y : ℕ → L.Sub Unit} (s : Steps N X) (x : ∀ j, Bdl (X j)) (c0 : 0 < c) (big : c * N ≤ m) (y : ∀ l, Ω (Y l) ∧ Bdl (Y l))
    (best : ∀ l ∈ Finset.range m, ∀ W, Ω W → Bdl W → ht W ≤ c * ∑ j ∈ .Icc 1 N, ht (X j) + ht (Y l) →
      c * score N X W - (l - 2) * rk W ≤ c * score N X (Y l) - (l - 2) * rk (Y l) + e) :
    c * ∑ j ∈ .Icc 1 N, P.meets U t n F (X j) ≤
      ∑ l ∈ .range m, (P.meets U t n F (Y l) + P.μ.real (P.ζ ⁻¹' U) * n * e) + n * ((c * ∑ j ∈ .Icc 1 N, ht (X j)) / t) := by
  obtain ⟨A, a⟩ := s.exists_flag
  have n0 : 0 ≤ c * ∑ j ∈ .Icc 1 N, ht (X j) := mul_nonneg c0.le (Finset.sum_nonneg fun j _ => ht_nonneg (x j))
  have hA : (c • A).height = .ofReal (c * ∑ j ∈ .Icc 1 N, ht (X j)) := by rw [Flag.height_smul, a.height x, ENNReal.ofReal_mul c0.le]
  have sA := a.lawSupportedIn_Icc_of_steps.mono (Icc_subset_Icc_right ((le_div_iff₀' c0).2 big))
  have k := o.meets_shade (n := n) h u p f (A := c • A) (b := m) (Flag.lawSupportedIn_Icc_iff.2 ⟨by simp [Flag.smul_apply, c0, a.eq, s.top], fun τ l => by
    simp only [Flag.smul_apply, c0]; exact (Flag.lawSupportedIn_Icc_iff.1 sA).2 _ (by gcongr)⟩) m.cast_nonneg (hA ▸ ENNReal.ofReal_ne_top)
  obtain ⟨fin, le⟩ := h.height_le n0 hA
  simp only [Flag.smul_apply, c0] at k
  have z : P.meets U t n F ⊥ = 0 := by simp [meets, Probe.meet]
  rw [intervalIntegral.integral_comp_div (fun τ => P.meets U t n F (A τ)) c0.ne', zero_div, integral_steps sA (by positivity) _ z (a.integrates _ z),
    sub_le_iff_le_add', hA, ENNReal.toReal_ofReal n0] at k
  refine k.trans (add_le_add ?_ (by gcongr; simp))
  have r := (((P.meets_mono (U := U) (n := n) (F := F) p).comp_antitone (shade Ω (c • A)).antitone).antitoneOn (Icc 0 (0 + m : ℝ))).integral_le_sum
  simp only [zero_add, Function.comp] at r
  refine r.trans (Finset.sum_le_sum fun l lm => (P.meets_le p _ (Y l)).trans ?_); gcongr
  obtain ⟨τ, ⟨t1, t2⟩, b, g⟩ := exists_step (a := l - 1) fin zero_le_one (intervalIntegrable_const (c := 0))
  grw [(shade Ω (c • A)).antitone (by linarith : τ ≤ l)]
  have mo W : (c • A).meanOn W = c * score N X W := by rw [← a.meanOn, ← Flag.pair_ind, ← Flag.pair_ind]; simp only [Flag.pair_smul_left, c0.le]
  have h₁ := best l lm _ (Ω.toClass.sup (shade_mem τ) (y l).1) (Bdl.sup b (y l).2) (by simp at g; linarith [ht_sup_le b (y l).2])
  have h₂ := (isShadow_shade Ω (c • A)).max τ (Ω.toClass.inf (shade_mem (A := c • A) τ) (y l).1)
  have h₃ := Nullstellensatz.Shadow.meanOn_add_le (c • A) (shade Ω (c • A) τ) (Y l)
  have h₄ := exc_nonneg (shade Ω (c • A) τ) (Y l)
  simp only [mo, excess_eq_rank_sub_rank_inf₂] at h₂ h₃ h₄ ⊢; rw [eq_sub_of_add_eq (rk_sup_add_inf ..)] at h₁; nlinarith

end Over
end Probe
end FiniteCoverTheory.Shadows
