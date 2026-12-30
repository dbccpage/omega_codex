import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureConstruction.GlobalTateIntegral
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsLemmas.FiniteOrderTateZeta
open ArtinAllFieldsProofs.Z ArtinSoluble.Z.K

variable {K : Type} [Field K] [NumberField K] {w : ArtinAllFieldsProofs.Z.FinitePlaceType K}

theorem one_lt_nrm (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) : 1 < nrm K w := by
  have h0 : nrm K w ≠ 0 := fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have h1 : nrm K w ≠ 1 := fun h => w.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  omega

theorem nrm_pos (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) : (0 : ℝ) < nrm K w := by
  have := one_lt_nrm w
  exact_mod_cast (by omega : 0 < nrm K w)

def single (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) : w.adicCompletion K →+ ArtinAllFieldsProofs.Z.FiniteAdeles₆ K where
  toFun x := ⟨Pi.single w x, Filter.mem_cofinite.2 ((Set.finite_singleton w).subset fun v hv => by_contra fun h => hv (by
    show Pi.single (M := fun v : ArtinAllFieldsProofs.Z.FinitePlaceType K => v.adicCompletion K) w x v ∈ v.adicCompletionIntegers K
    rw [Pi.single_eq_of_ne h]; exact zero_mem _))⟩
  map_zero' := Ad.ev_ext fun v => congrFun (Pi.single_zero (M := fun v : ArtinAllFieldsProofs.Z.FinitePlaceType K => v.adicCompletion K) w) v
  map_add' x y := Ad.ev_ext fun v => congrFun (Pi.single_add (f := fun v : ArtinAllFieldsProofs.Z.FinitePlaceType K => v.adicCompletion K) w x y) v

theorem ev_single_self (x : w.adicCompletion K) : Ad.ev w (single w x) = x :=
  Pi.single_eq_same (M := fun v : ArtinAllFieldsProofs.Z.FinitePlaceType K => v.adicCompletion K) w x

theorem ev_single_ne {v : ArtinAllFieldsProofs.Z.FinitePlaceType K} (h : v ≠ w) (x : w.adicCompletion K) : Ad.ev v (single w x) = 0 :=
  Pi.single_eq_of_ne h _

theorem continuous_single (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) : Continuous (single w) := by
  refine continuous_of_continuousAt_zero (single w) ?_
  rw [ContinuousAt, map_zero]
  intro U hU
  have h' : (fun f : Unit → ArtinAllFieldsProofs.Z.FiniteAdeles₆ K => f ()) ⁻¹' U ∈ 𝓝 (0 : Unit → ArtinAllFieldsProofs.Z.FiniteAdeles₆ K) :=
    (continuous_apply ()).continuousAt.preimage_mem_nhds hU
  obtain ⟨m, hm, hs⟩ := (ArtinSoluble.Z.K.hasBasis_box (0 : Unit → ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)).mem_iff.1 h'
  refine Filter.mem_map.2 (Filter.mem_of_superset ((Ad.isClopen_v w (m := (m : K)) (Nat.cast_ne_zero.2 hm)).2.mem_nhds
    (by simp)) fun x hx => hs (a := fun _ => single w x) ?_)
  refine Ad.mem_box.2 fun i v _ => ?_
  rw [Pi.zero_apply, sub_zero, Ad.val_eq]
  rcases eq_or_ne v w with rfl | h
  · rw [ev_single_self]; exact hx
  · rw [ev_single_ne h, map_zero]; exact zero_le'

def glue (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) : w.adicCompletion K →* ArtinAllFieldsProofs.Z.FiniteAdeles₆ K where
  toFun x := 1 + single w (x - 1)
  map_one' := by simp
  map_mul' x y := Ad.ev_ext fun v => by
    rcases eq_or_ne v w with rfl | h
    · simp [map_mul, map_add, ev_single_self]
    · simp [map_mul, map_add, ev_single_ne h]

def localIdeleHom₂ (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) : (w.adicCompletion K)ˣ →* (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ := Units.map (glue w)

theorem localIdele_val_self (x : (w.adicCompletion K)ˣ) : (localIdeleHom₂ w x).val w = x := by
  show Ad.ev w (1 + single w ((x : w.adicCompletion K) - 1)) = _
  simp [ev_single_self]

theorem localIdele_val_of_ne {v : ArtinAllFieldsProofs.Z.FinitePlaceType K} (h : v ≠ w) (x : (w.adicCompletion K)ˣ) : (localIdeleHom₂ w x).val v = 1 := by
  show Ad.ev v (1 + single w ((x : w.adicCompletion K) - 1)) = _
  simp [ev_single_ne h]

theorem continuous_glue (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) : Continuous (glue w) :=
  continuous_const.add ((continuous_single w).comp (continuous_id.sub continuous_const))

theorem continuous_localIdele (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) : Continuous (localIdeleHom₂ w) :=
  Units.continuous_iff.2 ⟨(continuous_glue w).comp Units.continuous_val,
    (continuous_glue w).comp Units.continuous_coe_inv⟩

def loc (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ →* (w.adicCompletion K)ˣ := Units.map (Ad.ev w).toMonoidHom

theorem loc_val (y : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ) : (loc w y : w.adicCompletion K) = y.val w := rfl

theorem localComponent_localIdele_self (x : (w.adicCompletion K)ˣ) : loc w (localIdeleHom₂ w x) = x := Units.ext (localIdele_val_self x)

theorem localComponent_localIdele_of_ne {v : ArtinAllFieldsProofs.Z.FinitePlaceType K} (h : v ≠ w) (x : (w.adicCompletion K)ˣ) : loc v (localIdeleHom₂ w x) = 1 :=
  Units.ext (localIdele_val_of_ne h x)

theorem loc_ext {y z : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ} (h : ∀ v, loc v y = loc v z) : y = z :=
  Units.ext (Ad.ev_ext fun v => congrArg Units.val (h v))

def lv (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) (x : (w.adicCompletion K)ˣ) : ℤ := Multiplicative.toAdd (WithZero.unzero
    ((Valuation.ne_zero_iff (Valued.v : Valuation (w.adicCompletion K) (WithZero (Multiplicative ℤ)))).mpr x.ne_zero))

theorem v_eq (x : (w.adicCompletion K)ˣ) :
    Valued.v (x : w.adicCompletion K) = ((Multiplicative.ofAdd (lv w x) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
  simp [lv]

theorem logValuation_eq_of_valued_eq {x : (w.adicCompletion K)ˣ} {n : ℤ}
    (h : Valued.v (x : w.adicCompletion K) = ((Multiplicative.ofAdd n : Multiplicative ℤ) : WithZero (Multiplicative ℤ))) :
    lv w x = n := by
  rw [v_eq, WithZero.coe_inj] at h
  exact Multiplicative.ofAdd.injective h

theorem logValuation_mul₂ (x y : (w.adicCompletion K)ˣ) : lv w (x * y) = lv w x + lv w y :=
  logValuation_eq_of_valued_eq (by rw [Units.val_mul, map_mul, v_eq, v_eq, ofAdd_add, WithZero.coe_mul])

def la (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) : (w.adicCompletion K)ˣ →* ℝ where
  toFun x := (nrm K w : ℝ) ^ lv w x
  map_one' := by rw [logValuation_eq_of_valued_eq (n := 0) (by simp)]; simp
  map_mul' x y := by rw [logValuation_mul₂, zpow_add₀ (nrm_pos w).ne']

theorem localAbs_pos (x : (w.adicCompletion K)ˣ) : 0 < la w x := zpow_pos (nrm_pos w) _

theorem valuation_eq_one_iff_lv_eq_zero {x : (w.adicCompletion K)ˣ} : Valued.v (x : w.adicCompletion K) = 1 ↔ lv w x = 0 :=
  ⟨fun h => logValuation_eq_of_valued_eq (by rw [h]; simp), fun h => by rw [v_eq, h]; simp⟩

theorem localAbs_eq_one_of_unit {x : (w.adicCompletion K)ˣ} (h : Valued.v (x : w.adicCompletion K) = 1) : la w x = 1 := by
  show (nrm K w : ℝ) ^ lv w x = 1
  rw [valuation_eq_one_iff_lv_eq_zero.1 h, zpow_zero]

theorem open_image {V : Subgroup (w.adicCompletion K)ˣ} (h : IsOpen (V : Set (w.adicCompletion K)ˣ)) :
    IsOpen (Units.val '' (V : Set (w.adicCompletion K)ˣ)) := Units.isOpenEmbedding_val.isOpenMap _ h

theorem open_of_image {V : Subgroup (w.adicCompletion K)ˣ} (h : IsOpen (Units.val '' (V : Set (w.adicCompletion K)ˣ))) :
    IsOpen (V : Set (w.adicCompletion K)ˣ) := by
  simpa [Set.preimage_image_eq _ Units.val_injective] using h.preimage Units.continuous_val

theorem countable_quot {V : Subgroup (w.adicCompletion K)ˣ} (h : IsOpen (V : Set (w.adicCompletion K)ˣ)) :
    Countable ((w.adicCompletion K)ˣ ⧸ V) := by
  have hk : ∀ q : (w.adicCompletion K)ˣ ⧸ V, ∃ k : K, ∃ u ∈ V,
      algebraMap K (w.adicCompletion K) k = (q.out : w.adicCompletion K) * (u : (w.adicCompletion K)ˣ) := by
    intro q
    have ho : IsOpen ((fun y => (q.out : w.adicCompletion K) * y) '' (Units.val '' (V : Set (w.adicCompletion K)ˣ))) :=
      (Homeomorph.mulLeft₀ (q.out : w.adicCompletion K) q.out.ne_zero).isOpenMap _ (open_image h)
    obtain ⟨k, y, ⟨u, hu, rfl⟩, e⟩ := (w.denseRange_algebraMap K).exists_mem_open ho
      ((Set.image_nonempty.2 (Set.image_nonempty.2 ⟨1, one_mem _⟩)))
    exact ⟨k, u, hu, e.symm⟩
  choose g u hu hg using hk
  have : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  refine Function.Injective.countable (f := g) fun q r e => ?_
  have he : q.out * u q = r.out * u r := Units.ext (by rw [Units.val_mul, Units.val_mul, ← hg, ← hg, e])
  rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' r]
  refine QuotientGroup.eq.2 ?_
  have : q.out⁻¹ * r.out = u q * (u r)⁻¹ := by rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← he, inv_mul_cancel_left]
  rw [this]
  exact mul_mem (hu q) (inv_mem (hu r))

theorem v_le_one_iff {x : w.adicCompletion K} : Valued.v x ≤ 1 ↔ ‖x‖ ≤ 1 := Valued.toNormedField.norm_le_one_iff.symm

theorem isCompact_O (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) : IsCompact (w.adicCompletionIntegers K : Set (w.adicCompletion K)) :=
  isCompact_iff_compactSpace.2 inferInstance

theorem unit_pow_mem {V : Subgroup (w.adicCompletion K)ˣ} (hV : IsOpen (V : Set (w.adicCompletion K)ˣ))
    {x : (w.adicCompletion K)ˣ} (hx : Valued.v (x : w.adicCompletion K) = 1) : ∃ N : ℕ, 0 < N ∧ x ^ N ∈ V := by
  let C : ((w.adicCompletion K)ˣ ⧸ V) → Set (w.adicCompletion K) := fun q => Units.val '' (QuotientGroup.mk ⁻¹' {q})
  have hc : IsCompact {y : w.adicCompletion K | ‖y‖ = 1} := (isCompact_O w).of_isClosed_subset
    (isClosed_eq continuous_norm continuous_const)
    fun y hy => (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 (v_le_one_iff.2 (le_of_eq hy))
  have hd : DiscreteTopology ((w.adicCompletion K)ˣ ⧸ V) := QuotientGroup.discreteTopology hV
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover C
    (fun q => Units.isOpenEmbedding_val.isOpenMap _ ((isOpen_discrete {q}).preimage QuotientGroup.continuous_mk))
    fun y hy => Set.mem_iUnion.2 ⟨QuotientGroup.mk (Units.mk0 y (fun h => by simp [h] at hy)), _, rfl, rfl⟩
  have hm : ∀ i : ℕ, ∃ q ∈ t, (QuotientGroup.mk (x ^ i) : (w.adicCompletion K)ˣ ⧸ V) = q := fun i => by
    have hn : ‖((x ^ i : (w.adicCompletion K)ˣ) : w.adicCompletion K)‖ = 1 := by
      have h1 : ‖(x : w.adicCompletion K)‖ = 1 := le_antisymm (v_le_one_iff.1 hx.le)
        (not_lt.1 fun h => absurd (Valued.toNormedField.norm_lt_one_iff.1 h) (by rw [hx]; exact lt_irrefl _))
      rw [Units.val_pow_eq_pow_val, norm_pow, h1, one_pow]
    obtain ⟨q, hq, z, hz, e⟩ := Set.mem_iUnion₂.1 (ht hn)
    exact ⟨q, hq, by rw [← Units.val_injective e]; exact hz⟩
  choose f hf he using hm
  obtain ⟨i, j, hij, e⟩ := Finite.exists_ne_map_eq_of_infinite fun i => (⟨f i, hf i⟩ : t)
  have e' : f i = f j := congrArg Subtype.val e
  rcases hij.lt_or_gt with h | h
  · refine ⟨j - i, by omega, ?_⟩
    rw [show x ^ (j - i) = (x ^ i)⁻¹ * x ^ j by rw [pow_sub _ h.le, mul_comm]]
    exact QuotientGroup.eq.1 ((he i).trans (e'.trans (he j).symm))
  · refine ⟨i - j, by omega, ?_⟩
    rw [show x ^ (i - j) = (x ^ j)⁻¹ * x ^ i by rw [pow_sub _ h.le, mul_comm]]
    exact QuotientGroup.eq.1 ((he j).trans (e'.symm.trans (he i).symm))

section ball
variable {F : Type} [NormedField F] [IsUltrametricDist F]

theorem norm_le_one_of_sub {z : F} (h : ‖z - 1‖ < 1) : ‖z‖ = 1 := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := z - 1) (y := 1) (by rw [norm_one]; exact h.ne)
  rwa [sub_add_cancel, norm_one, max_eq_right h.le] at this

def oneBall : Subgroup Fˣ where
  carrier := {z | ‖(z : F) - 1‖ < 1}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_setOf_eq, Units.val_mul] at *
    rw [show (a : F) * b - 1 = a * (b - 1) + (a - 1) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by rwa [norm_mul, norm_le_one_of_sub ha, one_mul]) ha)
  inv_mem' := fun {a} ha => by
    simp only [Set.mem_setOf_eq] at *
    rw [show ((a⁻¹ : Fˣ) : F) - 1 = -((a⁻¹ : Fˣ) : F) * (a - 1) by
      rw [mul_sub, neg_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]; ring, norm_mul, norm_neg,
      Units.val_inv_eq_inv_val, norm_inv, norm_le_one_of_sub ha, inv_one, one_mul]
    exact ha

theorem norm_pow_sub {z : F} (h : ‖z - 1‖ < 1) (n : ℕ) : ‖z ^ n - 1‖ ≤ ‖z - 1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show z ^ (n + 1) - 1 = z * (z ^ n - 1) + (z - 1) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ le_rfl)
    rwa [norm_mul, norm_le_one_of_sub h, one_mul]

theorem norm_geom {z : F} (h : ‖z - 1‖ < 1) (n : ℕ) : ‖(∑ i ∈ Finset.range n, z ^ i) - n‖ ≤ ‖z - 1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ,
      show (∑ i ∈ Finset.range n, z ^ i) + z ^ n - ((n : F) + 1) = ((∑ i ∈ Finset.range n, z ^ i) - n) + (z ^ n - 1) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih (norm_pow_sub h n))

end ball

theorem not_dvd_nrm {p : ℕ} [Fact p.Prime] (hw : (p : 𝓞 K) ∉ w.asIdeal) : ¬ p ∣ nrm K w := by
  intro h
  have hc : p ∣ Nat.card (𝓞 K ⧸ w.asIdeal) := by
    rwa [nrm, Ideal.absNorm_apply, Submodule.cardQuot_apply] at h
  have : Finite (𝓞 K ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' p hc
  have := w.isMaximal
  have h0 : (p : 𝓞 K ⧸ w.asIdeal) * x = 0 := by rw [← nsmul_eq_mul, ← hx, addOrderOf_nsmul_eq_zero]
  rw [← map_natCast (Ideal.Quotient.mk w.asIdeal)] at h0
  rcases mul_eq_zero.1 h0 with h1 | h1
  · exact hw (Ideal.Quotient.eq_zero_iff_mem.1 h1)
  · rw [h1, addOrderOf_zero] at hx
    exact (Fact.out : p.Prime).ne_one hx.symm

set_option maxHeartbeats 800000 in
theorem exists_pow_eq_one {p : ℕ} [Fact p.Prime] (hw : (p : 𝓞 K) ∉ w.asIdeal) (f : (w.adicCompletion K)ˣ →* ℂ_[p]ˣ)
    (hf : Continuous fun x => (f x : ℂ_[p])) {x : (w.adicCompletion K)ˣ} (hx : Valued.v (x : w.adicCompletion K) = 1) :
    ∃ N : ℕ, 0 < N ∧ f x ^ N = 1 := by
  have o1 : IsOpen ((oneBall (F := w.adicCompletion K)) : Set (w.adicCompletion K)ˣ) :=
    isOpen_lt (Units.continuous_val.sub continuous_const).norm continuous_const
  have o2 : IsOpen (((oneBall (F := ℂ_[p])).comap f) : Set (w.adicCompletion K)ˣ) :=
    isOpen_lt (hf.sub continuous_const).norm continuous_const
  obtain ⟨N, hN, hm⟩ := unit_pow_mem (V := oneBall ⊓ (oneBall (F := ℂ_[p])).comap f) (o1.inter o2) hx
  set u := x ^ N with hu
  set q := nrm K w with hq'
  have h1 : ‖(u : w.adicCompletion K) - 1‖ < 1 := hm.1
  have h2 : ‖(f u : ℂ_[p]) - 1‖ < 1 := hm.2
  have hqw : ‖(q : w.adicCompletion K)‖ < 1 := by
    rw [Valued.toNormedField.norm_lt_one_iff, ← map_natCast (algebraMap K (w.adicCompletion K)), Ad.v_alg,
      ← map_natCast (algebraMap (𝓞 K) K), w.valuation_lt_one_iff_mem]
    exact Ideal.absNorm_mem _
  have hqp : ‖(q : ℂ_[p])‖ = 1 := by
    refine le_antisymm ?_ (not_lt.1 fun h => not_dvd_nrm hw (Ad.norm_nat.1 h))
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
    exact Padic.norm_int_le_one q
  set δ := max ‖(u : w.adicCompletion K) - 1‖ ‖(q : w.adicCompletion K)‖ with hδ
  have step : ∀ z : w.adicCompletion K, ‖z - 1‖ ≤ δ → ‖z ^ q - 1‖ ≤ δ * ‖z - 1‖ := fun z hz => by
    rw [← geom_sum_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have := norm_geom (hz.trans_lt (max_lt h1 hqw)) q
    rw [show (∑ i ∈ Finset.range q, z ^ i) = ((∑ i ∈ Finset.range q, z ^ i) - q) + q by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (this.trans hz) (le_max_right _ _))
  have hb : ∀ j : ℕ, ‖(u : w.adicCompletion K) ^ q ^ j - 1‖ ≤ δ ^ j * ‖(u : w.adicCompletion K) - 1‖ ∧
      ‖(u : w.adicCompletion K) ^ q ^ j - 1‖ ≤ δ := by
    intro j
    induction j with
    | zero => simp [hδ]
    | succ j ih =>
      have hs := step _ ih.2
      rw [← pow_mul, ← pow_succ] at hs
      refine ⟨hs.trans ((mul_le_mul_of_nonneg_left ih.1 (le_max_of_le_left (norm_nonneg _))).trans
        (by rw [pow_succ', mul_assoc])), hs.trans ?_⟩
      calc δ * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (max_lt h1 hqw).le (norm_nonneg _)
        _ ≤ δ := by rw [one_mul]; exact ih.2
  have ht : Tendsto (fun j : ℕ => u ^ q ^ j) atTop (𝓝 1) := by
    refine Units.isOpenEmbedding_val.isEmbedding.tendsto_nhds_iff.2 (tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ => norm_nonneg _) (fun j => (hb j).1) ?_))
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (le_max_of_le_left (norm_nonneg _)) (max_lt h1 hqw)).mul_const
      ‖(u : w.adicCompletion K) - 1‖
  have hc : ∀ j : ℕ, ‖(f u : ℂ_[p]) ^ q ^ j - 1‖ = ‖(f u : ℂ_[p]) - 1‖ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, pow_mul]
      set z := (f u : ℂ_[p]) ^ q ^ j
      have hz : ‖z - 1‖ < 1 := ih.trans_lt h2
      rw [← geom_sum_mul, norm_mul, show (∑ i ∈ Finset.range q, z ^ i) = ((∑ i ∈ Finset.range q, z ^ i) - q) + q by ring,
        IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hqp]; exact ((norm_geom hz q).trans_lt hz).ne),
        hqp, max_eq_right ((norm_geom hz q).trans hz.le), one_mul, ih]
  have hl := tendsto_iff_norm_sub_tendsto_zero.1 ((hf.tendsto 1).comp ht)
  simp only [Function.comp_def, map_pow, Units.val_pow_eq_pow_val, map_one, Units.val_one, hc] at hl
  have := tendsto_nhds_unique hl tendsto_const_nhds
  refine ⟨N, hN, Units.ext ?_⟩
  rw [← map_pow, Units.val_one, ← sub_eq_zero, ← norm_eq_zero]
  exact this.symm

end ArtinAllFieldsLemmas.FiniteOrderTateZeta
