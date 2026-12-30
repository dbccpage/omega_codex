import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateZetaIntegral.FiniteOrderCharacter
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateLocalTheory.SchwartzMean
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateLocalTheory.MeanNormalisation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsLemmas.FiniteOrderTateZeta
open ArtinAllFieldsProofs.Z ArtinSoluble.Z.K ArtinAllFieldsLemmas.SchwartzMeanExistence

variable {K : Type} [Field K] [NumberField K] {w : ArtinAllFieldsProofs.Z.FinitePlaceType K}

abbrev OO (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) : AddSubgroup (w.adicCompletion K) := (w.adicCompletionIntegers K).toAddSubgroup

theorem mem_localIntegers_iff_norm_le_one₂ {x : w.adicCompletion K} : x ∈ OO w ↔ ‖x‖ ≤ 1 :=
  (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).trans v_le_one_iff

theorem isOpen_localIntegers (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) : IsOpen (OO w : Set (w.adicCompletion K)) := Valued.isOpen_valuationSubring _

def bl (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) (r : ℝ) (hr : 0 ≤ r) : AddSubgroup (w.adicCompletion K) where
  carrier := {x | ‖x‖ ≤ r}
  zero_mem' := by simpa using hr
  add_mem' := fun ha hb => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  neg_mem' := fun ha => by simpa using ha

theorem exists_lat {U : Set (w.adicCompletion K)} (h : U ∈ 𝓝 (0 : w.adicCompletion K)) :
    ∃ Λ : AddSubgroup (w.adicCompletion K), IsOpen (Λ : Set (w.adicCompletion K)) ∧ Λ ≤ OO w ∧ (Λ : Set (w.adicCompletion K)) ⊆ U := by
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h
  refine ⟨bl w (min r 1) (le_min hr.le zero_le_one), ?_, fun x hx => mem_localIntegers_iff_norm_le_one₂.2 (hx.trans (min_le_right r 1)),
    fun x hx => hs (mem_closedBall_zero_iff.2 (hx.trans (min_le_left r 1)))⟩
  have := IsUltrametricDist.isClopen_closedBall (0 : w.adicCompletion K) (lt_min hr one_pos).ne'
  exact (show (bl w (min r 1) (le_min hr.le zero_le_one) : Set (w.adicCompletion K)) = Metric.closedBall 0 (min r 1) from
    Set.ext fun x => mem_closedBall_zero_iff.symm) ▸ this.2

theorem exists_periods {h : w.adicCompletion K → ℂ} (hs : ArtinAllFieldsProofs.Z.IsLocalSchwartz w h) :
    ∀ᶠ y in 𝓝 (0 : w.adicCompletion K), ∀ x, h (x + y) = h x := by
  have h1 : ∀ᶠ y in 𝓝 (0 : w.adicCompletion K), ∀ x ∈ tsupport h, h (x + y) = h x := by
    refine hs.2.eventually_forall_of_forall_eventually fun x _ => ?_
    have hx := hs.1.eventually_eq x
    have t1 : Tendsto (fun z : w.adicCompletion K × w.adicCompletion K => z.2 + z.1) (𝓝 (0, x)) (𝓝 x) :=
      (continuous_snd.add continuous_fst).tendsto' _ _ (add_zero x)
    have t2 : Tendsto (fun z : w.adicCompletion K × w.adicCompletion K => z.2) (𝓝 (0, x)) (𝓝 x) :=
      continuous_snd.tendsto' _ _ rfl
    filter_upwards [t1.eventually hx, t2.eventually hx] with z a b
    exact a.trans b.symm
  have h2 : ∀ᶠ y in 𝓝 (0 : w.adicCompletion K), ∀ x ∈ tsupport h, h (x + -y) = h x :=
    (continuous_neg.tendsto' 0 0 neg_zero).eventually h1
  filter_upwards [h1, h2] with y a b x
  by_cases hx : x ∈ tsupport h
  · exact a x hx
  by_cases hy : x + y ∈ tsupport h
  · simpa using (b _ hy).symm
  · rw [image_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hy]

theorem mean_eq {h : w.adicCompletion K → ℂ} (hs : ArtinAllFieldsProofs.Z.IsLocalSchwartz w h) {Λ : AddSubgroup (w.adicCompletion K)}
    (ho : IsOpen (Λ : Set (w.adicCompletion K))) (hl : Λ ≤ OO w) (hp : ∀ x, ∀ y ∈ Λ, h (x + y) = h x) :
    mean w h = (∑ᶠ x : w.adicCompletion K ⧸ Λ, h x.out) / (Λ.relIndex (OO w) : ℂ) := by
  rw [← ArtinAllFieldsProofs.Z.KatzMeasureLocalInputs.headMeanExists_holds K w h hs Λ ho hl hp, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (index_ne_zero ho))]

theorem localSchwartz_comp_mul {h : w.adicCompletion K → ℂ} (hs : ArtinAllFieldsProofs.Z.IsLocalSchwartz w h) {r : w.adicCompletion K} (hr : r ≠ 0) :
    ArtinAllFieldsProofs.Z.IsLocalSchwartz w fun x => h (r * x) :=
  ⟨hs.1.comp_continuous (continuous_const.mul continuous_id), hs.2.comp_homeomorph (Homeomorph.mulLeft₀ r hr)⟩

def sc (r : (w.adicCompletion K)ˣ) (Λ : AddSubgroup (w.adicCompletion K)) : AddSubgroup (w.adicCompletion K) :=
  Λ.map (AddMonoidHom.mulLeft (r : w.adicCompletion K))

theorem mem_sc {r : (w.adicCompletion K)ˣ} {Λ : AddSubgroup (w.adicCompletion K)} {x : w.adicCompletion K} :
    x ∈ sc r Λ ↔ ((r⁻¹ : (w.adicCompletion K)ˣ) : w.adicCompletion K) * x ∈ Λ := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · exact fun h => ⟨_, h, by simp⟩

theorem sc_inj (r : (w.adicCompletion K)ˣ) : Function.Injective (AddMonoidHom.mulLeft (r : w.adicCompletion K)) :=
  mul_right_injective₀ r.ne_zero

theorem sc_mono (r : (w.adicCompletion K)ˣ) {A B : AddSubgroup (w.adicCompletion K)} (h : A ≤ B) : sc r A ≤ sc r B :=
  AddSubgroup.map_mono h

theorem relIndex_sc (r : (w.adicCompletion K)ˣ) (A B : AddSubgroup (w.adicCompletion K)) :
    (sc r A).relIndex (sc r B) = A.relIndex B :=
  AddSubgroup.relIndex_map_map_of_injective A B (sc_inj r)

theorem scale_localIntegers_le {r : (w.adicCompletion K)ˣ} (hr : lv w r ≤ 0) : sc r (OO w) ≤ OO w := by
  rintro _ ⟨y, hy, rfl⟩
  refine (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 ?_
  rw [AddMonoidHom.coe_mulLeft, map_mul]
  refine mul_le_one₀ ?_ zero_le ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 hy)
  rw [v_eq, ← WithZero.coe_one, WithZero.coe_le_coe]
  exact hr

theorem exists_unif (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) : ∃ ϖ : (w.adicCompletion K)ˣ, lv w ϖ = -1 := by
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer K
  have h0 : algebraMap K (w.adicCompletion K) π ≠ 0 := fun h => by
    have := Ad.v_alg (w := w) π
    rw [h, map_zero, hπ] at this
    exact WithZero.coe_ne_zero this.symm
  exact ⟨Units.mk0 _ h0, logValuation_eq_of_valued_eq (by rw [Units.val_mk0, Ad.v_alg, hπ]; rfl)⟩

theorem index_unit {r : (w.adicCompletion K)ˣ} (hr : lv w r = 0) : (sc r (OO w)).relIndex (OO w) = 1 := by
  refine AddSubgroup.relIndex_eq_one.2 fun x hx => mem_sc.2 ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 ?_)
  rw [map_mul, valuation_eq_one_iff_lv_eq_zero.2 (show lv w r⁻¹ = 0 by
    have := logValuation_mul₂ r r⁻¹
    rw [mul_inv_cancel, logValuation_eq_of_valued_eq (n := 0) (x := (1 : (w.adicCompletion K)ˣ)) (by simp)] at this
    omega), one_mul]
  exact (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 hx

theorem index_unif {r : (w.adicCompletion K)ˣ} (hr : lv w r = -1) : (sc r (OO w)).relIndex (OO w) = nrm K w := by
  let f : 𝓞 K →+ w.adicCompletion K := ((algebraMap K (w.adicCompletion K)).comp (algebraMap (𝓞 K) K)).toAddMonoidHom
  let g : 𝓞 K →+ (w.adicCompletion K ⧸ sc r (OO w)) := (QuotientAddGroup.mk' _).comp f
  have hv : ∀ x : w.adicCompletion K, x ∈ sc r (OO w) ↔ Valued.v x < 1 := by
    intro x
    rw [mem_sc]
    refine (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).trans ?_
    rw [map_mul, Units.val_inv_eq_inv_val, map_inv₀, v_eq, hr]
    rcases eq_or_ne (Valued.v x) 0 with h | h
    · simp [h]
    · obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.1 h
      rw [← hm, ← WithZero.coe_inv, ← WithZero.coe_mul, ← WithZero.coe_one, WithZero.coe_le_coe, WithZero.coe_lt_coe,
        ← Multiplicative.toAdd_le, ← Multiplicative.toAdd_lt]
      simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_one]
      omega
  have hker : g.ker = w.asIdeal.toAddSubgroup := by
    ext a
    rw [AddMonoidHom.mem_ker]
    show (QuotientAddGroup.mk (f a) : w.adicCompletion K ⧸ sc r (OO w)) = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff, hv]
    show Valued.v (algebraMap K (w.adicCompletion K) (algebraMap (𝓞 K) K a)) < 1 ↔ _
    rw [Ad.v_alg, w.valuation_lt_one_iff_mem]
    rfl
  have hrange : (g.range : Set _) = QuotientAddGroup.mk' (sc r (OO w)) '' (OO w : Set (w.adicCompletion K)) := by
    ext q
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨f a, (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 ((Ad.v_alg _).trans_le (w.valuation_le_one a)), rfl⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer K
      have hπ0 : π ≠ 0 := fun h => by rw [h, map_zero] at hπ; exact WithZero.coe_ne_zero hπ.symm
      obtain ⟨a, ha⟩ := Ad.approx_loc z hπ0
      have hπ1 : w.valuation K π < 1 := by
        rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]
        omega
      have ha1 : w.valuation K a ≤ 1 := by
        rw [← Ad.v_alg]
        have := Valuation.map_sub_le Valued.v ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 hz) (ha.trans hπ1.le)
        rwa [sub_sub_cancel] at this
      obtain ⟨b, hb⟩ := w.exists_valuation_sub_lt_of_integer (x := a) ha1
        (.mk0 (w.valuation K π) ((map_ne_zero _).2 hπ0))
      refine ⟨b, QuotientAddGroup.eq.2 ((hv _).2 ?_)⟩
      rw [show -f b + z = (z - algebraMap K (w.adicCompletion K) a) + -(algebraMap K (w.adicCompletion K) ((b : K) - a)) by
        simp [f, map_sub, RingOfIntegers.val]; abel]
      refine (Valuation.map_add _ _ _).trans_lt (max_lt (ha.trans_lt hπ1) ?_)
      rw [Valuation.map_neg, Ad.v_alg]
      exact lt_trans hb hπ1
  have k := AddSubgroup.relIndex_ker (OO w) (QuotientAddGroup.mk' (sc r (OO w)))
  rw [QuotientAddGroup.ker_mk'] at k
  rw [k, ← show g.range = (OO w).map (QuotientAddGroup.mk' (sc r (OO w))) from SetLike.coe_injective hrange]
  rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange g).toEquiv, hker, nrm, Ideal.absNorm_apply,
    Submodule.cardQuot_apply]
  rfl

theorem exists_dec (x : (w.adicCompletion K)ˣ) (ϖ : (w.adicCompletion K)ˣ) (hϖ : lv w ϖ = -1) :
    ∃ e : (w.adicCompletion K)ˣ, lv w e = 0 ∧ x = ϖ ^ (-lv w x) * e := by
  refine ⟨(ϖ ^ (-lv w x))⁻¹ * x, ?_, (mul_inv_cancel_left _ _).symm⟩
  have hz : ∀ n : ℤ, lv w (ϖ ^ n) = -n := fun n => logValuation_eq_of_valued_eq (by
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, v_eq, hϖ, ← WithZero.coe_zpow, ← ofAdd_zsmul]; simp)
  rw [logValuation_mul₂, ← zpow_neg, hz]
  omega

theorem mean_comp (r : (w.adicCompletion K)ˣ) {h : w.adicCompletion K → ℂ} (hs : ArtinAllFieldsProofs.Z.IsLocalSchwartz w h) :
    mean w (fun x => h (((r⁻¹ : (w.adicCompletion K)ˣ) : w.adicCompletion K) * x)) = (la w r : ℂ) * mean w h := by
  let Q : Subgroup (w.adicCompletion K)ˣ :=
  { carrier := {r | ∀ h, ArtinAllFieldsProofs.Z.IsLocalSchwartz w h → mean w (fun x => h (((r⁻¹ : (w.adicCompletion K)ˣ) : w.adicCompletion K) * x)) =
      (la w r : ℂ) * mean w h}
    one_mem' := fun h _ => by simp
    mul_mem' := fun {a b} ha hb h hh => by
      have := ha _ (localSchwartz_comp_mul hh b⁻¹.ne_zero)
      simp only [mul_inv_rev, Units.val_mul, mul_assoc, map_mul, Complex.ofReal_mul]
      rw [this, hb h hh]
    inv_mem' := fun {a} ha h hh => by
      have := ha _ (localSchwartz_comp_mul hh a.ne_zero)
      simp only [Units.mul_inv_cancel_left] at this
      simp only [inv_inv, map_inv, Complex.ofReal_inv]
      rw [this, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 (localAbs_pos a).ne')] }
  have key : ∀ r : (w.adicCompletion K)ˣ, lv w r ≤ 0 →
      ((sc r (OO w)).relIndex (OO w) : ℝ) * la w r = 1 → r ∈ Q := by
    intro r hr hi h hh
    obtain ⟨Λ, ho, hl, hp⟩ := exists_lat (exists_periods hh)
    have ho' : IsOpen (sc r Λ : Set (w.adicCompletion K)) := by
      have := ho.preimage (continuous_const_mul ((r⁻¹ : (w.adicCompletion K)ˣ) : w.adicCompletion K))
      convert this using 1
      exact Set.ext fun x => mem_sc
    have hl' : sc r Λ ≤ OO w := (sc_mono r hl).trans (scale_localIntegers_le hr)
    have hp' : ∀ x, ∀ y ∈ sc r Λ, h (((r⁻¹ : (w.adicCompletion K)ˣ) : w.adicCompletion K) * (x + y)) =
        h (((r⁻¹ : (w.adicCompletion K)ˣ) : w.adicCompletion K) * x) := fun x y hy => by
      rw [mul_add]; exact hp (mem_sc.1 hy) _
    rw [mean_eq (localSchwartz_comp_mul hh r⁻¹.ne_zero) ho' hl' hp', mean_eq hh ho hl fun x y hy => hp hy x,
      ← AddSubgroup.relIndex_mul_relIndex _ _ _ (sc_mono r hl) (scale_localIntegers_le hr), relIndex_sc]
    let e : (w.adicCompletion K ⧸ Λ) ≃+ (w.adicCompletion K ⧸ sc r Λ) := QuotientAddGroup.congr Λ (sc r Λ)
      { Equiv.mulLeft₀ (r : w.adicCompletion K) r.ne_zero with map_add' := mul_add _ } rfl
    have hsum : ∑ᶠ x : w.adicCompletion K ⧸ sc r Λ, h (((r⁻¹ : (w.adicCompletion K)ˣ) : w.adicCompletion K) * x.out) =
        ∑ᶠ x : w.adicCompletion K ⧸ Λ, h x.out := by
      rw [← finsum_comp_equiv e.toEquiv]
      refine finsum_congr fun q => ?_
      obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective q
      rw [out_eq (fun x y hy => hp hy x) g]
      refine (out_eq (h := fun x => h (((r⁻¹ : (w.adicCompletion K)ˣ) : w.adicCompletion K) * x)) hp' ((r : w.adicCompletion K) * g)).trans ?_
      rw [Units.inv_mul_cancel_left]
    rw [hsum, Nat.cast_mul, mul_div_assoc', div_eq_div_iff
      (mul_ne_zero (Nat.cast_ne_zero.2 (index_ne_zero ho)) (fun h0 => by
        rw [Nat.cast_eq_zero] at h0; simp [h0] at hi)) (Nat.cast_ne_zero.2 (index_ne_zero ho))]
    have hc : ((sc r (OO w)).relIndex (OO w) : ℂ) * (la w r : ℂ) = 1 := by exact_mod_cast hi
    linear_combination -(Λ.relIndex (OO w) : ℂ) * (∑ᶠ x : w.adicCompletion K ⧸ Λ, h x.out) * hc
  obtain ⟨ϖ, hϖ⟩ := exists_unif w
  obtain ⟨e, he, hre⟩ := exists_dec r ϖ hϖ
  suffices r ∈ Q from this h hs
  rw [hre]
  refine Q.mul_mem (Q.zpow_mem (key ϖ (by omega) ?_) _) (key e he.le ?_)
  · rw [index_unif hϖ, show la w ϖ = (nrm K w : ℝ) ^ lv w ϖ from rfl, hϖ, zpow_neg_one, mul_inv_cancel₀ (nrm_pos w).ne']
  · rw [index_unit he, localAbs_eq_one_of_unit (valuation_eq_one_iff_lv_eq_zero.2 he)]; simp

end ArtinAllFieldsLemmas.FiniteOrderTateZeta
