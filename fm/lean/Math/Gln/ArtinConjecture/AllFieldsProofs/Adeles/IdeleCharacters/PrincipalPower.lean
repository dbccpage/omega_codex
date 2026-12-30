import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasure.WellDefinedness
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele.PadicEmbeddings
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsLemmas.IdeleCharacterAlgebraicValues
open ArtinAllFieldsProofs.Z

variable {K : Type} [Field K] [NumberField K]

abbrev LocalIntegersAt (w : FinitePlaceType K) : Type := ↥(w.adicCompletionIntegers K)

theorem compactSpace_localIntegers (w : FinitePlaceType K) : CompactSpace (LocalIntegersAt w) :=
  isCompact_iff_compactSpace.1 (isCompact_iff_compactSpace.2
    (inferInstance : CompactSpace (w.adicCompletionIntegers K : Set (w.adicCompletion K))))

def singleHom (w : FinitePlaceType K) : LocalIntegersAt w →* FiniteAdeles₆ K where
  toFun z := RestrictedProduct.structureMap (fun v : FinitePlaceType K => v.adicCompletion K)
    (fun v => v.adicCompletionIntegers K) cofinite (MonoidHom.mulSingle (fun v : FinitePlaceType K => LocalIntegersAt v) w z)
  map_one' := by
    refine FiniteAdeleRing.ext _ fun v => ?_
    simp only [map_one]
    rfl
  map_mul' a b := by
    refine FiniteAdeleRing.ext _ fun v => ?_
    simp only [map_mul]
    rfl

theorem continuous_singleHom (w : FinitePlaceType K) : Continuous (singleHom w) :=
  RestrictedProduct.isEmbedding_structureMap.continuous.comp (continuous_mulSingle w)

def single (w : FinitePlaceType K) : (LocalIntegersAt w)ˣ →* (FiniteAdeles₆ K)ˣ := Units.map (singleHom w)

theorem continuous_single (w : FinitePlaceType K) : Continuous (single w) :=
  (continuous_singleHom w).units_map _

theorem single_self (w : FinitePlaceType K) (z : (LocalIntegersAt w)ˣ) :
    (single w z).val w = ((z : LocalIntegersAt w) : w.adicCompletion K) := by
  show ((MonoidHom.mulSingle (fun v : FinitePlaceType K => LocalIntegersAt v) w (z : LocalIntegersAt w) w : LocalIntegersAt w) : w.adicCompletion K) = _
  simp

theorem single_ne (w : FinitePlaceType K) (z : (LocalIntegersAt w)ˣ) {v : FinitePlaceType K} (h : v ≠ w) : (single w z).val v = 1 := by
  show ((MonoidHom.mulSingle (fun v : FinitePlaceType K => LocalIntegersAt v) w (z : LocalIntegersAt w) v : LocalIntegersAt v) : v.adicCompletion K) = _
  simp [h]

theorem val_mul (y y' : (FiniteAdeles₆ K)ˣ) (w : FinitePlaceType K) : (y * y').val w = y.val w * y'.val w := rfl

theorem exists_single (w : FinitePlaceType K) (y : (FiniteAdeles₆ K)ˣ) (h : Valued.v (y.val w) = 1) :
    ∃ z : (LocalIntegersAt w)ˣ, ((z : LocalIntegersAt w) : w.adicCompletion K) = y.val w := by
  have hm : y.val w ∈ w.adicCompletionIntegers K := h.le
  have hu : IsUnit (⟨y.val w, hm⟩ : LocalIntegersAt w) := HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.2 h
  exact ⟨hu.unit, rfl⟩

theorem exists_pow_mem {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (u : G) {N : Set G} (hN : N ∈ 𝓝 (1 : G)) : ∃ m : ℕ, 0 < m ∧ u ^ m ∈ N := by
  obtain ⟨c, hc⟩ := exists_clusterPt_of_compactSpace (Filter.map (fun n : ℕ => u ^ n) atTop)
  have hN' : N ∈ 𝓝 (c⁻¹ * c) := by rwa [inv_mul_cancel]
  have ht : (fun q : G × G => q.1⁻¹ * q.2) ⁻¹' N ∈ 𝓝 (c, c) :=
    (continuous_fst.inv.mul continuous_snd).continuousAt hN'
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 ht
  have hf : ∃ᶠ n in atTop, u ^ n ∈ A ∩ B :=
    clusterPt_iff_frequently.1 hc _ (inter_mem hA hB)
  obtain ⟨i, -, hi⟩ := frequently_atTop.1 hf 0
  obtain ⟨j, hj, hj'⟩ := frequently_atTop.1 hf (i + 1)
  refine ⟨j - i, by omega, ?_⟩
  have hm : (u ^ i)⁻¹ * u ^ j ∈ N := hAB (Set.mk_mem_prod hi.1 hj'.2)
  rwa [show u ^ j = u ^ i * u ^ (j - i) by rw [← pow_add, Nat.add_sub_cancel' (by omega)],
    inv_mul_cancel_left] at hm

theorem nat_sum_bound {F : Type} [NormedField F] [IsUltrametricDist F] {z : F} (hz : ‖z - 1‖ < 1) (r : ℕ) :
    ‖(∑ i ∈ Finset.range r, z ^ i) - (r : F)‖ ≤ ‖z - 1‖ := by
  have h1 : ‖z‖ ≤ 1 := by
    simpa using (IsUltrametricDist.norm_add_le_max (z - 1) 1).trans (max_le hz.le norm_one.le)
  have h2 : ∀ i : ℕ, ‖z ^ i - 1‖ ≤ ‖z - 1‖ := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have e : z ^ (i + 1) - 1 = z ^ i * (z - 1) + (z ^ i - 1) := by ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ih)
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h1)
  have e : (∑ i ∈ Finset.range r, z ^ i) - (r : F) = ∑ i ∈ Finset.range r, (z ^ i - 1) := by
    simp [Finset.sum_sub_distrib]
  rw [e]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => h2 i

theorem norm_pow_sub_one_le {F : Type} [NormedField F] [IsUltrametricDist F] {z : F} {c : ℝ} {r : ℕ}
    (hc : c < 1) (hz : ‖z - 1‖ ≤ c) (hr : ‖(r : F)‖ ≤ c) :
    ‖z ^ r - 1‖ ≤ c * ‖z - 1‖ := by
  rw [← geom_sum_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have := IsUltrametricDist.norm_add_le_max ((∑ i ∈ Finset.range r, z ^ i) - (r : F)) (r : F)
  rw [sub_add_cancel] at this
  exact this.trans (max_le ((nat_sum_bound (hz.trans_lt hc) r).trans hz) hr)

theorem tendsto_pow_pow {F : Type} [NormedField F] [IsUltrametricDist F] {z : F} {r : ℕ}
    (hz : ‖z - 1‖ < 1) (hr : ‖(r : F)‖ < 1) : Tendsto (fun j : ℕ => z ^ r ^ j) atTop (𝓝 1) := by
  obtain ⟨c, hc, h1, h2⟩ : ∃ c : ℝ, c < 1 ∧ ‖z - 1‖ ≤ c ∧ ‖(r : F)‖ ≤ c :=
    ⟨_, max_lt hz hr, le_max_left _ _, le_max_right _ _⟩
  have h0 : 0 ≤ c := (norm_nonneg _).trans h1
  have hb : ∀ j : ℕ, ‖z ^ r ^ j - 1‖ ≤ c * c ^ j := by
    intro j
    induction j with
    | zero => simpa using h1
    | succ j ih =>
      rw [pow_succ, pow_mul]
      refine (norm_pow_sub_one_le hc (ih.trans (mul_le_of_le_one_right h0 (pow_le_one₀ h0 hc.le))) h2).trans ?_
      rw [pow_succ' c j]
      exact mul_le_mul_of_nonneg_left ih h0
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun j => norm_nonneg _) hb ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 hc).const_mul c

theorem norm_pow_sub_one_eq {F : Type} [NormedField F] [IsUltrametricDist F] {u : F} {r : ℕ}
    (hu : ‖u - 1‖ < 1) (hr : ‖(r : F)‖ = 1) (j : ℕ) : ‖u ^ r ^ j - 1‖ = ‖u - 1‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_mul, ← geom_sum_mul, norm_mul]
    have h := (nat_sum_bound (ih.trans_lt hu) r).trans_lt (ih.trans_lt hu)
    have e : ‖∑ i ∈ Finset.range r, (u ^ r ^ j) ^ i‖ = 1 := by
      rw [← hr]
      conv_lhs => rw [← sub_add_cancel (∑ i ∈ Finset.range r, (u ^ r ^ j) ^ i) (r : F)]
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hr]; exact h.ne), max_eq_right (by rw [hr]; exact h.le)]
    rw [e, one_mul, ih]

theorem exists_pi (w : FinitePlaceType K) : ∃ x : Kˣ,
    w.valuation K (x : K) = WithZero.exp (-(Fintype.card (ClassGroup (𝓞 K)) : ℤ)) ∧
      ∀ v : FinitePlaceType K, v ≠ w → v.valuation K (x : K) = 1 := by
  set h := Fintype.card (ClassGroup (𝓞 K))
  have hp : (w.asIdeal ^ h).IsPrincipal := by
    have hI : w.asIdeal ∈ nonZeroDivisors (Ideal (𝓞 K)) := mem_nonZeroDivisors_of_ne_zero w.ne_bot
    rw [← ClassGroup.mk0_eq_one_iff (pow_mem hI h)]
    rw [← SubmonoidClass.mk_pow w.asIdeal hI h, map_pow]
    exact pow_card_eq_one
  obtain ⟨a, ha⟩ := hp.principal
  have ha' : w.asIdeal ^ h = Ideal.span {a} := ha
  have hmem : a ∈ w.asIdeal ^ h := ha' ▸ Ideal.mem_span_singleton_self a
  have a0 : a ≠ 0 := by
    rintro rfl
    exact pow_ne_zero h w.ne_bot (ha'.trans (by simp))
  refine ⟨Units.mk0 (algebraMap (𝓞 K) K a) (by simpa using a0), ?_, fun v hv => ?_⟩
  · rw [Units.val_mk0, HeightOneSpectrum.valuation_of_algebraMap]
    refine le_antisymm ((w.intValuation_le_pow_iff_mem a h).2 hmem) ?_
    obtain ⟨e, he⟩ : ∃ e : ℤ, w.intValuation a = WithZero.exp e :=
      ⟨_, (WithZero.exp_log (w.intValuation_ne_zero a a0)).symm⟩
    rw [he, WithZero.exp_le_exp]
    by_contra hc
    have h1 : a ∈ w.asIdeal ^ (h + 1) := (w.intValuation_le_pow_iff_mem a (h + 1)).1 (by
      rw [he, WithZero.exp_le_exp]; push_cast; omega)
    have h2 : w.asIdeal ^ h ≤ w.asIdeal ^ (h + 1) := ha' ▸ (Ideal.span_singleton_le_iff_mem _).2 h1
    exact h2.not_gt (Ideal.pow_right_strictAnti _ w.ne_bot w.isPrime.ne_top (Nat.lt_succ_self h))
  · rw [Units.val_mk0, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
    intro hav
    have h1 : w.asIdeal ^ h ≤ v.asIdeal := ha' ▸ (Ideal.span_singleton_le_iff_mem _).2 hav
    exact hv (HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isPrime.ne_top (v.isPrime.le_of_pow_le h1)).symm)

theorem exists_principal (y : (FiniteAdeles₆ K)ˣ) : ∃ x : Kˣ, ∀ v : FinitePlaceType K,
    Valued.v ((y ^ Fintype.card (ClassGroup (𝓞 K)) * Units.map (algebraMap K (FiniteAdeles₆ K)).toMonoidHom x).val v) = 1 := by
  obtain ⟨h0, h1⟩ := FiniteAdeleRing.isUnit_iff.1 y.isUnit
  rw [eventually_cofinite] at h1
  choose π hπ hπ' using exists_pi (K := K)
  set h := Fintype.card (ClassGroup (𝓞 K))
  let e : FinitePlaceType K → ℤ := fun v => WithZero.log (Valued.v (y.val v))
  refine ⟨∏ w ∈ h1.toFinset, π w ^ e w, fun v => ?_⟩
  have hv : Valued.v (y.val v) = WithZero.exp (e v) :=
    (WithZero.exp_log ((Valuation.ne_zero_iff _).2 (h0 v))).symm
  have hx : v.valuation K ((∏ w ∈ h1.toFinset, π w ^ e w : Kˣ) : K) = WithZero.exp (-(h : ℤ) * e v) := by
    rw [Units.coe_prod, map_prod, Finset.prod_eq_single v]
    · rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hπ, ← WithZero.exp_zsmul, smul_eq_mul, mul_comm]
    · intro w _ hw
      rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hπ' w v hw.symm, one_zpow]
    · intro hn
      rw [Set.Finite.mem_toFinset] at hn
      have : Valued.v (y.val v) = 1 := not_not.1 hn
      simp [e, this]
  have hpow : (y ^ h).val v = y.val v ^ h := map_pow (ArtinSoluble.Z.K.Ad.ev v) y.val h
  show Valued.v ((y ^ h).val v * algebraMap K (FiniteAdeles₆ K) _ v) = 1
  rw [map_mul, hpow, map_pow, hv, FiniteAdeleRing.algebraMap_apply,
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation', hx, ← WithZero.exp_nsmul, ← WithZero.exp_add]
  simp

end ArtinAllFieldsLemmas.IdeleCharacterAlgebraicValues
