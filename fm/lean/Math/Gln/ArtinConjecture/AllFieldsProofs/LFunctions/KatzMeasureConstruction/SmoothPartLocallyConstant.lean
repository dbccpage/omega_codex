import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureConstruction.SmoothPartNearOne
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsLemmas.KatzTestFunctionSplitting
open ArtinAllFieldsProofs.Z

variable {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {E : Type} [Field E] [NumberField E] {ιE : E →+* ℂ}
variable {K : Type} [Field K] [NumberField K]

theorem exists_emb (ι : ℂ →+* ℂ_[p]) (σ : K →+* ℂ) : ∃ e : FiniteAdeles₆ K →+* ℂ_[p],
    (∀ x, ArtinSoluble.Z.K.padicEmb ι σ x = e x) ∧ ∀ x : K, e (algebraMap K (FiniteAdeles₆ K) x) = ι (σ x) := by
  obtain ⟨w, h, -⟩ := ArtinSoluble.Z.K.Ad.existsUnique_induces ι σ
  obtain ⟨e, -, a, -, b⟩ := ArtinSoluble.Z.K.Ad.padicEmb_spec h
  exact ⟨e.comp (ArtinSoluble.Z.K.Ad.ev w), b, a⟩

theorem emb_mul (σ : K →+* ℂ) (x y : FiniteAdeles₆ K) :
    ArtinSoluble.Z.K.padicEmb ι σ (x * y) = ArtinSoluble.Z.K.padicEmb ι σ x * ArtinSoluble.Z.K.padicEmb ι σ y := by
  obtain ⟨e, h, -⟩ := exists_emb ι σ
  simp [h]

theorem emb_one (σ : K →+* ℂ) : ArtinSoluble.Z.K.padicEmb ι σ (1 : FiniteAdeles₆ K) = 1 := by
  obtain ⟨e, h, -⟩ := exists_emb ι σ
  simp [h]

theorem emb_ne (σ : K →+* ℂ) (u : (FiniteAdeles₆ K)ˣ) : ArtinSoluble.Z.K.padicEmb ι σ u.val ≠ 0 := by
  obtain ⟨e, h, -⟩ := exists_emb ι σ
  rw [h]; exact (u.isUnit.map e).ne_zero

theorem emb_congr {σ : K →+* ℂ} {w : FinitePlaceType K} (h : ArtinSoluble.Z.K.Induces ι σ w) {x y : FiniteAdeles₆ K} (e : x w = y w) :
    ArtinSoluble.Z.K.padicEmb ι σ x = ArtinSoluble.Z.K.padicEmb ι σ y := by
  obtain ⟨f, -, -, -, b⟩ := ArtinSoluble.Z.K.Ad.padicEmb_spec h
  rw [b, b, e]

variable [Algebra E K] {S : Set (FinitePlaceType K)}

theorem ind_mem (lev : IsLevel ι E ιE K S) {σ : K →+* ℂ} {w : FinitePlaceType K} (h : ArtinSoluble.Z.K.Induces ι σ w) : w ∈ S := by
  by_cases hs : σ ∈ Φ E ιE K
  · exact lev.P_sub ⟨σ, hs, h⟩
  · exact lev.ConjugatePlaces_subset ⟨σ, hs, h⟩

theorem p_mem (lev : IsLevel ι E ιE K S) {w : FinitePlaceType K} (h : (p : 𝓞 K) ∈ w.asIdeal) : w ∈ S :=
  let ⟨_, hσ⟩ := (ArtinSoluble.Z.K.Ad.exists_induces ι w).2 h
  ind_mem lev hσ

theorem not_mem_P (hs : Std ι E ιE) {σ : K →+* ℂ} {w : FinitePlaceType K} (hσ : σ ∉ Φ E ιE K)
    (h : ArtinSoluble.Z.K.Induces ι σ w) : w ∉ P ι E ιE K := by
  rintro ⟨τ, hτ, h'⟩
  simp only [Φ, Finset.mem_filter, Finset.mem_univ, true_and] at hσ hτ
  obtain ⟨x, h1, h2⟩ := hs.split
  have hne : ιE ≠ ComplexEmbedding.conjugate ιE := fun e => by rw [← e] at h2; exact absurd h1 (not_lt.2 h2)
  have all : ({ιE, ComplexEmbedding.conjugate ιE} : Finset (E →+* ℂ)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair hne, Embeddings.card, hs.quad])
  have hσ' : σ.comp (algebraMap E K) = ComplexEmbedding.conjugate ιE := by
    have := (all.symm ▸ Finset.mem_univ (σ.comp (algebraMap E K)) :
      σ.comp (algebraMap E K) ∈ ({ιE, ComplexEmbedding.conjugate ιE} : Finset (E →+* ℂ)))
    simpa [hσ] using this
  have e1 : ((algebraMap (𝓞 E) (𝓞 K) x : 𝓞 K) : K) = algebraMap E K x := rfl
  have m : algebraMap (𝓞 E) (𝓞 K) x ∈ w.asIdeal := (h' _).2 (by
    rw [e1, show τ (algebraMap E K x) = ιE x from RingHom.congr_fun hτ (x : E)]; exact h1)
  have := (h _).1 m
  rw [e1, show σ (algebraMap E K x) = ComplexEmbedding.conjugate ιE x from RingHom.congr_fun hσ' (x : E)] at this
  exact absurd this (not_lt.2 h2)

variable {χ : Gal K S →* ℂ_[p]ˣ} {k : (K →+* ℂ) → ℤ}

omit [Algebra E K] in
theorem cls_eq_one {u : (FiniteAdeles₆ K)ˣ} (h : ∀ w, (w ∈ S → u.val w = 1) ∧ (w ∉ S → Valued.v (u.val w) = 1)) :
    cls K S u = 1 :=
  (QuotientGroup.eq_one_iff u).2 (Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_right (Subgroup.subset_closure h)))

omit [Algebra E K] in
theorem cls_alg (x : Kˣ) : cls K S (Units.map (algebraMap K (FiniteAdeles₆ K)).toMonoidHom x) = 1 :=
  (QuotientGroup.eq_one_iff _).2 (Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_left ⟨x, rfl⟩))

omit [Algebra E K] in
theorem smoothPart_mul₂ (u v : (FiniteAdeles₆ K)ˣ) : sm ι χ k (u * v) = sm ι χ k u * sm ι χ k v := by
  simp only [sm, Units.val_mul, emb_mul, mul_zpow, Finset.prod_mul_distrib]
  rw [show cls K S (u * v) = cls K S u * cls K S v from rfl, map_mul, Units.val_mul]
  ring

omit [Algebra E K] in
theorem smoothPart_one₂ : sm ι χ k 1 = 1 := by
  simp [sm, emb_one, show cls K S (1 : (FiniteAdeles₆ K)ˣ) = 1 from rfl]

omit [Algebra E K] in
theorem smoothPart_ne_zero (u : (FiniteAdeles₆ K)ˣ) : sm ι χ k u ≠ 0 :=
  mul_ne_zero (Units.ne_zero _) (Finset.prod_ne_zero_iff.2 fun σ _ => zpow_ne_zero _ (emb_ne σ u))

omit [Algebra E K] in
theorem smoothPart_pow (u : (FiniteAdeles₆ K)ˣ) (n : ℕ) : sm ι χ k (u ^ n) = sm ι χ k u ^ n := by
  induction n with
  | zero => simp [smoothPart_one₂]
  | succ n ih => rw [pow_succ, pow_succ, smoothPart_mul₂, ih]

theorem smoothPart_eq_one_of_unit_outside (lev : IsLevel ι E ιE K S) {u : (FiniteAdeles₆ K)ˣ}
    (h : ∀ w, (w ∈ S → u.val w = 1) ∧ (w ∉ S → Valued.v (u.val w) = 1)) : sm ι χ k u = 1 := by
  have e : ∀ σ : K →+* ℂ, ArtinSoluble.Z.K.padicEmb ι σ u.val = 1 := fun σ => by
    obtain ⟨w, hw, -⟩ := ArtinSoluble.Z.K.Ad.existsUnique_induces ι σ
    exact (emb_congr hw (y := 1) ((h w).1 (ind_mem lev hw))).trans (emb_one σ)
  simp [sm, cls_eq_one h, e]

theorem smoothPart_congr_of_isLevel (lev : IsLevel ι E ιE K S) {u v : (FiniteAdeles₆ K)ˣ} (h : ∀ w ∈ S, u.val w = v.val w)
    (h' : ∀ w ∉ S, Valued.v (u.val w) = Valued.v (v.val w)) : sm ι χ k u = sm ι χ k v := by
  rw [show u = v * (v⁻¹ * u) by group, smoothPart_mul₂, smoothPart_eq_one_of_unit_outside lev (u := v⁻¹ * u), mul_one]
  intro w
  rw [mul_apply', inv_apply']
  refine ⟨fun hw => by rw [h w hw, inv_mul_cancel₀ (apply_ne v w)], fun hw => ?_⟩
  rw [map_mul, map_inv₀, h' w hw, inv_mul_cancel₀]
  simpa using apply_ne v w

omit [Algebra E K] in
theorem continuous_smoothPart (hc : Cont (G := Gal K S) χ) : Continuous fun u : (FiniteAdeles₆ K)ˣ => sm ι χ k u :=
  (hc.comp QuotientGroup.continuous_mk).mul (continuous_finsetProd _ fun σ _ =>
    ((ArtinSoluble.Z.K.Ad.continuous_padicEmb ι σ).comp Units.continuous_val).zpow₀ _ fun u => Or.inl (emb_ne σ u))

theorem smoothPart_near (lev : IsLevel ι E ιE K S) (hc : Cont (G := Gal K S) χ) (ha : IsAlg ι χ k) :
    ∀ᶠ u : (FiniteAdeles₆ K)ˣ in 𝓝 1, sm ι χ k u = 1 := by
  obtain ⟨n, hn⟩ := ha
  have c1 : ∀ᶠ u : (FiniteAdeles₆ K)ˣ in 𝓝 1, ∀ w, Valued.v (u.val w) = 1 :=
    isOpen_unit.mem_nhds fun w => by rw [one_apply', map_one]
  have c2 : ∀ᶠ u : (FiniteAdeles₆ K)ˣ in 𝓝 1, ∀ w ∈ S,
      ‖u.val w - 1‖ < 1 ∧ ‖u.val w - 1‖ ≤ ‖(p : w.adicCompletion K) ^ n‖ := by
    rw [lev.finite.eventually_all]
    intro w _
    have c : Tendsto (fun u : (FiniteAdeles₆ K)ˣ => u.val w - 1) (𝓝 1) (𝓝 0) :=
      (((ArtinSoluble.Z.K.Ad.continuous_ev w).comp Units.continuous_val).sub continuous_const).tendsto' _ _ (sub_self _)
    have hp : (p : w.adicCompletion K) ^ n ≠ 0 := pow_ne_zero _ (by
      rw [← map_natCast (algebraMap K (w.adicCompletion K))]
      exact (map_ne_zero _).2 (NeZero.ne _))
    exact ((tendsto_zero_iff_norm_tendsto_zero.1 c).eventually_lt_const one_pos).and
      ((tendsto_zero_iff_norm_tendsto_zero.1 c).eventually_le_const (norm_pos_iff.2 hp))
  have c3 : ∀ᶠ u : (FiniteAdeles₆ K)ˣ in 𝓝 1, ‖sm ι χ k u - 1‖ < 1 := by
    have c : Tendsto (fun u : (FiniteAdeles₆ K)ˣ => sm ι χ k u - 1) (𝓝 1) (𝓝 0) :=
      ((continuous_smoothPart hc).sub continuous_const).tendsto' _ _ (by simp [smoothPart_one₂])
    exact (tendsto_zero_iff_norm_tendsto_zero.1 c).eventually_lt_const one_pos
  filter_upwards [c1, c2, c3] with u h1 h2 h3
  let A : Set (FinitePlaceType K) := {w | (p : 𝓞 K) ∈ w.asIdeal}
  let B : Set (FinitePlaceType K) := S \ A
  have near : Near (p := p) n (comb A u) := fun w => by
    refine ⟨fun h => ?_, fun h => by rw [comb_apply, if_neg (show w ∉ A from h)]⟩
    rw [comb_apply, if_pos (show w ∈ A from h)]
    exact Valued.toNormedField.norm_le_iff.1 (h2 w (p_mem lev h)).2
  have sA : sm ι χ k (comb A u) = 1 := by
    rw [sm, hn _ near, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun σ _ => by rw [zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ (emb_ne σ _))]
  have e : sm ι χ k u = sm ι χ k (comb B u) := by
    rw [← one_mul (sm ι χ k (comb B u)), ← sA, ← smoothPart_mul₂]
    refine smoothPart_congr_of_isLevel lev (fun w hw => ?_) fun w hw => ?_
    · rw [mul_apply', comb_apply, comb_apply]
      by_cases h : w ∈ A <;> simp [B, h, hw]
    · have : w ∉ A := fun h => hw (p_mem lev h)
      rw [mul_apply', comb_apply, comb_apply]
      simp [B, this, hw, h1 w]
  let M : ℕ := ∏ w ∈ lev.finite.toFinset.filter (fun w => (p : 𝓞 K) ∉ w.asIdeal), Ideal.absNorm w.asIdeal
  have hM : ∀ w ∈ B, ‖(M : w.adicCompletion K)‖ < 1 := fun w hw => by
    rw [← map_natCast (algebraMap K (w.adicCompletion K))]
    refine Valued.toNormedField.norm_lt_one_iff.2 ((ArtinSoluble.Z.K.Ad.v_alg _).trans_lt ?_)
    rw [show ((M : ℕ) : K) = ((M : 𝓞 K) : K) by simp]
    refine (w.valuation_lt_one_iff_mem _).2 (Ideal.mem_of_dvd _ (Nat.cast_dvd_cast (Finset.dvd_prod_of_mem _ ?_))
      (Ideal.absNorm_mem w.asIdeal))
    exact Finset.mem_filter.2 ⟨lev.finite.mem_toFinset.2 hw.1, hw.2⟩
  have hM' : ‖(M : ℂ_[p])‖ = 1 := by
    rw [Nat.cast_prod, norm_prod]
    refine Finset.prod_eq_one fun w hw => (IsUltrametricDist.norm_natCast_le_one _ _).eq_of_not_lt fun l => ?_
    exact not_dvd_absNorm Fact.out (Finset.mem_filter.1 hw).2 (ArtinSoluble.Z.K.Ad.norm_nat.1 l)
  rw [e] at h3 ⊢
  refine eq_one_of_tendsto h3 hM' ?_
  simpa [Function.comp_def, smoothPart_pow, smoothPart_one₂] using
    ((continuous_smoothPart (k := k) hc).tendsto 1).comp (tendsto_comb B u (fun w hw => (h2 w hw.1).1) hM)

theorem smoothPart_locally (lev : IsLevel ι E ιE K S) (hc : Cont (G := Gal K S) χ) (ha : IsAlg ι χ k) :
    IsLocallyConstant fun u : (FiniteAdeles₆ K)ˣ => sm ι χ k u := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun u => ?_
  have c : Tendsto (fun v : (FiniteAdeles₆ K)ˣ => u⁻¹ * v) (𝓝 u) (𝓝 1) :=
    (continuous_const.mul continuous_id).tendsto' _ _ (inv_mul_cancel u)
  filter_upwards [c.eventually (smoothPart_near lev hc ha)] with v hv
  rw [show v = u * (u⁻¹ * v) by group, smoothPart_mul₂, hv, mul_one]

omit [Algebra E K] in
theorem smoothPart_principal_mem_range (x : Kˣ) : sm ι χ k (Units.map (algebraMap K (FiniteAdeles₆ K)).toMonoidHom x) ∈ Set.range ι := by
  refine ⟨∏ σ, σ x.val ^ (-k σ), ?_⟩
  rw [sm, cls_alg, map_one, Units.val_one, one_mul, map_prod]
  refine Finset.prod_congr rfl fun σ _ => ?_
  obtain ⟨e, h, h'⟩ := exists_emb ι σ
  rw [map_zpow₀, h]
  exact congrArg (· ^ (-k σ)) (h' x.val).symm

theorem range_root {z : ℂ_[p]} {m : ℕ} (hm : 0 < m) (h : z ^ m ∈ Set.range ι) : z ∈ Set.range ι := by
  obtain ⟨c, hc⟩ := h
  rcases eq_or_ne z 0 with rfl | hz
  · exact ⟨0, map_zero ι⟩
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c hm
  have hd0 : ι d ≠ 0 := fun e => pow_ne_zero m hz (by rw [← hc, ← hd, map_pow, e, zero_pow hm.ne'])
  have : NeZero m := ⟨hm.ne'⟩
  have r1 : (z / ι d) ^ m = 1 := by
    rw [div_pow, ← map_pow, hd, hc, div_self (pow_ne_zero m hz)]
  obtain ⟨i, -, hi⟩ := ((Complex.isPrimitiveRoot_exp m hm.ne').map_of_injective ι.injective).eq_pow_of_pow_eq_one r1
  exact ⟨_ ^ i * d, by rw [map_mul, map_pow, hi, div_mul_cancel₀ z hd0]⟩

theorem smoothPart_unit (lev : IsLevel ι E ιE K S) (hc : Cont (G := Gal K S) χ) (ha : IsAlg ι χ k) {u : (FiniteAdeles₆ K)ˣ}
    (hu : ∀ w, Valued.v (u.val w) = 1) : sm ι χ k u ∈ Set.range ι := by
  have hi : ∀ i : ℕ, u ^ i ∈ {v : (FiniteAdeles₆ K)ˣ | v.val ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K ∧ (v⁻¹).val ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K} := fun i => by
    refine ⟨?_, ?_⟩
    · rw [Units.val_pow_eq_pow_val]; exact pow_mem (show u.val ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K from fun w => (hu w).le) i
    · rw [← inv_pow, Units.val_pow_eq_pow_val]
      refine pow_mem (show (u⁻¹).val ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K from fun w => ?_) i
      change Valued.v ((u⁻¹).val w) ≤ 1
      simp [inv_apply', hu w]
  obtain ⟨x, -, hx⟩ := isCompact_unit.exists_mapClusterPt (f := atTop)
    (tendsto_principal.2 (Eventually.of_forall hi : ∀ᶠ i : ℕ in atTop, _))
  have fr : ∃ᶠ i : ℕ in atTop, sm ι χ k (u ^ i) = sm ι χ k x :=
    mapClusterPt_iff_frequently.1 hx {v | sm ι χ k v = sm ι χ k x}
      ((IsLocallyConstant.iff_eventually_eq _).1 (smoothPart_locally lev hc ha) x)
  obtain ⟨i, hi⟩ := fr.exists
  obtain ⟨j, hj, hij⟩ := (fr.and_eventually (eventually_gt_atTop i)).exists
  refine range_root (Nat.sub_pos_of_lt hij) ⟨1, ?_⟩
  rw [map_one]
  have e := hj.trans hi.symm
  rw [smoothPart_pow, smoothPart_pow, ← Nat.add_sub_cancel' hij.le, pow_add] at e
  exact ((mul_eq_left₀ (pow_ne_zero _ (smoothPart_ne_zero u))).1 e).symm

omit [Algebra E K] in
theorem exists_gen (w : FinitePlaceType K) :
    ∃ π : Kˣ, w.valuation K π.val < 1 ∧ ∀ w', w' ≠ w → w'.valuation K π.val = 1 := by
  obtain ⟨h, hh, π, hπ⟩ : ∃ h : ℕ, h ≠ 0 ∧ ∃ π : 𝓞 K, w.asIdeal ^ h = Ideal.span {π} := by
    let I : nonZeroDivisors (Ideal (𝓞 K)) := ⟨w.asIdeal, mem_nonZeroDivisors_iff_ne_zero.2 w.ne_bot⟩
    let c : ClassGroup (𝓞 K) := ClassGroup.mk0 I
    obtain ⟨h, hh, e⟩ := (isOfFinOrder_of_finite c).exists_pow_eq_one
    have e' : ClassGroup.mk0 (I ^ h) = 1 := (map_pow ClassGroup.mk0 I h).trans e
    obtain ⟨π, hπ⟩ := ((ClassGroup.mk0_eq_one_iff (I ^ h).2).1 e').principal
    exact ⟨h, hh.ne', π, hπ⟩
  have hne : (π : K) ≠ 0 := by
    simp only [ne_eq, RingOfIntegers.coe_eq_zero_iff]
    rintro rfl
    exact pow_ne_zero h w.ne_bot (by simpa using hπ)
  refine ⟨Units.mk0 (π : K) hne, (w.valuation_lt_one_iff_mem π).2 (Ideal.pow_le_self hh (hπ ▸ Ideal.mem_span_singleton_self π)),
    fun w' hw' => (w'.valuation_le_one π).eq_of_not_lt fun l => hw' ?_⟩
  have : w.asIdeal ^ h ≤ w'.asIdeal := hπ ▸ (Ideal.span_singleton_le_iff_mem _).2 ((w'.valuation_lt_one_iff_mem π).1 l)
  exact HeightOneSpectrum.ext (w.isMaximal.eq_of_le w'.isPrime.ne_top (w'.isPrime.le_of_pow_le this)).symm

theorem smoothPart_range (lev : IsLevel ι E ιE K S) (hc : Cont (G := Gal K S) χ) (ha : IsAlg ι χ k) (u : (FiniteAdeles₆ K)ˣ) :
    sm ι χ k u ∈ Set.range ι := by
  have hf : {w : FinitePlaceType K | Valued.v (u.val w) ≠ 1}.Finite := by
    refine (((u.val.2.and (u⁻¹).val.2)).mono fun w hw => le_antisymm hw.1 ?_ :
      ∀ᶠ w in cofinite, Valued.v (u.val w) = 1)
    have hb : Valued.v ((u⁻¹).val w) ≤ 1 := hw.2
    rw [inv_apply', map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa using apply_ne u w))] at hb
    exact hb
  suffices ∀ s : Finset (FinitePlaceType K), ∀ v : (FiniteAdeles₆ K)ˣ, (∀ w ∉ s, Valued.v (v.val w) = 1) → sm ι χ k v ∈ Set.range ι from
    this hf.toFinset u fun w hw => not_not.1 fun h => hw (hf.mem_toFinset.2 h)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun v hv => smoothPart_unit lev hc ha fun w => hv w (Finset.notMem_empty w)
  | insert w s hws ih =>
    intro v hv
    obtain ⟨π, hπ, hπw⟩ := exists_gen w
    obtain ⟨a, ha'⟩ : ∃ a : ℤ, Valued.v (v.val w) = WithZero.exp a :=
      ⟨_, (WithZero.exp_log (by simpa using apply_ne v w)).symm⟩
    obtain ⟨b, hb⟩ : ∃ b : ℤ, w.valuation K π.val = WithZero.exp b :=
      ⟨_, (WithZero.exp_log (by simp)).symm⟩
    have hb0 : b < 0 := by rw [hb, ← WithZero.exp_zero] at hπ; exact WithZero.exp_lt_exp.1 hπ
    let q : Kˣ := π ^ a
    let P0 := Units.map (algebraMap K (FiniteAdeles₆ K)).toMonoidHom q
    have hq : ∀ w' : FinitePlaceType K, Valued.v (P0.val w') = w'.valuation K π.val ^ a := fun w' => by
      rw [show P0.val w' = algebraMap K (w'.adicCompletion K) q.val from rfl, ArtinSoluble.Z.K.Ad.v_alg]
      simp [q]
    have H := ih (v ^ b.natAbs * P0) fun w' hw' => by
      rw [mul_apply', map_mul, hq, Units.val_pow_eq_pow_val,
        show (v.val ^ b.natAbs) w' = v.val w' ^ b.natAbs from rfl, map_pow]
      rcases eq_or_ne w' w with rfl | ne
      · rw [ha', hb, ← WithZero.exp_nsmul, ← WithZero.exp_zsmul, ← WithZero.exp_add, ← WithZero.exp_zero]
        congr 1
        simp only [nsmul_eq_mul, smul_eq_mul]
        rw [show ((b.natAbs : ℕ) : ℤ) = -b by omega]
        ring
      · rw [hv w' (by simp [ne, hw']), hπw w' ne, one_pow, one_zpow, mul_one]
    refine range_root (m := b.natAbs) (by omega) ?_
    obtain ⟨c, hc'⟩ := H
    obtain ⟨d, hd⟩ := smoothPart_principal_mem_range (ι := ι) (χ := χ) (k := k) q
    refine ⟨c / d, ?_⟩
    rw [map_div₀, hc', hd, smoothPart_mul₂, smoothPart_pow, mul_div_assoc, div_self (smoothPart_ne_zero _), mul_one]

theorem inv_spec {z : ℂ_[p]} (h : z ∈ Set.range ι) : ι (inv ι z) = z :=
  Classical.epsilon_spec h

end ArtinAllFieldsLemmas.KatzTestFunctionSplitting
