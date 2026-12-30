import Gln.ArtinConjecture.AllFieldsProofs.Adeles.IdeleCharacters.PrincipalPower
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsLemmas.IdeleCharacterAlgebraicValues
open ArtinAllFieldsProofs.Z

variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]}

theorem exists_emb (ι : ℂ →+* ℂ_[p]) (σ : K →+* ℂ) : ∃ (w : FinitePlaceType K) (e : FiniteAdeles₆ K →+* ℂ_[p]),
    ArtinSoluble.Z.K.Induces ι σ w ∧ ArtinSoluble.Z.K.padicEmb ι σ = e ∧ (∀ x : K, e (algebraMap K _ x) = ι (σ x)) ∧
      ∀ y : FiniteAdeles₆ K, y w = 1 → e y = 1 := by
  obtain ⟨w, hw, -⟩ := ArtinSoluble.Z.K.Ad.existsUnique_induces ι σ
  obtain ⟨e, -, he, -, he'⟩ := ArtinSoluble.Z.K.Ad.padicEmb_spec hw
  exact ⟨w, e.comp (ArtinSoluble.Z.K.Ad.ev w), hw, funext he', he, fun y hy => (congrArg e hy).trans e.map_one⟩

theorem emb_ne_zero (σ : K →+* ℂ) (y : (FiniteAdeles₆ K)ˣ) : ArtinSoluble.Z.K.padicEmb ι σ y.val ≠ 0 := by
  obtain ⟨w, e, -, he, -⟩ := exists_emb ι σ
  rw [he]
  exact (y.isUnit.map e).ne_zero

variable {S : Set (FinitePlaceType K)} (χ : Gal K S →* ℂ_[p]ˣ) (k : (K →+* ℂ) → ℤ)

theorem smoothPart_one : sm ι χ k 1 = 1 := by
  rw [sm, show cls K S 1 = 1 from rfl, map_one, Units.val_one, one_mul]
  refine Finset.prod_eq_one fun σ _ => ?_
  obtain ⟨w, e, -, he, -⟩ := exists_emb ι σ
  rw [he]
  simp

theorem smoothPart_mul (y y' : (FiniteAdeles₆ K)ˣ) : sm ι χ k (y * y') = sm ι χ k y * sm ι χ k y' := by
  simp only [sm]
  rw [show cls K S (y * y') = cls K S y * cls K S y' from rfl, map_mul, Units.val_mul, mul_mul_mul_comm,
    ← Finset.prod_mul_distrib]
  refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun σ _ => ?_)
  obtain ⟨w, e, -, he, -⟩ := exists_emb ι σ
  rw [he, ← mul_zpow, Units.val_mul, map_mul]

def smoothPartHom (ι : ℂ →+* ℂ_[p]) : (FiniteAdeles₆ K)ˣ →* ℂ_[p] where
  toFun := sm ι χ k
  map_one' := smoothPart_one χ k
  map_mul' := smoothPart_mul χ k

theorem sm_principal_eq_prod_embedding (x : Kˣ) :
    sm ι χ k (Units.map (algebraMap K (FiniteAdeles₆ K)).toMonoidHom x) = ι (∏ σ : K →+* ℂ, σ (x : K) ^ (-k σ)) := by
  have h : cls K S (Units.map (algebraMap K (FiniteAdeles₆ K)).toMonoidHom x) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_left ⟨x, rfl⟩))
  rw [sm, h, map_one, Units.val_one, one_mul, map_prod]
  refine Finset.prod_congr rfl fun σ _ => ?_
  obtain ⟨w, e, -, he, he', -⟩ := exists_emb ι σ
  rw [he, map_zpow₀]
  exact congrArg (· ^ (-k σ)) (he' x)

theorem smoothPart_eq_one_of_unit_away (hS : ∀ (σ : K →+* ℂ) (w : FinitePlaceType K), ArtinSoluble.Z.K.Induces ι σ w → w ∈ S) (y : (FiniteAdeles₆ K)ˣ)
    (h1 : ∀ v ∈ S, y.val v = 1) (h2 : ∀ v, Valued.v (y.val v) = 1) : sm ι χ k y = 1 := by
  have h : cls K S y = 1 := (QuotientGroup.eq_one_iff _).2 (Subgroup.le_topologicalClosure _
    (Subgroup.mem_sup_right (Subgroup.subset_closure fun v => ⟨h1 v, fun _ => h2 v⟩)))
  rw [sm, h, map_one, Units.val_one, one_mul]
  refine Finset.prod_eq_one fun σ _ => ?_
  obtain ⟨w, e, hw, he, -, he'⟩ := exists_emb ι σ
  rw [he, he' _ (h1 w (hS σ w hw)), one_zpow]

theorem exists_pow_single (hχ : Cont χ) (hk : IsAlg ι χ k) (w : FinitePlaceType K) (z : (LocalIntegersAt w)ˣ) :
    ∃ m : ℕ, 0 < m ∧ sm ι χ k (single w z) ^ m = 1 := by
  have := compactSpace_localIntegers w
  have hcv : Continuous fun g : (LocalIntegersAt w)ˣ => ((g : LocalIntegersAt w) : w.adicCompletion K) :=
    continuous_subtype_val.comp Units.continuous_val
  by_cases hpw : (p : 𝓞 K) ∈ w.asIdeal
  · obtain ⟨n, hn⟩ := hk
    have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    have hr : 0 < ‖algebraMap K (w.adicCompletion K) ((p : K) ^ n)‖ :=
      norm_pos_iff.2 ((map_ne_zero _).2 (pow_ne_zero _ hp0))
    obtain ⟨m, hm, hzm⟩ := exists_pow_mem z
      (N := {g : (LocalIntegersAt w)ˣ | ‖((g : LocalIntegersAt w) : w.adicCompletion K) - 1‖ < ‖algebraMap K (w.adicCompletion K) ((p : K) ^ n)‖})
      ((isOpen_lt (hcv.sub continuous_const).norm continuous_const).mem_nhds (by simpa using hr))
    refine ⟨m, hm, ?_⟩
    rw [show sm ι χ k (single w z) ^ m = sm ι χ k (single w (z ^ m)) by
      rw [map_pow]; exact ((smoothPartHom χ k ι).map_pow _ m).symm]
    have hnear : Near (p := p) n (single w (z ^ m)) := by
      intro v
      rcases eq_or_ne v w with rfl | hv
      · refine ⟨fun _ => ?_, fun h => absurd hpw h⟩
        rw [single_self]
        have := ArtinSoluble.Z.K.Ad.v_le.2 (le_of_lt hzm)
        rw [← ArtinSoluble.Z.K.Ad.v_alg, map_pow, map_natCast] at this
        exact this
      · refine ⟨fun _ => ?_, fun _ => single_ne w _ hv⟩
        rw [single_ne w _ hv, sub_self, map_zero]
        exact zero_le
    rw [sm, hn _ hnear, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun σ _ => ?_
    rw [zpow_neg]
    exact mul_inv_cancel₀ (zpow_ne_zero _ (emb_ne_zero σ _))
  · have hsm : ∀ g, sm ι χ k (single w g) = (χ (cls K S (single w g)) : ℂ_[p]) := by
      intro g
      rw [sm, Finset.prod_eq_one, mul_one]
      intro σ _
      obtain ⟨v, e, hv, he, -, he'⟩ := exists_emb ι σ
      have hvw : v ≠ w := fun h => hpw (h ▸ (ArtinSoluble.Z.K.Ad.exists_induces ι v).1 ⟨σ, hv⟩)
      rw [he, he' _ (single_ne w g hvw), one_zpow]
    let f : (LocalIntegersAt w)ˣ → ℂ_[p] := fun g => (χ (cls K S (single w g)) : ℂ_[p])
    have hf : Continuous f := Continuous.comp (g := fun g : Gal K S => (χ g : ℂ_[p])) hχ (continuous_quotient_mk'.comp (continuous_single w))
    obtain ⟨m, hm, hz1, hz2⟩ := exists_pow_mem z
      (N := {g : (LocalIntegersAt w)ˣ | ‖((g : LocalIntegersAt w) : w.adicCompletion K) - 1‖ < 1} ∩ {g | ‖f g - 1‖ < 1})
      (inter_mem ((isOpen_lt (hcv.sub continuous_const).norm continuous_const).mem_nhds (by simp))
        ((isOpen_lt (hf.sub continuous_const).norm continuous_const).mem_nhds (by simp [f, cls])))
    refine ⟨m, hm, ?_⟩
    rw [show sm ι χ k (single w z) ^ m = sm ι χ k (single w (z ^ m)) by
      rw [map_pow]; exact ((smoothPartHom χ k ι).map_pow _ m).symm, hsm]
    obtain ⟨e, r, hr, hq⟩ := Nat.exists_eq_pow_mul_and_not_dvd
      (n := Ideal.absNorm w.asIdeal) (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot) p
      (Fact.out : p.Prime).ne_one
    have hrw : (r : 𝓞 K) ∈ w.asIdeal := by
      have hN := Ideal.absNorm_mem w.asIdeal
      rw [hq, Nat.cast_mul, Nat.cast_pow] at hN
      exact (w.isPrime.mem_or_mem hN).resolve_left fun h => hpw (w.isPrime.mem_of_pow_mem _ h)
    have hrK : ‖(r : w.adicCompletion K)‖ < 1 := by
      rw [← map_natCast (algebraMap K (w.adicCompletion K)), Valued.toNormedField.norm_lt_one_iff,
        ArtinSoluble.Z.K.Ad.v_alg, show (r : K) = algebraMap (𝓞 K) K (r : 𝓞 K) from (map_natCast _ r).symm]
      exact (w.valuation_lt_one_iff_mem _).2 hrw
    have hrC : ‖(r : ℂ_[p])‖ = 1 :=
      le_antisymm (IsUltrametricDist.norm_natCast_le_one _ r) (not_lt.1 (mt ArtinSoluble.Z.K.Ad.norm_nat.1 hr))
    have ht : Tendsto (fun j : ℕ => (z ^ m) ^ r ^ j) atTop (𝓝 1) := by
      have hemb : IsEmbedding fun g : (LocalIntegersAt w)ˣ => ((g : LocalIntegersAt w) : w.adicCompletion K) :=
        (hcv.isClosedEmbedding fun a b h => Units.ext (Subtype.ext h)).isEmbedding
      rw [hemb.tendsto_nhds_iff]
      simpa [Function.comp_def] using tendsto_pow_pow hz1 hrK
    have ht' : Tendsto (fun j : ℕ => f (z ^ m) ^ r ^ j) atTop (𝓝 1) := by
      have := (hf.tendsto 1).comp ht
      simpa [Function.comp_def, f, cls] using this
    rw [tendsto_iff_norm_sub_tendsto_zero] at ht'
    simp only [norm_pow_sub_one_eq hz2 hrC] at ht'
    exact sub_eq_zero.1 (norm_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds ht'))

theorem exists_pow_unit (hχ : Cont χ) (hk : IsAlg ι χ k) (hfin : S.Finite)
    (hS : ∀ (σ : K →+* ℂ) (w : FinitePlaceType K), ArtinSoluble.Z.K.Induces ι σ w → w ∈ S) (y : (FiniteAdeles₆ K)ˣ)
    (hy : ∀ v, Valued.v (y.val v) = 1) : ∃ m : ℕ, 0 < m ∧ sm ι χ k y ^ m = 1 := by
  suffices h : ∀ (T : Finset (FinitePlaceType K)) (y : (FiniteAdeles₆ K)ˣ), (∀ v, Valued.v (y.val v) = 1) →
      (∀ v ∈ S, v ∉ T → y.val v = 1) → ∃ m : ℕ, 0 < m ∧ sm ι χ k y ^ m = 1 from
    h hfin.toFinset y hy fun v hv hv' => absurd (hfin.mem_toFinset.2 hv) hv'
  intro T
  induction T using Finset.induction with
  | empty =>
    intro y hy h1
    exact ⟨1, one_pos, by rw [pow_one, smoothPart_eq_one_of_unit_away χ k hS y (fun v hv => h1 v hv (Finset.notMem_empty v)) hy]⟩
  | @insert w T hw ih =>
    intro y hy h1
    obtain ⟨z, hz⟩ := exists_single w y (hy w)
    have e : (y * single w z⁻¹).val w = 1 := by
      rw [val_mul, ← hz, ← single_self w z, ← val_mul, ← map_mul, mul_inv_cancel, map_one]
      rfl
    have e' : ∀ v, v ≠ w → (y * single w z⁻¹).val v = y.val v := fun v hv => by
      rw [val_mul, single_ne w _ hv, mul_one]
    obtain ⟨m, hm, h⟩ := ih (y * single w z⁻¹)
      (fun v => by
        rcases eq_or_ne v w with rfl | hv
        · rw [e, map_one]
        · rw [e' v hv]; exact hy v)
      (fun v hv hT => by
        rcases eq_or_ne v w with rfl | hvw
        · exact e
        · rw [e' v hvw]; exact h1 v hv (by simp [hvw, hT]))
    obtain ⟨m', hm', h'⟩ := exists_pow_single χ k hχ hk w z
    refine ⟨m * m', Nat.mul_pos hm hm', ?_⟩
    rw [show y = y * single w z⁻¹ * single w z by rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one],
      smoothPart_mul, mul_pow, pow_mul, h, one_pow, one_mul, mul_comm, pow_mul, h', one_pow]

theorem mem_range_of_pow {x : ℂ_[p]} {n : ℕ} (hn : 0 < n) {a : ℂ} (ha : a ≠ 0) (h : x ^ n = ι a) :
    x ∈ Set.range ι := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a hn
  have hb0 : ι b ≠ 0 := (map_ne_zero ι).2 fun h0 => ha (by rw [← hb, h0, zero_pow hn.ne'])
  have hx : (x / ι b) ^ n = 1 := by
    rw [div_pow, h, ← map_pow, hb, div_self ((map_ne_zero ι).2 ha)]
  obtain ⟨i, -, hi⟩ := ((Complex.isPrimitiveRoot_exp n hn.ne').map_of_injective ι.injective).eq_pow_of_pow_eq_one hx
  refine ⟨Complex.exp (2 * Real.pi * Complex.I / n) ^ i * b, ?_⟩
  rw [map_mul, map_pow, hi, div_mul_cancel₀ x hb0]

end ArtinAllFieldsLemmas.IdeleCharacterAlgebraicValues

open ArtinAllFieldsLemmas.IdeleCharacterAlgebraicValues in
theorem ArtinAllFieldsProofs.Z.KatzMeasureLocalInputs.headAlgValues_holds : ArtinAllFieldsProofs.Z.KatzMeasureLocalInputs.HeadAlgValues := by
  unfold ArtinAllFieldsProofs.Z.KatzMeasureLocalInputs.HeadAlgValues
  intro p _ ι E _ _ ιE _ K _ _ _ S hS χ k hχ hcrit y
  have hS' : ∀ (σ : K →+* ℂ) (w : ArtinAllFieldsProofs.Z.FinitePlaceType K), ArtinSoluble.Z.K.Induces ι σ w → w ∈ S := fun σ w hw =>
    if h : σ ∈ ArtinAllFieldsProofs.Z.Φ E ιE K then hS.P_sub ⟨σ, h, hw⟩ else hS.ConjugatePlaces_subset ⟨σ, h, hw⟩
  obtain ⟨x, hx⟩ := exists_principal y
  obtain ⟨m, hm, h⟩ := exists_pow_unit χ k hχ hcrit.1 hS.finite hS' _ hx
  have hx0 : ∀ σ : K →+* ℂ, σ (x : K) ≠ 0 := fun σ => (map_ne_zero σ).2 x.ne_zero
  set b := ∏ σ : K →+* ℂ, σ (x : K) ^ (-k σ)
  have hb : b ≠ 0 := Finset.prod_ne_zero_iff.2 fun σ _ => zpow_ne_zero _ (hx0 σ)
  rw [smoothPart_mul, show ∀ (z : (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ) (n : ℕ), ArtinAllFieldsProofs.Z.sm ι χ k (z ^ n) = ArtinAllFieldsProofs.Z.sm ι χ k z ^ n from
    (smoothPartHom χ k ι).map_pow, sm_principal_eq_prod_embedding, mul_pow, ← pow_mul, ← map_pow] at h
  refine mem_range_of_pow (Nat.mul_pos (Fintype.card_pos (α := ClassGroup (𝓞 K))) hm) (inv_ne_zero (pow_ne_zero m hb)) ?_
  rw [map_inv₀]
  exact eq_inv_of_mul_eq_one_left h
