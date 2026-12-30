import Gln.AnabelianGeometry.ReciprocityLaw.Prym.Basic
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Levels
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.InductionPlaces
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.FrobeniusDense

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Motive
open NumberField Filter Topology Subgroup Galois.InductionPlaces

variable {K : Type} [Field K] [NumberField K] {X : Extension K} {v : Place K} {q : ℕ}
  {σ : GaloisGroup K}

def IsPowerAt (v : Place K) (q : ℕ) (σ : GaloisGroup K) : Prop :=
  ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)), 𝔓.IsPrime ∧ 𝔓.LiesOver v.asIdeal ∧ ∀ x, σ • x - x ^ q ∈ 𝔓

theorem isPowerAt_one : IsPowerAt v 1 σ ↔ IsInertia v σ := by simp [IsPowerAt, IsInertia]

theorem IsPowerAt.pow (h : IsPowerAt v q σ) (m : ℕ) : IsPowerAt v (q ^ m) (σ ^ m) :=
  h.imp fun _ h => ⟨h.1, h.2.1, pow_smul_sub_mem h.2.2 m⟩

theorem IsPowerAt.apply_eq_pow (h : IsPowerAt v q σ) {m : ℕ} (hm : (m : 𝓞 K) ∉ v.asIdeal)
    {ζ : AlgebraicClosure K} (hζ : ζ ^ m = 1) : σ ζ = ζ ^ q := by
  obtain ⟨𝔓, _, _, h⟩ := h
  have hm₀ : m ≠ 0 := by rintro rfl; simp at hm
  let z : 𝓞 (AlgebraicClosure K) := ⟨ζ, .of_pow hm₀.bot_lt (hζ ▸ isIntegral_one)⟩
  have hz : z ^ m = 1 := RingOfIntegers.ext hζ
  have hsum := geom_sum₂_mul (σ • z) (z ^ q) m
  rw [← smul_pow', pow_right_comm z q m, hz, smul_one, one_pow, sub_self, mul_eq_zero] at hsum
  refine congrArg RingOfIntegers.val (sub_eq_zero.1 (hsum.resolve_left fun h₀ => hm ?_))
  apply_fun Ideal.Quotient.mk 𝔓 at h₀
  rw [RingHom.map_geom_sum₂, Ideal.Quotient.eq.2 (h z), geom_sum₂_self, map_zero,
    ((((IsUnit.of_pow_eq_one hz hm₀).pow q).map _).pow _).mul_left_eq_zero] at h₀
  rwa [Ideal.mem_of_liesOver 𝔓, map_natCast, ← Ideal.Quotient.eq_zero_iff_mem, map_natCast]

theorem IsPowerAt.apply_eq_self_iff (h : IsPowerAt v q σ) (hq : q ≠ 0) {m : ℕ}
    (hm : (m : 𝓞 K) ∉ v.asIdeal) {ζ : AlgebraicClosure K} (hζ : IsPrimitiveRoot ζ m) :
    σ ζ = ζ ↔ m ∣ q - 1 := by
  rw [h.apply_eq_pow hm hζ.pow_eq_one, ← hζ.pow_eq_one_iff_dvd, ← pow_sub_one_mul hq,
    mul_eq_right₀ (hζ.ne_zero (by rintro rfl; simp at hm))]

theorem exists_apply_eq_self_iff (v : Place K) {m : ℕ} (hm : m ≠ 0) :
    ∃ ζ : AlgebraicClosure K, ∀ k σ, IsPowerAt v (v.asIdeal.absNorm ^ k) σ → (σ ζ = ζ ↔ m ∣ k) := by
  have hv := NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hpos (k : ℕ) : 1 ≤ v.asIdeal.absNorm ^ k := Nat.one_le_pow _ _ (by omega)
  have : NeZero (v.asIdeal.absNorm ^ m - 1) := ⟨Nat.sub_ne_zero_of_lt (Nat.one_lt_pow hm hv)⟩
  obtain ⟨ζ, hζ⟩ :=
    HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) (v.asIdeal.absNorm ^ m - 1)
  refine ⟨ζ, fun k σ h => (h.apply_eq_self_iff (by positivity) (fun h => ?_) hζ).trans ?_⟩
  · rw [Nat.cast_pred (hpos m), Nat.cast_pow] at h
    exact v.isPrime.one_notMem <| by
      simpa using sub_mem (Ideal.pow_mem_of_mem _ v.asIdeal.absNorm_mem m hm.bot_lt) h
  · rw [← Nat.gcd_eq_left_iff_dvd, ← Nat.gcd_eq_left_iff_dvd, Nat.pow_sub_one_gcd_pow_sub_one]
    exact ⟨fun h => Nat.pow_right_injective hv (tsub_inj_left (hpos _) (hpos _) h), fun h => by rw [h]⟩

theorem isPowerAt_proj_iff (Y : X.Level) (r : Y.R) : IsPowerAt v q (X.proj r) ↔
    ∃ w : Place Y.L, w.asIdeal.LiesOver v.asIdeal ∧ IsPowerAt w q (Y.proj r) := by
  let τ := RingOfIntegers.mapAlgEquiv Y.τ
  have hτ (x) : τ (Y.proj r • x - x ^ q) = X.proj r • τ x - τ x ^ q := by
    rw [map_sub, map_pow]
    exact congrArg (· - _) (RingOfIntegers.ext (Y.proj_apply r x))
  constructor
  · rintro ⟨𝔓, _, _, h⟩
    let I := (𝔓.comap τ).under (𝓞 Y.L)
    have hI : I.LiesOver v.asIdeal := inferInstance
    refine ⟨⟨I, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot I⟩, hI, 𝔓.comap τ,
      inferInstance, ⟨rfl⟩, fun x => ?_⟩
    rw [Ideal.mem_comap, hτ]
    exact h _
  · rintro ⟨w, _, 𝔔, _, _, h⟩
    have : 𝔔.LiesOver v.asIdeal := .trans 𝔔 w.asIdeal _
    refine ⟨𝔔.comap τ.symm, inferInstance, inferInstance, τ.surjective.forall.2 fun x => ?_⟩
    rw [Ideal.mem_comap, ← hτ, τ.symm_apply_apply]
    exact h x

theorem isInertia_proj_iff (Y : X.Level) (r : Y.R) : IsInertia v (X.proj r) ↔
    ∃ w : Place Y.L, w.asIdeal.LiesOver v.asIdeal ∧ IsInertia w (Y.proj r) := by
  simpa only [isPowerAt_one] using isPowerAt_proj_iff (v := v) (q := 1) Y r

theorem exists_isPowerAt {Y : X.Level} {r : Y.R} {w : Place Y.L} (hw : w.asIdeal.LiesOver v.asIdeal)
    (h : IsFrobenius w (Y.proj r)) : ∃ m ≠ 0, v.asIdeal.absNorm ^ m = w.asIdeal.absNorm ∧
      IsPowerAt v (v.asIdeal.absNorm ^ m) (X.proj r) := by
  obtain ⟨m, hm⟩ : ∃ m, v.asIdeal.absNorm ^ m = w.asIdeal.absNorm :=
    ⟨_, Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal⟩
  refine ⟨m, ?_, hm, hm ▸ (isPowerAt_proj_iff Y r).2 ⟨w, hw, h⟩⟩
  rintro rfl
  exact (NumberField.HeightOneSpectrum.one_lt_absNorm w).ne hm

theorem eventually_exists_lift (Y : X.Level) (U : OpenSubgroup X.E) {P : X.E → Prop}
    (h : ∀ᶠ v : Place K in cofinite, ∀ e ∈ U, IsInertia v (X.proj e) → P e) :
    ∀ᶠ w : Place Y.L in cofinite, ∀ σ, IsInertia w σ → ∃ r : Y.R, Y.proj r = σ ∧ P r := by
  obtain ⟨F, hF⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois _).1 <|
    (Y.isOpenMap_proj _ (U.isOpen.preimage continuous_subtype_val)).mem_nhds
      ⟨1, U.one_mem, map_one _⟩
  have : NumberField F := .of_module_finite Y.L F
  have under : Tendsto (fun w : Place Y.L => w.under (𝓞 K)) cofinite cofinite := by
    refine .cofinite_of_finite_preimage_singleton fun v => ?_
    refine (Ideal.finite_factors (Ideal.map_ne_bot_of_ne_bot (S := 𝓞 Y.L) v.ne_bot)).subset ?_
    rintro w rfl
    exact Ideal.dvd_iff_le.2 Ideal.map_comap_le
  filter_upwards [Galois.FrobeniusDense.eventually_restrict_eq_one (K := Y.L) F, under.eventually h]
    with w hw hv σ hσ
  obtain ⟨r, hr, rfl⟩ := hF (F.toIntermediateField.restrictNormalHom_ker.le (hw σ hσ))
  exact ⟨r, rfl, hv r hr ((isInertia_proj_iff Y r).2 ⟨w, ⟨rfl⟩, hσ⟩)⟩

theorem exists_level_isFrobenius (Y : X.Level) {e : X.E} (he : e ∈ normalizer Y.geom) {m : ℕ}
    (hm : m ≠ 0) (h : IsPowerAt v (v.asIdeal.absNorm ^ m) (X.proj e)) :
    ∃ (Y' : X.Level) (he : e ∈ Y'.R) (w : Place Y'.L), Y'.geom = Y.geom ∧
      Y'.R.toSubgroup ≤ zpowers e ⊔ Y.R.toSubgroup ∧ w.asIdeal.LiesOver v.asIdeal ∧
      IsFrobenius w (Y'.proj ⟨e, he⟩) ∧ ∀ r ∈ Y'.R, IsInertia v (X.proj r) → r ∈ Y.R := by
  obtain ⟨n, hn, -, hen⟩ := Y.R.toSubgroup.exists_pow_mem_of_index_ne_zero index_ne_zero_of_finite e
  obtain ⟨ξ, hξ⟩ := exists_apply_eq_self_iff v hm
  obtain ⟨ζ, hζ⟩ := exists_apply_eq_self_iff v (mul_ne_zero hm hn.ne')
  let F (z : AlgebraicClosure K) := (MulAction.stabilizer (GaloisGroup K) z).comap X.proj
  have hΔ (z) : X.Δ ≤ F z := ker_le_comap _ _
  have hF (z) : ∀ᶠ x in 𝓝 1, x ∈ F z :=
    ((stabilizer_isOpen_of_isIntegral z).preimage X.continuous).mem_nhds (F z).one_mem
  obtain ⟨V, hV⟩ := X.exists_openNormal_of_eventually ((hF ξ).and ((hF ζ).and Y.R.mem_nhds_one))
  obtain ⟨Y', hY'⟩ :=
    X.exists_level ⟨zpowers e ⊔ Y.geom ⊔ V.toSubgroup, isOpen_mono le_sup_right V.isOpen⟩
  replace hY' : Y'.R.toSubgroup = zpowers e ⊔ Y.geom ⊔ V.toSubgroup := by rw [hY']
  have he' : e ∈ Y'.R := hY'.ge (mem_sup_left (mem_sup_left (mem_zpowers e)))
  have fixes : Y'.R.toSubgroup ≤ F ξ := hY' ▸ sup_le
    (sup_le (zpowers_le.2 ((hξ m _ h).2 dvd_rfl)) (inf_le_right.trans (hΔ ξ))) fun x hx => (hV x hx).1
  have mem (r) (hr : r ∈ Y'.R) (hrζ : r ∈ F ζ) : r ∈ Y.R := by
    obtain ⟨x, hx, u, hu, rfl⟩ := mem_sup_of_normal_right.1 (hY'.le hr)
    obtain ⟨_, ⟨k, rfl⟩, y, hy, rfl⟩ :=
      (coe_mul_of_left_le_normalizer_right _ _ (zpowers_le.2 he)).le hx
    have natural (k : ℕ) (hk : e ^ k ∈ F ζ) : e ^ k ∈ Y.R := by
      obtain ⟨j, rfl⟩ := (mul_dvd_mul_iff_left hm).1 <|
        (hζ (m * k) (X.proj (e ^ k)) (by simpa only [pow_mul, map_pow] using h.pow k)).1 hk
      exact pow_mul e n j ▸ Y.R.pow_mem hen j
    have hk := (mul_mem_cancel_right (hΔ ζ hy.2)).1 ((mul_mem_cancel_right (hV u hu).2.1).1 hrζ)
    refine mul_mem (mul_mem ?_ hy.1) (hV u hu).2.2
    obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg <;> simpa using natural k (by simpa using hk)
  obtain ⟨w, hw, hwe⟩ := (isPowerAt_proj_iff Y' ⟨e, he'⟩).1 h
  have norm : w.asIdeal.absNorm = v.asIdeal.absNorm ^ m := by
    obtain ⟨r, hr⟩ := Y'.surjective.exists.1 (Galois.exists_isFrobenius w)
    obtain ⟨d, -, hd, hr⟩ := exists_isPowerAt hw hr
    rw [← hd, Nat.dvd_antisymm ((hξ d _ hr).1 (fixes r.2))]
    obtain ⟨𝔔, _, _, h𝔔⟩ := hwe
    have := smulCommClass Y'.L
    refine (forall_sub_pow_mem_iff w (NumberField.HeightOneSpectrum.one_lt_absNorm v) hd m).1 ?_
    intro x
    simpa only [Ideal.mem_of_liesOver 𝔔 w.asIdeal, map_sub, map_pow, smul_algebraMap]
      using h𝔔 (algebraMap _ _ x)
  rw [← norm] at hwe
  refine ⟨Y', he', w, le_antisymm (fun x hx => ⟨mem x hx.1 (hΔ ζ hx.2), hx.2⟩)
    fun x hx => ⟨hY'.ge (mem_sup_left (mem_sup_right hx)), hx.2⟩, ?_, hw, hwe,
    fun r hr hi => mem r hr ((hζ 0 _ (isPowerAt_one.2 hi)).2 (dvd_zero _))⟩
  exact hY' ▸ sup_le (sup_le_sup_left inf_le_left _) fun x hx => mem_sup_right (hV x hx).2.2

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Motive
