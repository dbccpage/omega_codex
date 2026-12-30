import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part20
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.SecondLemmas.Part12

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open Filter IntermediateField ProPGrothendieck.CurveTowers Multiplicative Polynomial
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime]
theorem eventually_div_prime_pow_lt₂ (K : ℝ) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ m : ℕ in atTop, K / (p : ℝ) ^ m < ε := by
  obtain ⟨m₀, h⟩ := pow_unbounded_of_one_lt (|K| / ε) (Nat.one_lt_cast.2 hp.1.one_lt : (1 : ℝ) < p)
  refine eventually_atTop.2 ⟨m₀, fun m l => ?_⟩
  rw [div_lt_iff₀ (prime_pow_pos_real (p := p) m)]
  calc K ≤ |K| := le_abs_self K
    _ < ε * p ^ m₀ := by rwa [div_lt_iff₀' ε0] at h
    _ ≤ ε * p ^ m := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (Nat.one_le_cast.2 hp.1.one_le) l) ε0.le
variable {F : Type} [Field F] [Algebra (Qb p) F] {V : ValuationSubring F}
theorem valuation_algebraMap_eq_one_of_ne_zero₅ (pl : IsPlaceTrivialOnConstants (Qb p) V) {c : Qb p} (c0 : c ≠ 0) : V.valuation (algebraMap _ F c) = 1 := by
  have a := (V.valuation_le_one_iff _).2 (pl.2 _ (isAlgebraic_algebraMap c))
  have b := (V.valuation_le_one_iff _).2 (pl.2 _ (isAlgebraic_algebraMap c⁻¹))
  rw [map_inv₀, map_inv₀] at b
  exact le_antisymm a ((inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (by simpa using c0)))).1 b)
theorem valuation_const_smul (pl : IsPlaceTrivialOnConstants (Qb p) V) {c : Qb p} (c0 : c ≠ 0) (a : F) : V.valuation (c • a) = V.valuation a := by
  rw [Algebra.smul_def, map_mul, valuation_algebraMap_eq_one_of_ne_zero₅ pl c0, one_mul]
theorem hasSingleZeroOn_smul {u : F} {L : IntermediateField (Qb p) F} (h : HasSingleZeroOn u L) {c : Qb p} (c0 : c ≠ 0) : HasSingleZeroOn (c • u) L :=
  fun V V' pl pl' a b => h V V' pl pl' (by rwa [valuation_const_smul pl c0] at a) (by rwa [valuation_const_smul pl' c0] at b)
theorem mem_of_valuation_sub_algebraMap_lt_one₂ (pl : IsPlaceTrivialOnConstants (Qb p) V) {u : F} {c : Qb p} (l : V.valuation (u - algebraMap _ F c) < 1) : u ∈ V := by
  have := add_mem ((V.valuation_le_one_iff _).1 l.le) (pl.2 _ (isAlgebraic_algebraMap c))
  rwa [sub_add_cancel] at this
theorem le_val_of_val_sub_lt {w : AbsoluteValue F ℝ} (h : NormalizedValueCondition p w) {a b : F} {t : ℝ} (l : w (a - b) < t) (m : t ≤ w a) : t ≤ w b := by
  by_contra o
  have := h.1 (a - b) b
  rw [sub_add_cancel] at this
  exact absurd (m.trans this) (not_le.2 (max_lt l (not_le.1 o)))
end
section
variable {p : ℕ} [hp : Fact p.Prime] (X : Fr p)
include X in
theorem exists_ne_zero_norm_lt_of_pos {R : ℝ} (R0 : 0 < R) : ∃ η : Qb p, η ≠ 0 ∧ ‖η‖ < R := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one R0 (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.1.one_lt : (1 : ℝ) < p))
  exact ⟨(p : Qb p) ^ k, pow_ne_zero _ (Nat.cast_ne_zero.2 hp.1.ne_zero), by rwa [norm_pow, norm_prime_eq_inv₆ X]⟩
theorem transcendental_smul_coordinate {β : Qb p} (β0 : β ≠ 0) : Transcendental (Qb p) (β • X.x) := transcendental_of_ne_algebraMap₂ fun c e => by
  have := congrArg X.D e
  rw [derivation_smul_coordinate, Derivation.map_algebraMap] at this
  exact β0 (by simpa using this)
theorem smul_coordinate_mem_fixedField (β : Qb p) (O : OpenSubgroup X.P) : β • X.x ∈ fx (Qb p) X.T.af O := IntermediateField.smul_mem _ (fixedField_action_antitone X le_top (reduction_condition_on_fixed_field X).1)
theorem exists_smul_coordinate_hasNoPoleOverDisc (h4 : H4) (pv : DiscPointValues) (rt : RadiiStatement) {O₁ : OpenSubgroup X.P} {u₀ : X.T.KK} (hp₀ : ∀ V, IsPlaceTrivialOnConstants (Qb p) V → u₀ ∈ V → X.x ∈ V) {η : Qb p} (η0 : η ≠ 0) (hv : η • u₀ ∈ fx (Qb p) X.T.af O₁)
    (tv : Transcendental (Qb p) (η • u₀)) : ∃ β : Qb p, β ≠ 0 ∧ ∃ μ > (0 : ℝ), ∃ N : ℕ, (∀ a, HasNoPoleOverDisc p (β • X.x) a → HasNoPoleOverDisc p (η • u₀) a) ∧ (∀ w r, LiesOverDiscRadiusGe p w (η • u₀) r → LiesOverDiscRadiusGe p w (β • X.x) (μ * r ^ N)) ∧ HasNoPoleOverDisc p (η • u₀) (β • X.x) := by
  obtain ⟨S, hS, h⟩ := exists_finset_liesOverDiscBoundary_eqOn h4 tv (T.B.isAlgebraic_adjoin_branchedGaloisCover X.T tv) hv (fg_fixedField_openSubgroup X O₁)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (∑ w ∈ S, w X.x) (Nat.one_lt_cast.2 hp.1.one_lt : (1 : ℝ) < p)
  have xm : X.x ∈ fx (Qb p) X.T.af O₁ := fixedField_action_antitone X le_top (reduction_condition_on_fixed_field X).1
  have β0 : ((p : Qb p) ^ k) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.1.ne_zero)
  have px : ∀ V, IsPlaceTrivialOnConstants (Qb p) V → η • u₀ ∈ V → (p : Qb p) ^ k • X.x ∈ V := fun V pl m => by
    have : u₀ ∈ V := by
      have := mul_mem (pl.2 _ (isAlgebraic_algebraMap η⁻¹)) m
      rwa [Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ η0, map_one, one_mul] at this
    rw [Algebra.smul_def]
    exact mul_mem (pl.2 _ (isAlgebraic_algebraMap _)) (hp₀ V pl this)
  have rg : HasNoPoleOverDisc p (η • u₀) ((p : Qb p) ^ k • X.x) := fun V c pl _ l => px V pl (mem_of_valuation_sub_algebraMap_lt_one₂ pl l)
  have bd : (p : Qb p) ^ k • X.x ∈ Bd (η • u₀) (fx (Qb p) X.T.af O₁) := ⟨IntermediateField.smul_mem _ xm, rg, fun w g => by
    obtain ⟨w', m', e⟩ := h w g
    rw [Algebra.smul_def, map_mul, g.1.2, norm_pow, norm_prime_eq_inv₆ X, inv_pow, e _ xm, inv_mul_le_iff₀ (prime_pow_pos_real k), mul_one]
    exact (Finset.single_le_sum (f := fun w : AbsoluteValue X.T.KK ℝ => w X.x) (fun w _ => w.nonneg _) m').trans hk.le⟩
  obtain ⟨N, μ, μ0, hr⟩ := fixedField_property_of_transcendental X rt O₁ hv tv _ bd (transcendental_smul_coordinate X β0) px
  exact ⟨_, β0, μ, μ0, N, fun a ha V c pl c1 l => by
    obtain ⟨b, b1, lb⟩ := fixedField_property_of_transcendental X pv O₁ hv tv _ bd V c pl c1 l
    exact ha V b pl b1 lb, hr, rg⟩
theorem discFieldCondition_of_hasSingleZeroOn (h1 : H1) (h2 : H2) (h3 : H3) {O₁ : OpenSubgroup X.P} {v : X.T.KK} (hv : v ∈ fx (Qb p) X.T.af O₁) (tv : Transcendental (Qb p) v) (oz : HasSingleZeroOn v (fx (Qb p) X.T.af O₁)) : DiscFieldCondition v (fx (Qb p) X.T.af O₁) := by
  obtain ⟨w, iw, ue⟩ := fixedField_property_of_transcendental X h3 O₁ hv tv oz
  have nv := iw.2.choose_spec.1
  refine fixedField_property_of_transcendental X h2 O₁ hv tv (Qb p)⟮v⟯ (adjoin_simple_le_iff.2 hv) w {w} (mem_adjoin_simple_self _ v) iw ue (fun w' m => ?_) (fixedField_property_of_transcendental X h1 O₁ hv tv).2
  rw [Finset.mem_singleton] at m
  subst m
  exact ⟨nv, fun w'' m' => by
    rw [Finset.mem_singleton] at m'
    subst m'
    exact fun ε ε0 => ⟨ε, ε0, fun a _ h => h⟩⟩
end
section
variable {p : ℕ} [hp : Fact p.Prime] (X : Fr p) {ζ : ℕ → Qb p} (hζ : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) {O' O₁ : OpenSubgroup X.P} {v : X.T.KK} {β : Qb p}
  (hrg : ∀ a, HasNoPoleOverDisc p (β • X.x) a → HasNoPoleOverDisc p v a) {δ : (Qb p)[X]} {C : ℝ} {n q : ℕ} (C0 : 0 ≤ C)
include hζ C0 in
theorem isApproxKummerForm_zero (e : O'.toSubgroup →* Multiplicative ℤ_[p]) : isApproxKummerForm X ζ β δ C n e 0 1 0 := by
  have z0 : ζ 0 = 1 := by simpa using (hζ 0).1.pow_eq_one
  exact ⟨⟨one_ne_zero, fun d => by rw [map_one, z0, one_pow, one_smul]⟩, zero_mem _, by rw [mul_zero]; exact fun V _ _ _ _ => zero_mem V, fun w r i => by simpa using C0⟩
include hζ C0 hrg in
theorem smul_mem_bounded_of_isApproxKummerForm (le : O₁ ≤ O') (hq : ∀ (e : O'.toSubgroup →* Multiplicative ℤ_[p]) k j z z' φ φ', isApproxKummerForm X ζ β δ C n e k z φ → isApproxKummerForm X ζ β δ C n e (k + j) z' φ' →
    ∀ w, NormalizedValueCondition p w → w v ≤ 1 → w (aeval (β • X.x) δ * (φ' - φ)) ≤ p ^ q / p ^ k) {e : O'.toSubgroup →* Multiplicative ℤ_[p]} {k : ℕ} {z φ : X.T.KK} (a : isApproxKummerForm X ζ β δ C n e k z φ) :
    (p : Qb p) ^ q • (aeval (β • X.x) δ * φ) ∈ Bd v (fx (Qb p) X.T.af O₁) := by
  refine ⟨IntermediateField.smul_mem _ (mul_mem (aeval_mem_intermediateField₄ (smul_coordinate_mem_fixedField X β O₁) δ) (fixedField_action_antitone X le a.2.1)), ?_, fun w g => ?_⟩
  · rw [Algebra.smul_def]
    exact hrg _ (hasNoPoleOverDisc_mul (hasNoPoleOverDisc_algebraMap _) a.2.2.1)
  · have := hq e 0 k 1 z 0 φ (isApproxKummerForm_zero X hζ C0 e) ((zero_add k).symm ▸ a) w g.1 (liesOverDiscRadiusGe_one_of_liesOverDiscBoundary g).2.1
    rw [sub_zero, pow_zero, div_one] at this
    rwa [Algebra.smul_def, map_mul, g.1.2, norm_pow, norm_prime_eq_inv₆ X, inv_pow, inv_mul_le_iff₀ (prime_pow_pos_real q), mul_one]
end
section
variable {p : ℕ} [hp : Fact p.Prime] (X : Fr p) {ζ : ℕ → Qb p} (hζ : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m)
include hζ in
theorem exists_eventually_le_val_logDeriv_kummer_root (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (rt : RadiiStatement) (rg : RemovingPoles) (sm : InertiaFieldSmooth) (pv : DiscPointValues) (O : OpenSubgroup X.P) {τ : O.toSubgroup →* Multiplicative ℤ_[p]} {O₁ : OpenSubgroup X.P} (le : O₁ ≤ O)
    {u₀ : X.T.KK} (hu : u₀ ∈ fx (Qb p) X.T.af O₁) (tu : Transcendental (Qb p) u₀) (oz : HasSingleZeroOn u₀ (fx (Qb p) X.T.af O₁)) (hp₀ : ∀ V, IsPlaceTrivialOnConstants (Qb p) V → u₀ ∈ V → X.x ∈ V)
    {w₂ : AbsoluteValue X.T.KK ℝ} {y₂ ξ : X.T.KK} (G₂ : LiesOverDiscBoundary p w₂ y₂) (hξ : F.IsLeadApproximation X.T w₂ X.D ζ τ ξ (w₂ ξ)) {w : AbsoluteValue X.T.KK ℝ} {y : X.T.KK} (G : LiesOverDiscBoundary p w y) :
    ∃ c > (0 : ℝ), ∀ᶠ m in atTop, ∀ z, F.Km X.T ζ τ m z → c ≤ w (p ^ m * X.D z / z) := by
  obtain ⟨a, b, g⟩ := (fixedField_property_of_transcendental X h4 O₁ hu tu).2.1 w y G
  obtain ⟨a₂, b₂, g₂⟩ := (fixedField_property_of_transcendental X h4 O₁ hu tu).2.1 w₂ y₂ G₂
  obtain ⟨R, R0, hR⟩ := exists_discValueCondition_smul_of_norm_lt g
  obtain ⟨R₂, R20, hR₂⟩ := exists_discValueCondition_smul_of_norm_lt g₂
  obtain ⟨η, η0, hη⟩ := exists_ne_zero_norm_lt_of_pos X (lt_min R0 R20)
  have iw := hR η η0 (hη.trans_le (min_le_left _ _))
  have iw₂ := hR₂ η η0 (hη.trans_le (min_le_right _ _))
  have hv : η • u₀ ∈ fx (Qb p) X.T.af O₁ := IntermediateField.smul_mem _ hu
  have tv := transcendental_of_discValueCondition iw
  obtain ⟨β, β0, μ, μ0, N, hrg, hiv, -⟩ := exists_smul_coordinate_hasNoPoleOverDisc X h4 pv rt hp₀ η0 hv tv
  obtain ⟨δ, δ0, -, hδ⟩ := rg p X O _ (smul_coordinate_mem_fixedField X β O) (transcendental_smul_coordinate X β0)
  obtain ⟨C, n, hA⟩ := hδ O le_rfl (by rw [Subgroup.subgroupOf_self]; infer_instance)
  obtain ⟨q, hq⟩ := val_sub_le_of_isApproxKummerForm X hζ O h1 h4 sm hv tv β0 μ0 hrg hiv δ C n
  obtain ⟨-, r, iv⟩ := id iw
  obtain ⟨-, r₂, iv₂⟩ := id iw₂
  have i := hiv w r iv
  have i₂ := hiv w₂ r₂ iv₂
  have nβ : 0 < ‖β‖ := norm_pos_iff.2 β0
  have Q := prime_pow_pos_real (p := p) q
  have C0 : 0 ≤ C := by
    obtain ⟨φ, -, -, e⟩ := hA 0 1 (by simp)
    have := e w _ i
    rw [show C / (p : ℝ) ^ 0 = C by simp] at this
    exact (mul_nonneg (w.nonneg _) (pow_nonneg i.2.2.1.le n)).trans this
  have tc := discFieldCondition_of_hasSingleZeroOn X h1 h2 h3 hv tv (hasSingleZeroOn_smul oz η0)
  have ξ0 : 0 < w₂ ξ := by
    obtain ⟨m, hm⟩ := hξ.2.exists
    obtain ⟨z, kz⟩ := exists_kummer_root_of_isPrimitiveRoot hζ hξ.1 m
    exact (w₂.nonneg _).trans_lt (hm z kz)
  generalize μ * r ^ N = ρ at i
  generalize μ * r₂ ^ N = ρ₂ at i₂
  have ℓ₂ : 0 < ‖δ.leadingCoeff‖ * ρ₂ ^ δ.roots.card := mul_pos (norm_pos_iff.2 (leadingCoeff_ne_zero.2 δ0)) (pow_pos i₂.2.2.1 _)
  have ℓ : 0 < ‖δ.leadingCoeff‖ * ρ ^ δ.roots.card := mul_pos (norm_pos_iff.2 (leadingCoeff_ne_zero.2 δ0)) (pow_pos i.2.2.1 _)
  have a₂0 : 0 < w₂ ξ / ‖β‖ := div_pos ξ0 nβ
  have ε0 : 0 < ((p : ℝ) ^ q)⁻¹ * ((‖δ.leadingCoeff‖ * ρ₂ ^ δ.roots.card) * (w₂ ξ / ‖β‖)) := mul_pos (inv_pos.2 Q) (mul_pos ℓ₂ a₂0)
  obtain ⟨δ', δ'0, hδ'⟩ := tc w₂ w iw₂ iw _ (half_pos ε0)
  have up := val_aeval_le_leadingCoeff_mul_prod_max i.1 i.2.1 δ
  have M0 : 0 < ‖δ.leadingCoeff‖ * (δ.roots.map fun z => max 1 ‖z‖).prod := ℓ.trans_le ((leadingCoeff_mul_pow_le_val_aeval i δ).trans up)
  generalize ‖δ.leadingCoeff‖ * (δ.roots.map fun z => max 1 ‖z‖).prod = Mδ at up M0
  have a₁0 : 0 < δ' * p ^ q / Mδ := div_pos (mul_pos δ'0 Q) M0
  refine ⟨‖β‖ * (δ' * p ^ q / Mδ), mul_pos nβ a₁0, ?_⟩
  filter_upwards [hξ.2, eventually_div_prime_pow_lt₂ (p := p) (C / ρ₂ ^ n) a₂0, eventually_div_prime_pow_lt₂ (p := p) (C / ρ ^ n) a₁0] with m f1 f2 f3 z kz
  obtain ⟨φ, A⟩ := exists_isApproxKummerForm X hζ O hA kz
  have bd := smul_mem_bounded_of_isApproxKummerForm X hζ hrg C0 le hq A
  have s1 : w₂ ξ ≤ w₂ (p ^ m * X.D z / z) := le_val_of_val_sub_lt i₂.1 (by rw [w₂.map_sub]; exact f1 z kz) le_rfl
  have s2 : w₂ ξ / ‖β‖ ≤ w₂ (p ^ m * X.D z / z / X.D (β • X.x)) := by
    rw [derivation_smul_coordinate, map_div₀ w₂, i₂.1.2]
    exact div_le_div_of_nonneg_right s1 nβ.le
  have s3 : w₂ (p ^ m * X.D z / z / X.D (β • X.x) - φ) < w₂ ξ / ‖β‖ :=
    ((le_div_iff₀ (pow_pos i₂.2.2.1 n)).2 (A.2.2.2 w₂ _ i₂)).trans_lt (by rwa [div_right_comm])
  have s4 := le_val_of_val_sub_lt i₂.1 s3 s2
  have s5 : ((p : ℝ) ^ q)⁻¹ * ((‖δ.leadingCoeff‖ * ρ₂ ^ δ.roots.card) * (w₂ ξ / ‖β‖)) ≤ w₂ ((p : Qb p) ^ q • (aeval (β • X.x) δ * φ)) := by
    rw [Algebra.smul_def, map_mul, map_mul, i₂.1.2, norm_pow, norm_prime_eq_inv₆ X, inv_pow]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (leadingCoeff_mul_pow_le_val_aeval i₂ δ) s4 a₂0.le (w₂.nonneg _)) (inv_pos.2 Q).le
  have s6 : δ' < w ((p : Qb p) ^ q • (aeval (β • X.x) δ * φ)) := by
    by_contra o
    have := hδ' _ bd (not_lt.1 o)
    linarith [half_lt_self ε0]
  have s7 : δ' * p ^ q / Mδ ≤ w φ := by
    rw [Algebra.smul_def, map_mul, map_mul, i.1.2, norm_pow, norm_prime_eq_inv₆ X, inv_pow, inv_mul_eq_div, lt_div_iff₀ Q] at s6
    rw [div_le_iff₀' M0]
    exact s6.le.trans (mul_le_mul_of_nonneg_right up (w.nonneg _))
  have s8 : w (φ - p ^ m * X.D z / z / X.D (β • X.x)) < δ' * p ^ q / Mδ := by
    rw [w.map_sub]
    exact ((le_div_iff₀ (pow_pos i.2.2.1 n)).2 (A.2.2.2 w _ i)).trans_lt (by rwa [div_right_comm])
  have s9 := le_val_of_val_sub_lt i.1 s8 s7
  rw [derivation_smul_coordinate, map_div₀ w, i.1.2, le_div_iff₀' nβ] at s9
  exact s9
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
