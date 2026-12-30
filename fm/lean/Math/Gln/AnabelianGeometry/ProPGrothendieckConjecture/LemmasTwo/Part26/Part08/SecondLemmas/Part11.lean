import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.SecondLemmas.Part14

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open Filter IntermediateField ProPGrothendieck.CurveTowers Multiplicative Polynomial
open AbsoluteGrothendieck.L0 (Qb)
theorem zeroFreeDiscConjugatesMissPoint_of_discPointValues (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (g6 : G6) (g7 : G7) (rt : RadiiStatement) (rg : RemovingPoles) (sm : InertiaFieldSmooth) (pv : DiscPointValues) (wl : ZeroCountStableAndBoundedBelow) : ZeroFreeDiscConjugatesMissPoint := by
  classical
  intro p hp X ζ O τ hζ cτ w₁ w₂ y₁ y₂ ξ O₁ le G₁ G₂ hξ
  obtain ⟨u₀, hu, tu, oz, hp₀⟩ := fixedField_property_of_transcendental X g7 O₁ (fixedField_action_antitone X le_top (reduction_condition_on_fixed_field X).1) (transcendental_coordinate X)
  obtain ⟨Rp, hRp⟩ := exists_finset_coset_representatives X O O₁
  obtain ⟨S₀, hS₀⟩ : ∃ S₀ : Finset (AbsoluteValue X.T.KK ℝ), S₀ = Rp.image (fun d => comapRingAut w₁ (X.T.af d)) ∪ Rp.image (fun d => comapRingAut w₂ (X.T.af d)) ∪ {w₁, w₂} := ⟨_, rfl⟩
  have gS : ∀ w ∈ S₀, ∃ y, LiesOverDiscBoundary p w y := fun w m => by
    simp only [hS₀, Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with (⟨d, -, rfl⟩ | ⟨d, -, rfl⟩) | rfl | rfl
    · exact ⟨(X.T.af d).symm y₁, liesOverDiscBoundary_comapRingAut (X.T.lin.1 d) (by rwa [RingEquiv.apply_symm_apply])⟩
    · exact ⟨(X.T.af d).symm y₂, liesOverDiscBoundary_comapRingAut (X.T.lin.1 d) (by rwa [RingEquiv.apply_symm_apply])⟩
    · exact ⟨y₁, G₁⟩
    · exact ⟨y₂, G₂⟩
  have cS : ∀ w ∈ S₀, ∃ R > (0 : ℝ), ∀ β : Qb p, β ≠ 0 → ‖β‖ < R → DiscValueCondition p w (β • u₀) := fun w m => by
    obtain ⟨y, g⟩ := gS w m
    obtain ⟨a, b, g'⟩ := (fixedField_property_of_transcendental X h4 O₁ hu tu).2.1 w y g
    exact exists_discValueCondition_smul_of_norm_lt g'
  choose! Rf Rf0 hRf using cS
  obtain ⟨R, R0, hR⟩ := exists_pos_lower_bound_finset S₀ Rf Rf0
  obtain ⟨η, η0, hη⟩ := exists_ne_zero_norm_lt_of_pos X R0
  have iS : ∀ w ∈ S₀, DiscValueCondition p w (η • u₀) := fun w m => hRf w m η η0 (hη.trans_le (hR w m))
  have m₁S : w₁ ∈ S₀ := by simp [hS₀]
  have m₂S : w₂ ∈ S₀ := by simp [hS₀]
  have hv : η • u₀ ∈ fx (Qb p) X.T.af O₁ := IntermediateField.smul_mem _ hu
  have tv := transcendental_of_discValueCondition (iS w₁ m₁S)
  have ozv := hasSingleZeroOn_smul oz η0
  obtain ⟨β, β0, μ, μ0, N, hrg, hiv, rgx⟩ := exists_smul_coordinate_hasNoPoleOverDisc X h4 pv rt hp₀ η0 hv tv
  generalize η • u₀ = v at hv tv ozv iS hrg hiv rgx
  obtain ⟨δ, δ0, hδ1, hδ⟩ := rg p X O _ (smul_coordinate_mem_fixedField X β O) (transcendental_smul_coordinate X β0)
  obtain ⟨C, n, hA⟩ := hδ O le_rfl (by rw [Subgroup.subgroupOf_self]; infer_instance)
  obtain ⟨q, hq⟩ := val_sub_le_of_isApproxKummerForm X hζ O h1 h4 sm hv tv β0 μ0 hrg hiv δ C n
  have nβ : 0 < ‖β‖ := norm_pos_iff.2 β0
  have Q := prime_pow_pos_real (p := p) q
  have np := norm_prime_eq_inv₆ X
  have nq : ‖(p : Qb p) ^ q‖ = ((p : ℝ) ^ q)⁻¹ := by rw [norm_pow, np, inv_pow]
  have C0 : 0 ≤ C := by
    obtain ⟨-, r', iv'⟩ := iS w₁ m₁S
    obtain ⟨φ, -, -, e⟩ := hA 0 1 (by simp)
    have := e w₁ _ (hiv w₁ r' iv')
    rw [show C / (p : ℝ) ^ 0 = C by simp] at this
    exact (mul_nonneg (w₁.nonneg _) (pow_nonneg (hiv w₁ r' iv').2.2.1.le n)).trans this
  obtain ⟨S', hS', fS'⟩ := exists_finset_liesOverDiscBoundary_eqOn h4 tv (T.B.isAlgebraic_adjoin_branchedGaloisCover X.T tv) hv (fg_fixedField_openSubgroup X O₁)
  have nvS : ∀ w ∈ S', ∃ c > (0 : ℝ), ∀ᶠ m in atTop, ∀ z, F.Km X.T ζ τ m z → c ≤ w (p ^ m * X.D z / z) :=
    fun w m => exists_eventually_le_val_logDeriv_kummer_root X hζ h1 h2 h3 h4 rt rg sm pv O le hu tu oz hp₀ G₂ hξ (hS' w m)
  choose! cf cf0 hcf using nvS
  obtain ⟨c₀, c₀0, hc₀⟩ := exists_pos_lower_bound_finset S' cf cf0
  have ev1 : ∀ᶠ m in atTop, ∀ w ∈ S', ∀ z, F.Km X.T ζ τ m z → cf w ≤ w (p ^ m * X.D z / z) := (Filter.eventually_all_finset S').2 hcf
  choose zf hz using fun m => exists_kummer_root_of_isPrimitiveRoot (X := X) hζ cτ m
  choose φf hφ using fun m => exists_isApproxKummerForm X hζ O hA (hz m)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℕ → X.T.KK, ∀ m, ψ m = (p : Qb p) ^ q • (aeval (β • X.x) δ * φf m) := ⟨_, fun _ => rfl⟩
  have bd : ∀ m, ψ m ∈ Bd v (fx (Qb p) X.T.af O₁) := fun m => hψ m ▸ smul_mem_bounded_of_isApproxKummerForm X hζ hrg C0 le hq (hφ m)
  have dψ : ∀ m j w, NormalizedValueCondition p w → w v ≤ 1 → w (ψ (m + j) - ψ m) ≤ 1 / p ^ m := fun m j w nw wv => by
    have := hq τ m j _ _ _ _ (hφ m) (hφ (m + j)) w nw wv
    rw [hψ, hψ, ← smul_sub, ← mul_sub, Algebra.smul_def, map_mul, nw.2, nq, inv_mul_le_iff₀ Q]
    exact this.trans_eq (by ring)
  have wψ : ∀ m w, NormalizedValueCondition p w → w (ψ m) = ((p : ℝ) ^ q)⁻¹ * (w (aeval (β • X.x) δ) * w (φf m)) := fun m w nw => by
    rw [hψ, Algebra.smul_def, map_mul, map_mul, nw.2, nq]
  have ℓ₁ : 0 < ‖δ.leadingCoeff‖ * μ ^ δ.roots.card := mul_pos (norm_pos_iff.2 (leadingCoeff_ne_zero.2 δ0)) (pow_pos μ0 _)
  have a0 : 0 < c₀ / ‖β‖ := div_pos c₀0 nβ
  have κ0 : 0 < ((p : ℝ) ^ q)⁻¹ * ((‖δ.leadingCoeff‖ * μ ^ δ.roots.card) * (c₀ / ‖β‖)) := mul_pos (inv_pos.2 Q) (mul_pos ℓ₁ a0)
  obtain ⟨m₁, hm₁⟩ := (ev1.and ((eventually_div_prime_pow_lt₂ (p := p) (C / μ ^ n) a0).and (eventually_div_prime_pow_lt₂ (p := p) 1 κ0))).exists_forall_of_atTop
  have rim : ∀ w, LiesOverDiscBoundary p w v → ((p : ℝ) ^ q)⁻¹ * ((‖δ.leadingCoeff‖ * μ ^ δ.roots.card) * (c₀ / ‖β‖)) ≤ w (ψ m₁) := fun w g => by
    obtain ⟨e1, e2, -⟩ := hm₁ m₁ le_rfl
    obtain ⟨w', mw', ew⟩ := fS' w g
    have iv := hiv w 1 (liesOverDiscRadiusGe_one_of_liesOverDiscBoundary g)
    rw [one_pow, mul_one] at iv
    have s1 : c₀ ≤ w (p ^ m₁ * X.D (zf m₁) / zf m₁) := by
      rw [ew _ (fixedField_action_antitone X le (logDeriv_kummer_root_mem_fixedField X (hz m₁)))]
      exact (hc₀ w' mw').trans (e1 w' mw' _ (hz m₁))
    have s2 : c₀ / ‖β‖ ≤ w (p ^ m₁ * X.D (zf m₁) / zf m₁ / X.D (β • X.x)) := by
      rw [derivation_smul_coordinate, map_div₀ w, iv.1.2]
      exact div_le_div_of_nonneg_right s1 nβ.le
    have s3 : w (p ^ m₁ * X.D (zf m₁) / zf m₁ / X.D (β • X.x) - φf m₁) < c₀ / ‖β‖ :=
      ((le_div_iff₀ (pow_pos μ0 n)).2 ((hφ m₁).2.2.2 w _ iv)).trans_lt (by rwa [div_right_comm])
    rw [wψ m₁ w g.1]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (leadingCoeff_mul_pow_le_val_aeval iv δ) (le_val_of_val_sub_lt iv.1 s3 s2) a0.le (w.nonneg _)) (inv_pos.2 Q).le
  have rel : ∀ j w, LiesOverDiscBoundary p w v → w (ψ (m₁ + j) - ψ m₁) < w (ψ m₁) := fun j w g =>
    ((dψ m₁ j w g.1 (liesOverDiscRadiusGe_one_of_liesOverDiscBoundary g).2.1).trans_lt (hm₁ m₁ le_rfl).2.2).trans_le (rim w g)
  obtain ⟨Nw, μw, μw0, hW⟩ := fixedField_property_of_transcendental X wl O₁ hv tv (ψ m₁) (bd m₁)
  obtain ⟨r, hr⟩ := fixedField_property_of_transcendental X g6 O₁ hv tv S₀ Nw ozv iS
  have r0 : 0 < r := by
    obtain ⟨_, -, -, -, -, i, -⟩ := hr fun _ => 0
    exact (i w₁ (.inl m₁S)).2.2.1
  have θ1 : 0 < μw * r ^ Nw := mul_pos μw0 (pow_pos r0 _)
  have pp : (0 : ℝ) < p := Nat.cast_pos.2 hp.1.pos
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, 1 / (p : ℝ) ^ (m₁ + j₀) < μw * r ^ Nw / p := by
    obtain ⟨m', hm'⟩ := (eventually_div_prime_pow_lt₂ (p := p) 1 (div_pos θ1 pp)).exists_forall_of_atTop
    exact ⟨m', hm' _ (Nat.le_add_left _ _)⟩
  obtain ⟨c, hc⟩ := (hW (ψ (m₁ + j₀)) (bd _) (rel j₀)).2
  obtain ⟨y, ym, ty, iwy, tcy, ivy, ply⟩ := hr c
  have yL : y ∈ fx (Qb p) X.T.af O₁ := adjoin_simple_le_iff.2 hv ym
  have tr : ∀ a, HasNoPoleOverDisc p v a → HasNoPoleOverDisc p y a := fun a ha V e pl e1 l => let ⟨a', n1, l', _⟩ := ply V e pl e1 l; ha V a' pl n1 l'
  have low : ∀ j w, LiesOverDiscRadiusGe p w v r → μw * r ^ Nw ≤ w (ψ ((m₁ + j₀) + j)) := fun j w i =>
    (hW (ψ ((m₁ + j₀) + j)) (bd _) (by rw [add_assoc]; exact rel _)).1 w r i
  have U0 : ∀ V (e : Qb p), IsPlaceTrivialOnConstants (Qb p) V → ‖e‖ ≤ 1 → V.valuation (y - algebraMap _ _ e) < 1 → V.valuation (ψ (m₁ + j₀)) = 1 := fun V e pl e1 l => by
    obtain ⟨a', n1, l', ne⟩ := ply V e pl e1 l
    refine le_antisymm ((V.valuation_le_one_iff _).2 ((bd (m₁ + j₀)).2.1 V a' pl n1 l')) (not_lt.1 fun o => ?_)
    obtain ⟨j, ej⟩ := hc V a' pl n1 l' o
    exact ne j ej
  have U : ∀ j V (e : Qb p), IsPlaceTrivialOnConstants (Qb p) V → ‖e‖ ≤ 1 → V.valuation (y - algebraMap _ _ e) < 1 → V.valuation (ψ ((m₁ + j₀) + j)) = 1 := fun j V e pl e1 l => by
    have bh : (p : Qb p)⁻¹ • ((ψ ((m₁ + j₀) + j) - ψ (m₁ + j₀)) / ψ (m₁ + j₀)) ∈ Bd y (fx (Qb p) X.T.af O₁) := by
      refine ⟨IntermediateField.smul_mem _ (div_mem (sub_mem (bd _).1 (bd _).1) (bd _).1), fun V' e' pl' e1' l' => ?_, fun w g => ?_⟩
      · rw [Algebra.smul_def, div_eq_mul_inv]
        refine mul_mem (pl'.2 _ (isAlgebraic_algebraMap _)) (mul_mem (sub_mem (tr _ (bd _).2.1 V' e' pl' e1' l') (tr _ (bd _).2.1 V' e' pl' e1' l')) ?_)
        exact (V'.valuation_le_one_iff _).1 (by rw [map_inv₀, U0 V' e' pl' e1' l', inv_one])
      · have i := ivy w (.inr g)
        have l0 := low 0 w i
        rw [add_zero] at l0
        have d0 := dψ (m₁ + j₀) j w i.1 i.2.1
        rw [Algebra.smul_def, map_mul, g.1.2, norm_inv, np, inv_inv, map_div₀, ← mul_div_assoc, div_le_one (θ1.trans_le l0)]
        calc (p : ℝ) * w (ψ ((m₁ + j₀) + j) - ψ (m₁ + j₀)) ≤ p * (μw * r ^ Nw / p) := mul_le_mul_of_nonneg_left (d0.trans hj₀.le) pp.le
          _ = μw * r ^ Nw := by field_simp
          _ ≤ _ := l0
    obtain ⟨b, b1, lb⟩ := fixedField_property_of_transcendental X pv O₁ yL ty _ bh V e pl e1 l
    exact valuation_eq_one_of_near_unit pl (by rw [np]; exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.1.one_lt)) (U0 V e pl e1 l) b1 lb
  refine ⟨y, yL, fun d hd => ?_, tcy, ⟨β • X.x, smul_coordinate_mem_fixedField X β O, transcendental_smul_coordinate X β0, tr _ rgx⟩, fun S hS γ γ0 => ?_⟩
  · obtain ⟨d₀, md, e⟩ := hRp d hd
    have ey : X.T.af d y = X.T.af d₀ y := by
      have := (mem_fixedField_action_iff X _ _).1 yL _ e
      calc X.T.af d y = X.T.af (d₀ * (d₀⁻¹ * d)) y := by rw [mul_inv_cancel_left]
        _ = X.T.af d₀ (X.T.af (d₀⁻¹ * d) y) := by rw [map_mul]; rfl
        _ = _ := by rw [this]
    rw [ey]
    exact ⟨iw_map_ringAut (X.T.lin.1 d₀) G₁.1 (iwy _ (hS₀ ▸ Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ md)))),
      iw_map_ringAut (X.T.lin.1 d₀) G₂.1 (iwy _ (hS₀ ▸ Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ md))))⟩
  have iS' : ∀ w ∈ S, LiesOverDiscRadiusGe p w v r := fun w m => by
    rw [hS] at m
    rcases m with rfl | rfl | g
    · exact ivy _ (.inl m₁S)
    · exact ivy _ (.inl m₂S)
    · exact ivy _ (.inr g)
  obtain ⟨K, hK⟩ := val_logDeriv_sub_form_le_div_prime_pow X hζ O h1 h4 sm hv tv β0 μ0 hrg hiv δ0 hA r0
  have i₁ := ivy w₁ (.inl m₁S)
  have ℓ : 0 < ‖δ.leadingCoeff‖ * (μ * r ^ N) ^ δ.roots.card := mul_pos (norm_pos_iff.2 (leadingCoeff_ne_zero.2 δ0)) (pow_pos (hiv w₁ r i₁).2.2.1 _)
  have M0 : 0 < (‖δ.leadingCoeff‖ * (δ.roots.map fun z => max 1 ‖z‖).prod) := ℓ.trans_le ((leadingCoeff_mul_pow_le_val_aeval (hiv w₁ r i₁) δ).trans (val_aeval_le_leadingCoeff_mul_prod_max (hiv w₁ r i₁).1 (hiv w₁ r i₁).2.1 δ))
  have δu0 : aeval (β • X.x) δ ≠ 0 := fun o => by
    have := leadingCoeff_mul_pow_le_val_aeval (hiv w₁ r i₁) δ
    rw [o, map_zero] at this
    exact absurd this (not_le.2 ℓ)
  have lam0 : 0 < (μw * r ^ Nw * p ^ q / (‖δ.leadingCoeff‖ * (δ.roots.map fun z => max 1 ‖z‖).prod)) := div_pos (mul_pos θ1 Q) M0
  have lφ : ∀ j w, LiesOverDiscRadiusGe p w v r → (μw * r ^ Nw * p ^ q / (‖δ.leadingCoeff‖ * (δ.roots.map fun z => max 1 ‖z‖).prod)) ≤ w (φf ((m₁ + j₀) + j)) := fun j w i => by
    have := low j w i
    rw [wψ _ w i.1, inv_mul_eq_div, le_div_iff₀ Q] at this
    rw [div_le_iff₀' M0]
    exact this.trans (mul_le_mul_of_nonneg_right (val_aeval_le_leadingCoeff_mul_prod_max (hiv w r i).1 (hiv w r i).2.1 δ) (w.nonneg _))
  obtain ⟨j, hj⟩ : ∃ j, K / (p : ℝ) ^ ((m₁ + j₀) + j) < γ * (‖β‖ * (μw * r ^ Nw * p ^ q / (‖δ.leadingCoeff‖ * (δ.roots.map fun z => max 1 ‖z‖).prod))) := by
    obtain ⟨m', hm'⟩ := (eventually_div_prime_pow_lt₂ (p := p) K (mul_pos γ0 (mul_pos nβ lam0))).exists_forall_of_atTop
    exact ⟨m', hm' _ (Nat.le_add_left _ _)⟩
  have wω : ∀ w, LiesOverDiscRadiusGe p w v r → ‖β‖ * (μw * r ^ Nw * p ^ q / (‖δ.leadingCoeff‖ * (δ.roots.map fun z => max 1 ‖z‖).prod)) ≤ w (φf ((m₁ + j₀) + j) * X.D (β • X.x)) := fun w i => by
    rw [derivation_smul_coordinate, map_mul, i.1.2, mul_comm]
    exact mul_le_mul_of_nonneg_right (lφ j w i) nβ.le
  have φ0 : φf ((m₁ + j₀) + j) ≠ 0 := fun o => by
    have := lφ j w₁ i₁
    rw [o, map_zero] at this
    exact absurd this (not_le.2 lam0)
  have pq0 : algebraMap (Qb p) X.T.KK ((p : Qb p) ^ q) ≠ 0 := (_root_.map_ne_zero _).2 (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.1.ne_zero))
  have dv : ∀ V (e : Qb p), IsPlaceTrivialOnConstants (Qb p) V → ‖e‖ ≤ 1 → V.valuation (y - algebraMap _ _ e) < 1 → ∀ g, aeval (β • X.x) δ * g ∈ V → g / φf ((m₁ + j₀) + j) ∈ V := fun V e pl e1 l g hg => by
    have u1 := U j V e pl e1 l
    have s : ∀ dd A f : X.T.KK, dd ≠ 0 → A ≠ 0 → f ≠ 0 → g / f = A * (dd * g) * (A * (dd * f))⁻¹ := fun dd A f _ _ _ => by field_simp
    have e2 : ψ ((m₁ + j₀) + j) = algebraMap _ _ ((p : Qb p) ^ q) * (aeval (β • X.x) δ * φf ((m₁ + j₀) + j)) := (hψ _).trans (Algebra.smul_def _ _)
    rw [s _ _ _ δu0 pq0 φ0, ← e2]
    exact mul_mem (mul_mem (pl.2 _ (isAlgebraic_algebraMap _)) hg) ((V.valuation_le_one_iff _).1 (by rw [map_inv₀, u1, inv_one]))
  refine ⟨φf ((m₁ + j₀) + j) * X.D (β • X.x), mul_mem (hφ _).2.1 (derivation_mem_fixedField X (smul_coordinate_mem_fixedField X β O)), fun a ha V e pl e1 l => ?_, fun w m => ?_, fun O' le' e nor ce ε ε0 => ?_⟩
  · rw [div_mul_eq_div_div_swap]
    refine dv V e pl e1 l _ ?_
    rw [← mul_div_assoc]
    exact hδ1 V pl (tr _ rgx V e pl e1 l) a (ha V e pl e1 l)
  · refine ⟨cτ, eventually_atTop.2 ⟨(m₁ + j₀) + j, fun k hk z' kz' => ?_⟩⟩
    obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le hk
    exact ((hK τ _ i' _ z' _ (hφ _) kz' w (iS' w m)).trans_lt hj).trans_le (mul_le_mul_of_nonneg_left (wω w (iS' w m)) γ0.le)
  · obtain ⟨C', n', hA'⟩ := hδ O' le' nor
    obtain ⟨K', hK'⟩ := val_logDeriv_sub_form_le_div_prime_pow X hζ O' h1 h4 sm hv tv β0 μ0 hrg hiv δ0 hA' r0
    obtain ⟨k₁, hk₁⟩ := (eventually_div_prime_pow_lt₂ (p := p) K' ε0).exists
    obtain ⟨ze, kze⟩ := exists_kummer_root_of_isPrimitiveRoot (X := X) hζ ce k₁
    obtain ⟨φe, Ae⟩ := exists_isApproxKummerForm X hζ O' hA' kze
    refine ⟨φe / φf ((m₁ + j₀) + j), div_mem Ae.2.1 (fixedField_action_antitone X le' (hφ _).2.1), fun V e' pl e1 l => dv V e' pl e1 l φe (tr _ (hrg _ Ae.2.2.1) V e' pl e1 l),
      fun w m => ⟨ce, eventually_atTop.2 ⟨k₁, fun k hk z' kz' => ?_⟩⟩⟩
    obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show φe / φf ((m₁ + j₀) + j) * (φf ((m₁ + j₀) + j) * X.D (β • X.x)) = φe * X.D (β • X.x) by field_simp]
    exact (hK' e _ i' _ z' _ Ae kz' w (iS' w m)).trans_lt hk₁
theorem of_nx (h : ZeroFreeDiscConjugatesMissPoint) : ZeroFreeDiscWithParameter := fun p _ X ζ O τ hζ cτ w₁ w₂ y₁ y₂ ξ O₁ le G₁ G₂ hξ =>
  let ⟨u, a, b, c, _, d⟩ := h p X ζ O τ hζ cτ w₁ w₂ y₁ y₂ ξ O₁ le G₁ G₂ hξ; ⟨u, a, b, c, d⟩
theorem zeroFreeDiscWithParameter_of_discPointValues (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (g6 : G6) (g7 : G7) (rt : RadiiStatement) (rg : RemovingPoles) (sm : InertiaFieldSmooth) (pv : DiscPointValues) (wl : ZeroCountStableAndBoundedBelow) : ZeroFreeDiscWithParameter :=
  of_nx (zeroFreeDiscConjugatesMissPoint_of_discPointValues h1 h2 h3 h4 g6 g7 rt rg sm pv wl)
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
