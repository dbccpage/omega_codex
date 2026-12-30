import Gln.AnabelianGeometry.ReciprocityLaw.Prym.OrbitDefs
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.OrbitInertia
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.OrbitTameCharts
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.OrbitTameResolvent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Main.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part02.Lemmas.Part24

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Orbit
open IntermediateField ProPGrothendieck.CurveTowers.G ProPGrothendieck.MotivicMarkedExtensions.T1
open ProPGrothendieck (fx tower_mem_fixedField_iff tower_mem_fixedField_top_iff)

namespace Tame
variable {p : ℕ} [Fact p.Prime] {k : ℕ}

section Constants
variable {F : Type} [Field F] [Algebra (PadicAlgCl p) F] {a : F}

variable (p) in
theorem exists_const_of_pow_eq_one (hk : k ≠ 0) (h : a ^ k = 1) :
    ∃ ω : PadicAlgCl p, ω ^ k = 1 ∧ algebraMap _ F ω = a := by
  have : NeZero k := ⟨hk⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) k
  obtain ⟨i, -, rfl⟩ := (hζ.map_of_injective (algebraMap _ F).injective).eq_pow_of_pow_eq_one h
  exact ⟨ζ ^ i, by rw [pow_right_comm, hζ.pow_eq_one, one_pow], map_pow ..⟩

variable (p) in
theorem exists_rootOfUnity_near {v : AbsoluteValue F ℝ} {b : F} (hk : k ≠ 0)
    (h : v (a ^ k - b ^ k) < 1) :
    ∃ ω : PadicAlgCl p, ω ^ k = 1 ∧ v (a - algebraMap _ F ω * b) < 1 := by
  have : NeZero k := ⟨hk⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) k
  rw [(hζ.map_of_injective (algebraMap _ F).injective).pow_sub_pow_eq_prod_sub_mul _ _ hk.bot_lt,
    map_prod] at h
  contrapose! h
  refine Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl
    fun z hz => ?_
  obtain ⟨ω, hω, rfl⟩ :=
    exists_const_of_pow_eq_one p hk ((Polynomial.mem_nthRootsFinset hk.bot_lt _).1 hz)
  exact h ω hω

theorem exists_finset_constants {L : Set F} (ha : a ∈ adjoin (PadicAlgCl p) L) :
    ∃ J : Finset (PadicAlgCl p), ∀ γ : RingAut F, (∀ z ∈ L, γ z = z) →
      (∀ c ∈ J, γ (algebraMap _ F c) = algebraMap _ F c) → γ a = a := by
  classical
  induction ha using adjoin_induction with
  | mem z hz => exact ⟨∅, fun _ h _ => h z hz⟩
  | algebraMap c => exact ⟨{c}, by simp⟩
  | inv _ _ h => exact h.imp fun _ h γ hL hJ => by rw [map_inv₀, h γ hL hJ]
  | add _ _ _ _ h h' | mul _ _ _ _ h h' =>
    obtain ⟨⟨J, h⟩, J', h'⟩ := And.intro h h'
    refine ⟨J ∪ J', fun γ hL hJ => ?_⟩
    rw [Finset.forall_mem_union] at hJ
    simp [h γ hL hJ.1, h' γ hL hJ.2]

end Constants

variable {X : Fr p} {N : Subfield X.T.KK} {γ : RingAut X.T.KK} {a : X.T.KK}
  {U : ValuationSubring X.T.KK} {χ : X.P →* PadicAlgCl p}

theorem chart_of_good (O : OpenSubgroup X.P)
    (h : Gd X.v X.D (fx (PadicAlgCl p) X.T.af O.toSubgroup) X.x) :
    dsC X.v X.D (fx (PadicAlgCl p) X.T.af O.toSubgroup) X.x := by
  obtain ⟨-, -, hgenus, _, -⟩ := Z.towerLayersStatement_holds p X O _ rfl
  exact CurvesPositiveChar.u0_C X.gd.1 X.gd.2.1 hgenus h

theorem good_of_tame (V : OpenNormalSubgroup X.P) (hk : ¬ p ∣ k) (h : ∀ u, u ^ k ∈ V.toSubgroup) :
    Gd X.v X.D (fx _ X.T.af V.toSubgroup) X.x ∧
      CurvesPositiveChar.MapsFixNoPoint X.v (fx (PadicAlgCl p) X.T.af ⊤) (fx _ X.T.af V.toSubgroup) := by
  refine GoodReductionTowerFrames.Gd_and_Fe_of_KM_LY_UG (fun hp => hk ?_) Z.towerLayersStatement_holds Top.main_lemma81 Top.main_lemma36
  obtain ⟨⟨u⟩, hu⟩ := exists_prime_orderOf_dvd_card' (G := X.P ⧸ V.toSubgroup) p hp
  exact hu.symm.dvd.trans (orderOf_dvd_of_pow_eq_one ((QuotientGroup.eq_one_iff _).2 (h u)))

theorem exists_generator (hχ : IsTame χ) : ∃ t, X.v t = 1 ∧ ∀ u, X.T.af u t = χ u • t := by
  have hlocal : IsLocallyConstant χ := (IsLocallyConstant.iff_exists_open _).2 fun u =>
    ⟨_, hχ.isOpen_ker.preimage (continuous_const_mul u⁻¹), by simp, fun w (hw : χ _ = 1) => by
      rw [← mul_inv_cancel_left u w, map_mul, hw, mul_one]⟩
  obtain ⟨t, ht0, ht⟩ := (Z.towerLayersStatement_holds p X ⊤ _ rfl).2.2.2.2.2.2.2 (χ.comp (Subgroup.subtype _))
    (hlocal.comp_continuous continuous_subtype_val)
  obtain ⟨c, hc0, hc⟩ := H.hasValueOfConstant_tower X (GoodReductionTowerFrames.Gs_v_x X) t ht0
  refine ⟨t / algebraMap _ _ c, by simpa [X.gd.2.1, hc], fun u => ?_⟩
  rw [map_div₀, X.T.lin.1, ← smul_div_assoc]
  exact congrArg (· / _) (ht ⟨u, trivial⟩)

theorem splits_of_closed (hχ : IsTame χ) (hU : ∀ c : PadicAlgCl p, algebraMap _ _ c ∈ U ↔ ‖c‖ ≤ 1)
    {y : X.T.KK} (hyU : y ∈ U) (hy : y = X.x ∨ y = X.x⁻¹) {c : unitBallValuationSubring₂ p}
    (hc : U.valuation (y - algebraMap (PadicAlgCl p) _ c) < 1) :
    ∃ z, (∀ u, X.T.af u z = χ u • z) ∧ U.valuation (z - 1) < 1 := by
  obtain ⟨k, hk, hpow⟩ := hχ.exists_pow_eq_one
  let V : OpenNormalSubgroup X.P := ⟨⟨χ.ker, hχ.isOpen_ker⟩, χ.normal_ker⟩
  obtain ⟨hgood, hfree⟩ := good_of_tame V hk fun u => (map_pow χ u k).trans (hpow u)
  have hC := chart_of_good V.toOpenSubgroup hgood
  have hx := (tower_mem_fixedField_top_iff X.T _).1 X.gd.2.2.2.1.1.1
  let R := integralChartSubring (fx (PadicAlgCl p) X.T.af V.toSubgroup) y
  have hR (u : X.P) (a) (ha : a ∈ R) : X.T.af u a ∈ R :=
    map_mem_chart (by obtain rfl | rfl := hy <;> simp [hx]) (X.T.lin.1 u)
      (fun a ha => (GoodReductionTowerFrames.towerAction_mem_and_valuation_eq hfree u a ha).1) ha
  have hinertia (u : X.P) (hu : ∀ a ∈ R, U.valuation (X.T.af u a - a) < 1) : χ u = 1 := by
    obtain ⟨W, hW, hyW, hcentre⟩ := exists_point hgood hC hU hy hyU
    obtain ⟨t, ht1, ht⟩ := exists_generator hχ
    have : X.T.af u t = t :=
      (hfree.2 (.ofRingEquiv (f := X.T.af u) fun a => (tower_mem_fixedField_top_iff X.T _).1 a.2 u)).2 W hW
        (fun a => map_mem_point_iff (σ := X.T.af u) hgood
          (X.v.pos_iff.1 (abs_coordinate hC ▸ one_pos)) hy hW hyW
          (fun a ha => (GoodReductionTowerFrames.towerAction_mem_and_valuation_eq hfree u a ha).2)
          fun a ha => hcentre _ (sub_mem (hR u a ha) ha) (hu a ha))
        t ((tower_mem_fixedField_iff X.T _ _).2 fun d (hd : χ d = 1) => by rw [ht, hd, one_smul])
    exact smul_left_injective _ (X.v.pos_iff.1 (ht1 ▸ one_pos)) (by simpa [ht] using this)
  let _ := MulSemiringAction.compHom X.T.KK X.T.af
  have := V.toSubgroup.quotient_finite_of_isOpen V.isOpen
  have : V.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨z, hzR, hunit, hz⟩ := exists_unit_eigenvector ((algebraMap _ X.T.KK).toMonoidHom.comp χ)
    (fun u _ => X.T.lin.1 u _) R
    (fun u => const_mem_chart (norm_eq_one_of_pow_eq_one (ne_zero_of_not_dvd hk) (hpow u)).le) hR
    V.toSubgroup (fun u (hu : χ u = 1) => by simp [hu]) U
    (fun a ha => mem_valuationSubring_of_isIntegral_integralPolynomialRing U (fun c => (hU c).2) hyU ha.2)
    fun u hu => hinertia u fun a ha => hu a ha ((tower_mem_fixedField_iff X.T _ _).1 ha.1)
  obtain ⟨⟨e, _⟩, he : U.valuation (z - algebraMap _ _ e) < 1⟩ :=
    exists_valuation_sub_lt_one_of_isIntegral U (fun c => (hU c).2) c hc hzR.2
  have he1 : U.valuation (algebraMap _ _ e) = 1 :=
    (U.valuation.map_eq_of_sub_lt (by rwa [Valuation.map_sub_swap, hunit])).trans hunit
  refine ⟨z / algebraMap _ _ e, fun u => ?_, ?_⟩
  · rw [map_div₀, X.T.lin.1, ← smul_div_assoc, Algebra.smul_def]
    exact congrArg (· / _) (hz u)
  · rwa [div_sub_one fun h => by simp [h] at he1, map_div₀, he1, div_one]

theorem deck_pow_apply (hk : k ≠ 0) (ha : a ^ k ∈ fx (PadicAlgCl p) X.T.af ⊤) (u : X.P) :
    X.T.af (u ^ k) a = a := by
  obtain rfl | ha0 := eq_or_ne a 0
  · exact map_zero _
  obtain ⟨ω, hω, e⟩ := exists_const_of_pow_eq_one (a := X.T.af u a / a) p hk
    (by rw [div_pow, ← map_pow, (tower_mem_fixedField_top_iff X.T _).1 ha, div_self (pow_ne_zero _ ha0)])
  have (i : ℕ) : X.T.af (u ^ i) a = algebraMap _ _ (ω ^ i) * a := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', map_mul, RingAut.mul_apply, ih, map_mul, X.T.lin.1, pow_succ, map_mul, e,
        mul_assoc, div_mul_cancel₀ _ ha0]
  rw [this, hω, map_one, one_mul]

variable (hN : X.IsModelOverPadicField N)
include hN

theorem padic_mem (c : ℚ_[p]) : algebraMap (PadicAlgCl p) X.T.KK (algebraMap _ _ c) ∈ N :=
  hN.2.1.elim fun B e => e.ge (padic_mem_padicSubfield B c)

theorem exists_map_const (hγ : ∀ z ∈ N, γ z = z) (c : PadicAlgCl p) :
    ∃ c' : PadicAlgCl p, γ (algebraMap _ _ c) = algebraMap _ _ c' ∧ ‖c'‖ = ‖c‖ := by
  obtain ⟨g, hg⟩ := exists_algEquiv_constants (padic_mem hN) hγ
  exact ⟨g c, hg c, (spectralNorm_eq_of_equiv g c).symm⟩

theorem exists_deck_of_overGauss (hγ : ∀ z ∈ N, γ z = z) (hU : OverGauss U p X.x) :
    ∃ u, ∀ z, γ z ∈ U ↔ X.T.af u z ∈ U := by
  have hgood := X.gd.2.2.2
  have hC := chart_of_good ⊤ hgood
  obtain ⟨u, -, hu⟩ := ProPGrothendieck.CurveTowers.T.L.section12_lemma4 (H.pullbackTower₂ X (.id _) continuous_id Function.injective_id) ⊤
    (U.comap (γ : X.T.KK →+* X.T.KK)) U fun z hz =>
      ((hU.comap (hγ _ hN.1) (exists_map_const hN hγ)).mem_iff hgood hC hz).trans
        (hU.mem_iff hgood hC hz).symm
  exact ⟨u, fun z => (hu z).symm⟩

theorem abs_map (hγ : ∀ z ∈ N, γ z = z) (hk : ¬ p ∣ k) (ha : ∀ u, X.T.af (u ^ k) a = a) :
    X.v (γ a) = X.v a := by
  obtain rfl | ha0 := eq_or_ne a 0
  · simp
  let S : OpenSubgroup X.P := ⟨(MulAction.stabilizer _ a).comap X.T.af, X.T.lin.2 a⟩
  have := S.toSubgroup.quotient_finite_of_isOpen S.isOpen
  have : S.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let V : OpenNormalSubgroup X.P := ⟨⟨_, Subgroup.isOpen_of_isClosed_of_finiteIndex _
    (S.toSubgroup.normalCore_isClosed S.isClosed)⟩, S.toSubgroup.normalCore_normal⟩
  have hgood := (good_of_tame V hk fun u d => by rw [← conj_pow]; exact ha _).1
  have hC := chart_of_good V.toOpenSubgroup hgood
  have hle {b} (hb : b ∈ fx (PadicAlgCl p) X.T.af V.toSubgroup) (h : X.v b = 1) : X.v (γ b) ≤ 1 :=
    (((overGauss_self hC).comap (hγ _ hN.1) (exists_map_const hN hγ)).mem_iff hgood hC hb).2 h.le
  have haV := (tower_mem_fixedField_iff X.T V.toSubgroup a).2 fun d hd => S.toSubgroup.normalCore_le hd
  obtain ⟨c, hc0, hc, -⟩ := hC.nrm' haV ha0
  obtain ⟨c', hc', hnorm⟩ := exists_map_const hN hγ c
  have h₁ := hle (div_mem haV (IntermediateField.algebraMap_mem _ c)) (by simpa [hC.hc, hc])
  have h₂ := hle (div_mem (IntermediateField.algebraMap_mem _ c) haV) (by simpa [hC.hc, hc])
  rw [map_div₀, map_div₀, hc', hC.hc, hnorm, ← hc, div_le_one (by simpa)] at h₁ h₂
  exact h₁.antisymm h₂

variable (hresidue : ∀ γ ∈ inertialOver p N, ∀ a ∈ fx (PadicAlgCl p) X.T.af ⊤, X.v a ≤ 1 →
  X.v (γ a - a) < 1)
include hresidue

theorem exists_reduction_character (hk : ¬ p ∣ k) (ha1 : X.v a = 1)
    (ha : a ^ k ∈ fx (PadicAlgCl p) X.T.af ⊤) :
    ∃ ξ : inertialGroup (padic_mem hN) →* PadicAlgCl p, ∀ γ, ξ γ ^ k = 1 ∧
      ∀ ω : PadicAlgCl p, ω ^ k = 1 → γ.1 a = ω • a → ξ γ = ω := by
  have hk0 := ne_zero_of_not_dvd hk
  obtain ⟨hv, hconst, -⟩ := X.gd
  choose ξ hpow hnear using fun γ : inertialGroup (padic_mem hN) =>
    exists_rootOfUnity_near (v := X.v) (a := γ.1 a) (b := a) p hk0
      (map_pow γ.1 a k ▸ hresidue γ γ.2 _ ha (by simp [ha1]))
  have hunique (γ : inertialGroup (padic_mem hN)) {ω : PadicAlgCl p} (hω : ω ^ k = 1)
      (h : X.v (γ.1 a - algebraMap _ _ ω * a) < 1) : ξ γ = ω := by
    have hnorm := norm_eq_one_of_pow_eq_one hk0 hω
    have hω0 : ω ≠ 0 := norm_pos_iff.1 (hnorm ▸ one_pos)
    have := (H.val_sub_le_max ⟨hv, hconst⟩ _ _).trans_lt (max_lt h (hnear γ))
    rw [sub_sub_sub_cancel_left, ← sub_mul, ← map_sub, map_mul, hconst, ha1, mul_one] at this
    exact (div_eq_one_iff_eq hω0).1 (eq_one_of_norm_sub_one_lt hk (by simp [div_pow, hpow, hω])
      (by rwa [div_sub_one hω0, norm_div, hnorm, div_one]))
  refine ⟨⟨⟨ξ, hunique 1 (one_pow k) (by simp)⟩, fun γ δ => hunique _ (by simp [mul_pow, hpow]) ?_⟩,
    fun γ => ⟨hpow γ, fun ω hω e => hunique γ hω (by simp [e, Algebra.smul_def])⟩⟩
  have e : γ.1 (δ.1 a) - algebraMap _ _ (ξ γ * ξ δ) * a = γ.1 (δ.1 a - algebraMap _ _ (ξ δ) * a) +
      algebraMap _ _ (ξ δ) * (γ.1 a - algebraMap _ _ (ξ γ) * a) := by
    rw [map_sub, map_mul, map_mul, apply_rootOfUnity γ.2 hk (hpow δ)]
    ring
  refine (congrArg X.v e).trans_lt ((hv _ _).trans_lt (max_lt ?_ ?_))
  · refine (abs_map hN γ.2.1 hk fun u => ?_).trans_lt (hnear δ)
    rw [map_sub, map_mul, X.T.lin.1, deck_pow_apply hk0 ha,
      deck_pow_apply hk0 (map_pow δ.1 a k ▸ B.ringAut_maps_fx_top hN δ.2.1 _ ha)]
  · simpa [hconst, norm_eq_one_of_pow_eq_one hk0 (hpow δ)] using hnear γ

theorem descends (hχ : IsTame χ) {L : Subfield X.T.KK} {f : ℕ} (hL : N ≤ L) (hf : f ≠ 0)
    (horder : ∀ u, (∀ a ∈ L, X.T.af u a = a) → χ u ^ f = 1) :
    ∃ t ≠ 0, (∀ u, X.T.af u t = χ u • t) ∧ ∀ γ ∈ inertialOver p L, γ (t ^ f) = t ^ f := by
  have := hN.2.2.2
  obtain ⟨k, hk, hpow⟩ := hχ.exists_pow_eq_one
  obtain ⟨a, ha1, ha⟩ := exists_generator hχ
  obtain ⟨ξ, hξ⟩ := exists_reduction_character hN hresidue hk ha1
    ((tower_mem_fixedField_top_iff X.T _).2 fun u => by rw [map_pow, ha, smul_pow, hpow, one_smul])
  let ξ' := (algebraMap _ X.T.KK).toMonoidHom.comp ξ
  have hfixed (γ δ : inertialGroup (padic_mem hN)) : γ • ξ' δ = ξ' δ :=
    apply_rootOfUnity γ.2 hk (hξ δ).1
  obtain ⟨t, -, ht0, ht⟩ := exists_eigenvector ξ' hfixed ⊤ (by simp) (by simp) N (·.2.1)
    (fun _ : Unit => a) (by simp) fun γ h => by
      simp [ξ', (hξ γ).2 1 (one_pow k) ((h ()).trans (one_smul _ a).symm)]
  have hdeck (u) : X.T.af u t = χ u • t := by
    let γ : inertialGroup (padic_mem hN) := ⟨X.T.af u,
      fun z hz => (tower_mem_fixedField_top_iff X.T _).1 (hN.2.2.1.le (subset_adjoin _ _ hz)) u,
      fun c _ => ⟨c, X.T.lin.1 u c, by simp⟩⟩
    rw [← (hξ γ).2 _ (hpow u) (ha u), Algebra.smul_def]
    exact ht γ
  obtain ⟨J, hJ⟩ := exists_finset_constants (a := t ^ f) <|
    B.fixedField_le_of_fixingSubgroup_le (adjoin (PadicAlgCl p) L) (χ ^ f).ker (hN.2.2.1.ge.trans (adjoin.mono _ _ _ hL))
      (fun u hu => horder u fun a ha => hu a (subset_adjoin _ _ ha))
      ((tower_mem_fixedField_iff X.T _ _).2 fun u (hu : χ u ^ f = 1) => by rw [map_pow, hdeck, smul_pow, hu, one_smul])
  let Γ := inertialGroup fun c => hL (padic_mem hN c)
  let i : Γ →* inertialGroup (padic_mem hN) := Subgroup.inclusion fun _ h => inertialOver_anti hL h
  have htf (γ : Γ) : γ.1 (t ^ f) = ξ' (i γ) ^ f * t ^ f := by
    rw [map_pow, ← mul_pow, ← ht]; rfl
  obtain ⟨_, ⟨c, rfl⟩, hc0, hc⟩ := exists_eigenvector (ξ'.comp i ^ f)
    (fun γ δ => (smul_pow' ..).trans (congrArg (· ^ f) (hfixed (i γ) (i δ))))
    (algebraMap (PadicAlgCl p) X.T.KK).range (fun γ => ⟨ξ (i γ) ^ f, map_pow ..⟩)
    (by rintro γ _ ⟨c, rfl⟩; exact (exists_map_const hN (i γ).2.1 c).imp fun _ h => h.1.symm)
    N (fun γ => (i γ).2.1) (fun c : J => algebraMap _ _ c.1) (fun c => ⟨c, rfl⟩) fun γ h =>
      (mul_eq_right₀ (pow_ne_zero f ht0)).1 ((htf γ).symm.trans (hJ γ γ.2.1 fun c hc => h ⟨c, hc⟩))
  obtain ⟨e, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hf.bot_lt
  refine ⟨t / algebraMap _ _ e, div_ne_zero ht0 (by simpa [hf] using hc0), fun u => ?_,
    fun γ hγ => ?_⟩
  · rw [map_div₀, X.T.lin.1, hdeck, smul_div_assoc]
  · rw [div_pow, ← map_pow, map_div₀]
    exact (congrArg₂ (· / ·) (htf ⟨γ, hγ⟩) (hc ⟨γ, hγ⟩)).trans
      (mul_div_mul_left _ _ (pow_ne_zero f ((Group.isUnit _).map ξ').ne_zero))

end Tame

theorem goodForms : GoodForms := by
  intro p _ X
  obtain ⟨T, hT, hresidue⟩ := Tame.exists_residue_generators (Tame.chart_of_good ⊤ X.gd.2.2.2)
  refine ⟨T, fun a ha => (tower_mem_fixedField_top_iff X.T _).1 (hT a ha), fun N hN hTN => ⟨?_, fun U hU => ?_⟩⟩
  · refine fun χ L f hχ hL hf => Tame.descends hN (fun γ hγ => ?_) hχ hL (ne_zero_of_not_dvd hf)
    refine hresidue γ (hγ.1 _ hN.1) (fun a ha => hγ.1 a (hTN a ha)) fun c hc => ?_
    obtain ⟨c', e, hnear⟩ := hγ.2 c hc
    rwa [e, ← map_sub, X.gd.2.1]
  · obtain h | ⟨y, hyU, hy, c, hc⟩ := Tame.overGauss_or hU X.x
    · exact .inl fun γ hγ => Tame.exists_deck_of_overGauss hN hγ.1 h
    · exact .inr fun χ hχ => Tame.splits_of_closed hχ hU hyU hy hc

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Orbit
