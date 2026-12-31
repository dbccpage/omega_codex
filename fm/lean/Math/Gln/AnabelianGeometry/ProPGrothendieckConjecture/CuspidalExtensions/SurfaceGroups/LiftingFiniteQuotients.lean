import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.ProPGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.DenseGenerators
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Assembly.MarkedExtensionExistence

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
section
variable {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] [Pf P]
theorem finite_quotient_openNormalSubgroup (V : OpenNormalSubgroup P) : Finite (P ⧸ V.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ V.isOpen
theorem isLocallyConstant_quotient_mk_openNormalSubgroup (V : OpenNormalSubgroup P) : IsLocallyConstant (QuotientGroup.mk' V.toSubgroup) :=
  have : DiscreteTopology (P ⧸ V.toSubgroup) := QuotientGroup.discreteTopology V.isOpen
  (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk
theorem isPGroup_quotient_of_Pp (h : IsProPGroup₃ p P) (V : OpenNormalSubgroup P) : IsPGroup p (P ⧸ V.toSubgroup) := by
  obtain ⟨e, he⟩ := h V.toOpenSubgroup
  exact IsPGroup.of_card (n := e) he
theorem exists_openNormalSubgroup_coset_subset_nhds {O : Set P} {x : P} (hO : O ∈ nhds x) :
    ∃ V : OpenNormalSubgroup P, ∀ y, QuotientGroup.mk' V.toSubgroup x = QuotientGroup.mk' V.toSubgroup y → y ∈ O := by
  obtain ⟨W, h1, h2, h3⟩ := mem_nhds_iff.1 hO
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (h2.preimage (continuous_const_mul x)) (by simpa using h3)
  refine ⟨U, fun y hy => h1 ?_⟩
  have := hU (QuotientGroup.eq.1 hy)
  simpa using this
theorem eq_of_forall_openNormal_quotient_eq {x y : P} (h : ∀ V : OpenNormalSubgroup P, QuotientGroup.mk' V.toSubgroup x = QuotientGroup.mk' V.toSubgroup y) : x = y := by
  by_contra hn
  obtain ⟨V, hV⟩ := exists_openNormalSubgroup_coset_subset_nhds (compl_singleton_mem_nhds hn)
  exact hV y (h V) rfl
theorem locallyConstant_hom_ext_of_dense_closure {X D : Type} [Group X] [TopologicalSpace X] [Group D] {S : Set X} (hS : Dense (Subgroup.closure S : Set X))
    (f g : X →* D) (hf : IsLocallyConstant f) (hg : IsLocallyConstant g) (h : ∀ a ∈ S, f a = g a) : f = g :=
  letI : TopologicalSpace D := ⊥
  have : DiscreteTopology D := ⟨rfl⟩
  continuous_hom_ext_of_topological_generators hS f g hf.continuous hg.continuous h
theorem exists_lift_of_maps_to_finite_quotients {X : Type} [Group X] [TopologicalSpace X] {S : Set X} (hS : Dense (Subgroup.closure S : Set X))
    (t : ∀ V : OpenNormalSubgroup P, X →* P ⧸ V.toSubgroup) (ht : ∀ V, IsLocallyConstant (t V))
    (h : ∀ a ∈ S, ∃ y, ∀ V, t V a = QuotientGroup.mk' V.toSubgroup y) :
    ∃ f : X →ₜ* P, ∀ V x, QuotientGroup.mk' V.toSubgroup (f x) = t V x := by
  have hc (V W : OpenNormalSubgroup P) (hl : V.toSubgroup ≤ W.toSubgroup) (x : X) (d : P) (hd : QuotientGroup.mk' V.toSubgroup d = t V x) :
      QuotientGroup.mk' W.toSubgroup d = t W x := by
    let m := QuotientGroup.map V.toSubgroup W.toSubgroup (MonoidHom.id P) hl
    have := locallyConstant_hom_ext_of_dense_closure hS (m.comp (t V)) (t W) ((ht V).comp m) (ht W) fun a ha => by
      obtain ⟨y, hy⟩ := h a ha
      rw [MonoidHom.comp_apply, hy, hy]; rfl
    rw [← this, MonoidHom.comp_apply, ← hd]; rfl
  have : Nonempty (OpenNormalSubgroup P) := ⟨⟨⊤, inferInstanceAs (⊤ : Subgroup P).Normal⟩⟩
  have he (x : X) : ∃ d, ∀ V, QuotientGroup.mk' V.toSubgroup d = t V x := by
    obtain ⟨d, hd⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun V : OpenNormalSubgroup P => {d | QuotientGroup.mk' V.toSubgroup d = t V x})
      (fun V W => ⟨V ⊓ W, hc _ _ inf_le_left x, hc _ _ inf_le_right x⟩) (fun V => QuotientGroup.mk'_surjective _ _)
      (fun V => ((isLocallyConstant_quotient_mk_openNormalSubgroup V).isClosed_fiber _).isCompact) (fun V => (isLocallyConstant_quotient_mk_openNormalSubgroup V).isClosed_fiber _)
    exact ⟨d, Set.mem_iInter.1 hd⟩
  choose f hf using he
  refine ⟨⟨⟨⟨f, eq_of_forall_openNormal_quotient_eq fun V => by rw [hf, map_one, map_one]⟩, fun a b => eq_of_forall_openNormal_quotient_eq fun V => by simp only [map_mul, hf]⟩, ?_⟩, fun V x => hf x V⟩
  change Continuous f
  refine continuous_iff_continuousAt.2 fun x O hO => ?_
  obtain ⟨V, hV⟩ := exists_openNormalSubgroup_coset_subset_nhds hO
  rw [Filter.mem_map]
  filter_upwards [(ht V).eventually_eq x] with y hy
  exact hV _ (by rw [hf, hf, hy])
theorem Pp_of_pow_prime_pow_mem_nhds (h : ∀ (x : P) (O : Set P), O ∈ nhds (1 : P) → ∃ k, x ^ p ^ k ∈ O) : IsProPGroup₃ p P := by
  intro U
  obtain ⟨V, hV⟩ := exists_openNormalSubgroup_coset_subset_nhds (U.isOpen.mem_nhds U.one_mem)
  have := finite_quotient_openNormalSubgroup V
  have hp : IsPGroup p (P ⧸ V.toSubgroup) := by
    intro g
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    obtain ⟨k, hk⟩ := h g _ (V.isOpen.mem_nhds V.toSubgroup.one_mem)
    exact ⟨k, by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hk⟩
  obtain ⟨n, hn⟩ := hp.exists_card_eq
  have := Subgroup.index_dvd_of_le (H := V.toSubgroup) (K := U.toSubgroup) fun y hy =>
    hV y (by rw [map_one]; exact ((QuotientGroup.eq_one_iff _).2 hy).symm)
  rw [Subgroup.index_eq_card V.toSubgroup, hn, Nat.dvd_prime_pow Fact.out] at this
  obtain ⟨e, -, he⟩ := this
  exact ⟨e, he⟩
theorem subgroup_eq_top_of_characters_zmod_trivial {D : Type} [Group D] [Finite D] (hD : IsPGroup p D) (K : Subgroup D)
    (h : ∀ l : D →* Multiplicative (ZMod p), (∀ x ∈ K, l x = 1) → l = 1) : K = ⊤ := by
  have hp : p.Prime := Fact.out
  by_contra hn
  obtain ⟨m, hm⟩ := (hD.to_subgroup K).exists_card_eq
  obtain ⟨e, he⟩ := hD.index K
  obtain _ | e := e
  · exact hn (Subgroup.index_eq_one.1 (by simpa using he))
  have hc : Nat.card D = p ^ (m + e) * p := by rw [← K.card_mul_index, hm, he]; ring
  obtain ⟨M, h1, h2⟩ := Sylow.exists_subgroup_card_pow_prime_le p (n := m) (m := m + e) ⟨p, hc⟩ K hm (by omega)
  have hi : M.index = p := by
    have := M.card_mul_index
    rw [h1, hc] at this
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) this
  have : M.Normal := Subgroup.normal_of_index_eq_minFac_card (by rw [hi, hc, ← pow_succ, hp.pow_minFac (by omega)])
  let ε : (D ⧸ M) ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq (p := p) hi (by simp)
  have h3 := h (ε.toMonoidHom.comp (QuotientGroup.mk' M)) fun x hx => by
    have : (x : D ⧸ M) = 1 := (QuotientGroup.eq_one_iff _).2 (h2 hx)
    simp [this]
  have : M = ⊤ := eq_top_iff.2 fun x _ => by
    have := DFunLike.congr_fun h3 x
    simpa using this
  rw [this, Subgroup.index_top] at hi
  exact hp.one_lt.ne hi
variable {g n : ℕ}
theorem locallyConstant_hom_generator_values_injective (D : Type) [Group D] {a b : Fin g → P} {c : Fin n → P} (hd : Dense (Subgroup.closure (Set.range a ∪ Set.range b ∪ Set.range c) : Set P)) :
    Function.Injective fun t : {t : P →* D // IsLocallyConstant t} => ((fun i => t.1 (a i), fun i => t.1 (b i), fun i => t.1 (c i)) : (Fin g → D) × (Fin g → D) × (Fin n → D)) := by
  intro t s h
  simp only [Prod.mk.injEq] at h
  refine Subtype.ext (locallyConstant_hom_ext_of_dense_closure hd _ _ t.2 s.2 ?_)
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  exacts [congrFun h.1 i, congrFun h.2.1 i, congrFun h.2.2 i]
theorem exists_iterate_quotient_eq_of_surjective (S : ProPSurfaceGroup p g n P) (σ : P →* P) (hσ : Continuous σ) (hs : Function.Surjective σ) (V : OpenNormalSubgroup P) :
    ∃ r, 0 < r ∧ ∀ x, QuotientGroup.mk' V.toSubgroup (σ^[r] x) = QuotientGroup.mk' V.toSubgroup x := by
  have := finite_quotient_openNormalSubgroup V
  have := Finite.of_injective _ (locallyConstant_hom_generator_values_injective (P ⧸ V.toSubgroup) S.dense)
  let Φ : {t : P →* P ⧸ V.toSubgroup // IsLocallyConstant t} → {t : P →* P ⧸ V.toSubgroup // IsLocallyConstant t} :=
    fun t => ⟨t.1.comp σ, t.2.comp_continuous hσ⟩
  have hΦ : Function.Injective Φ := fun t s h => Subtype.ext ((MonoidHom.cancel_right hs).1 (congrArg Subtype.val h))
  have hi (r : ℕ) : ∀ t x, (Φ^[r] t).1 x = t.1 (σ^[r] x) := by
    induction r with
    | zero => intros; rfl
    | succ r ih => intro t x; rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply']; rfl
  obtain ⟨r, h0, hr⟩ := hΦ.mem_periodicPts ⟨_, isLocallyConstant_quotient_mk_openNormalSubgroup V⟩
  exact ⟨r, h0, fun x => (hi r ⟨_, isLocallyConstant_quotient_mk_openNormalSubgroup V⟩ x).symm.trans (by rw [hr.eq])⟩
end
theorem liftingFiniteQuotients_DN_holds : SurfaceGeneratorsDense₂ := fun _ _ _ _ _ _ _ _ S => S.dense
theorem surfaceUniversalProperty_holds : SurfaceUniversalProperty := by
  intro p _ g n F _ _ _ S D _ _ _ hD u v w h
  refine existsUnique_of_exists_of_unique ?_ ?_
  · have H (V : OpenNormalSubgroup D) := haveI := finite_quotient_openNormalSubgroup V
      (S.univ _ (isPGroup_quotient_of_Pp hD V) _ _ _ (by rw [← map_rel u v w (QuotientGroup.mk' V.toSubgroup), h, map_one])).exists
    choose t h0 h1 h2 h3 using H
    obtain ⟨f, hf⟩ := exists_lift_of_maps_to_finite_quotients S.dense t h0 (by
      rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      exacts [⟨_, fun V => h1 V i⟩, ⟨_, fun V => h2 V i⟩, ⟨_, fun V => h3 V i⟩])
    exact ⟨f, fun i => eq_of_forall_openNormal_quotient_eq fun V => by rw [hf, h1], fun i => eq_of_forall_openNormal_quotient_eq fun V => by rw [hf, h2], fun i => eq_of_forall_openNormal_quotient_eq fun V => by rw [hf, h3]⟩
  · rintro t s ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩
    have := continuous_hom_ext_of_topological_generators S.dense t.toMonoidHom s.toMonoidHom t.continuous_toFun s.continuous_toFun (by
      rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      exacts [(h1 i).trans (k1 i).symm, (h2 i).trans (k2 i).symm, (h3 i).trans (k3 i).symm])
    ext x
    exact DFunLike.congr_fun this x
theorem padicPowersInProPGroups_holds : PadicPowersInProPGroups := by
  intro p _
  have hf : Pf (Multiplicative ℤ_[p]) :=
    have : CompactSpace (Multiplicative ℤ_[p]) := inferInstanceAs (CompactSpace ℤ_[p])
    have : TotallyDisconnectedSpace (Multiplicative ℤ_[p]) := inferInstanceAs (TotallyDisconnectedSpace ℤ_[p])
    {}
  refine ⟨hf, Pp_of_pow_prime_pow_mem_nhds fun x O hO => ?_, fun P _ _ _ hP x => existsUnique_of_exists_of_unique ?_ ?_⟩
  · have h1 : Filter.Tendsto (fun k : ℕ => (p : ℤ_[p]) ^ k * toAdd x) Filter.atTop (nhds (0 * toAdd x)) :=
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
        rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))).mul_const _
    rw [zero_mul] at h1
    obtain ⟨k, hk⟩ := (((continuous_ofAdd.tendsto _).comp h1).eventually hO).exists
    refine ⟨k, ?_⟩
    have : x ^ p ^ k = ofAdd ((p : ℤ_[p]) ^ k * toAdd x) := toAdd.injective (by simp)
    rw [this]; exact hk
  · have hd : Dense (Subgroup.closure {ofAdd (1 : ℤ_[p])} : Set (Multiplicative ℤ_[p])) := by
      refine Dense.mono (s₁ := Set.range fun n : ℕ => ofAdd (n : ℤ_[p])) ?_ (PadicInt.denseRange_natCast (p := p))
      rintro _ ⟨n, rfl⟩
      have : ofAdd (n : ℤ_[p]) = ofAdd (1 : ℤ_[p]) ^ n := by rw [← ofAdd_nsmul]; simp
      have h2 := (Subgroup.closure {ofAdd (1 : ℤ_[p])}).pow_mem (Subgroup.subset_closure (Set.mem_singleton _)) n
      rwa [← this] at h2
    have H (V : OpenNormalSubgroup P) : ∃ t : Multiplicative ℤ_[p] →* P ⧸ V.toSubgroup, IsLocallyConstant t ∧ t (ofAdd 1) = QuotientGroup.mk' V.toSubgroup x := by
      have : DiscreteTopology (P ⧸ V.toSubgroup) := QuotientGroup.discreteTopology V.isOpen
      obtain ⟨k, hk⟩ := isPGroup_quotient_of_Pp hP V (QuotientGroup.mk' V.toSubgroup x)
      obtain ⟨c, hc⟩ := exists_padicHom_apply_one_of_pow_prime_pow_eq_one _ k hk
      exact ⟨c.toMonoidHom, (IsLocallyConstant.iff_continuous _).2 c.continuous_toFun, hc⟩
    choose t h0 h1 using H
    obtain ⟨f, hf⟩ := exists_lift_of_maps_to_finite_quotients hd t h0 (by rintro _ rfl; exact ⟨x, h1⟩)
    exact ⟨f, eq_of_forall_openNormal_quotient_eq fun V => by rw [hf, h1]⟩
  · intro t s h1 h2
    have := continuous_hom_padicInt_ext_one t.toMonoidHom s.toMonoidHom t.continuous_toFun s.continuous_toFun (h1.trans h2.symm)
    ext y
    exact DFunLike.congr_fun this y
theorem finite_quotients_auxiliary_lemma_holds : FT := by
  intro p _ P _ _ _ hP H
  refine ⟨fun h x => mem_closure_iff_nhds.2 fun O hO => ?_, fun hH => ?_⟩
  · obtain ⟨V, hV⟩ := exists_openNormalSubgroup_coset_subset_nhds hO
    have := finite_quotient_openNormalSubgroup V
    have := subgroup_eq_top_of_characters_zmod_trivial (isPGroup_quotient_of_Pp hP V) (H.map (QuotientGroup.mk' V.toSubgroup)) fun l hl =>
      (MonoidHom.cancel_right (QuotientGroup.mk'_surjective _)).1
        (h (l.comp (QuotientGroup.mk' V.toSubgroup)) ((isLocallyConstant_quotient_mk_openNormalSubgroup V).comp l) fun y hy => hl _ ⟨y, hy, rfl⟩)
    obtain ⟨y, hy, e⟩ := this.ge (Subgroup.mem_top (QuotientGroup.mk' V.toSubgroup x))
    exact ⟨y, hV y e.symm, hy⟩
  · have hf : Pf H :=
      have : CompactSpace H := isCompact_iff_compactSpace.1 hH.isCompact
      {}
    refine ⟨hf, Pp_of_pow_prime_pow_mem_nhds fun x O hO => ?_⟩
    obtain ⟨W, hW, h2⟩ := (mem_nhds_subtype _ _ _).1 hO
    obtain ⟨V, hV⟩ := exists_openNormalSubgroup_coset_subset_nhds hW
    obtain ⟨k, hk⟩ := isPGroup_quotient_of_Pp hP V (QuotientGroup.mk' V.toSubgroup x)
    exact ⟨k, h2 (hV _ ((map_one _).trans (hk.symm.trans (map_pow _ _ _).symm)))⟩
theorem surfaceGroupHopfian_holds : SurfaceGroupHopfian := by
  intro p _ g n F _ _ _ S σ hs
  have hi : Function.Injective σ := fun x y h => eq_of_forall_openNormal_quotient_eq fun V => by
    obtain ⟨r, h0, hr⟩ := exists_iterate_quotient_eq_of_surjective S σ.toMonoidHom σ.continuous_toFun hs V
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    rw [← hr x, ← hr y, Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact congrArg (fun z => QuotientGroup.mk' V.toSubgroup (σ.toMonoidHom^[r] z)) h
  let e := MulEquiv.ofBijective σ.toMonoidHom ⟨hi, hs⟩
  let k := Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) σ.continuous_toFun
  exact ⟨⟨e, k.continuous_toFun, k.continuous_invFun⟩, fun _ => rfl⟩
theorem changeOfSurfaceGenerators_holds : ChangeOfSurfaceGenerators := by
  intro p _ g n F _ _ _ S a b c h hd
  refine ⟨⟨a, b, c, S.pro, h, fun D _ _ hD u v w hr => existsUnique_of_exists_of_unique ?_ ?_⟩, rfl, rfl, rfl⟩
  · let ev (a b : Fin g → F) (c : Fin n → F) (h : rel a b c = 1) (t : {t : F →* D // IsLocallyConstant t}) :
        {z : (Fin g → D) × (Fin g → D) × (Fin n → D) // rel z.1 z.2.1 z.2.2 = 1} :=
      ⟨(fun i => t.1 (a i), fun i => t.1 (b i), fun i => t.1 (c i)), (map_rel a b c t.1).symm.trans (by rw [h, map_one])⟩
    have := Finite.of_injective _ (locallyConstant_hom_generator_values_injective D hd)
    have h1 : Function.Bijective (ev _ _ _ S.one) := ⟨fun t s e => locallyConstant_hom_generator_values_injective D S.dense (congrArg Subtype.val e), fun z => by
      obtain ⟨t, k0, k1, k2, k3⟩ := (S.univ D hD _ _ _ z.2).exists
      exact ⟨⟨t, k0⟩, Subtype.ext (Prod.ext (funext k1) (Prod.ext (funext k2) (funext k3)))⟩⟩
    have h2 : Function.Injective (ev _ _ _ h) := fun t s e => locallyConstant_hom_generator_values_injective D hd (congrArg Subtype.val e)
    obtain ⟨t, ht⟩ := (Finite.injective_iff_surjective_of_equiv (Equiv.ofBijective _ h1)).1 h2 ⟨(u, v, w), hr⟩
    have ht := congrArg Subtype.val ht
    exact ⟨t.1, t.2, congrFun (congrArg (·.1) ht), congrFun (congrArg (·.2.1) ht), congrFun (congrArg (·.2.2) ht)⟩
  · rintro t s ⟨h0, h1, h2, h3⟩ ⟨k0, k1, k2, k3⟩
    refine locallyConstant_hom_ext_of_dense_closure hd t s h0 k0 ?_
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    exacts [(h1 i).trans (k1 i).symm, (h2 i).trans (k2 i).symm, (h3 i).trans (k3 i).symm]
theorem automorphismsPeriodicAtEachLevel_holds : AutomorphismsPeriodicAtEachLevel := by
  intro p _ g n F _ _ _ S σ R φ hφ
  have h1 : ∀ᶠ v in nhds (1 : F), ∀ t ∈ (Set.univ : Set F), φ (t * v) = φ t :=
    isCompact_univ.eventually_forall_of_forall_eventually fun t _ => by
      filter_upwards [(hφ.comp_continuous (f := fun z : F × F => z.2 * z.1) (by fun_prop)).eventually_eq (1, t),
        (hφ.comp_continuous (f := fun z : F × F => z.2) (by fun_prop)).eventually_eq (1, t)] with z k1 k2
      simp only [Function.comp_apply, mul_one] at k1 k2
      rw [k1, k2]
  obtain ⟨V, hV⟩ := exists_openNormalSubgroup_coset_subset_nhds h1
  obtain ⟨r, h0, hr⟩ := exists_iterate_quotient_eq_of_surjective S σ.toMulEquiv.toMonoidHom σ.continuous_toFun σ.surjective V
  refine ⟨r, h0, fun t => ?_⟩
  have h2 : QuotientGroup.mk' V.toSubgroup (σ^[r] t) = _ := hr t
  have := hV (t⁻¹ * σ^[r] t) (by rw [map_mul, h2, ← map_mul, inv_mul_cancel]) t trivial
  rwa [mul_inv_cancel_left] at this
theorem surfaceGroupBasicProperties_holds : SurfaceGroupBasicProperties := ⟨liftingFiniteQuotients_DN_holds, surfaceUniversalProperty_holds, padicPowersInProPGroups_holds, finite_quotients_auxiliary_lemma_holds, surfaceGroupHopfian_holds, changeOfSurfaceGenerators_holds, automorphismsPeriodicAtEachLevel_holds⟩
end ProPGrothendieck.CuspidalExtension
