import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture

noncomputable section
namespace ProPGrothendieck
open IntermediateField
section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {L M M1 M2 : IntermediateField K Ω}

theorem hs_mem (s : Ω ≃ₐ[M] Ω) : s ∈ Ge M ↔ ∀ x, IsAlgebraic K x → s x = x := mem_fixingSubgroup_iff _

def hsC (a : Ω ≃ₐ[K] Ω) (h : ∀ z ∈ M1, a z ∈ M2) : (Ω ≃ₐ[M2] Ω) →* (Ω ≃ₐ[M1] Ω) :=
  MonoidHom.mk' (fun t => AlgEquiv.ofRingEquiv (f := (a.toRingEquiv.trans t.toRingEquiv).trans a.symm.toRingEquiv) fun z =>
    a.symm_apply_eq.2 (t.commutes ⟨a z, h z z.2⟩)) fun s t => AlgEquiv.ext fun x =>
      show a.symm (s (t (a x))) = a.symm (s (a (a.symm (t (a x))))) by rw [a.apply_symm_apply]

theorem hsC_ap (a : Ω ≃ₐ[K] Ω) (h : ∀ z ∈ M1, a z ∈ M2) (t : Ω ≃ₐ[M2] Ω) (x : Ω) : hsC a h t x = a.symm (t (a x)) := rfl

def hsU (s : Ω ≃ₐ[L] Ω) (h : ∀ z ∈ M, s z = z) : Ω ≃ₐ[M] Ω := AlgEquiv.ofRingEquiv (f := s.toRingEquiv) fun z => h z z.2

theorem hs_fin {U : Set (Ω ≃ₐ[L] Ω)} (hU : U ∈ nhds 1) : ∃ B : Finset Ω, ∀ s : Ω ≃ₐ[L] Ω, (∀ x ∈ B, s x = x) → s ∈ U := by
  classical
  obtain ⟨F, hF, h⟩ := (krullTopology_mem_nhds_one_iff L Ω U).1 hU
  obtain ⟨B, hB⟩ := Module.Finite.fg_top (R := L) (M := F)
  refine ⟨B.image Subtype.val, fun s hs => h ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_)⟩
  exact LinearMap.eqOn_span' (s := (B : Set F)) (f := s.toLinearMap.comp F.val.toLinearMap) (g := F.val.toLinearMap)
    (fun y hy => hs _ (Finset.mem_image_of_mem _ hy)) (show (⟨x, hx⟩ : F) ∈ _ from hB.ge trivial)

theorem isOpen_fixing_finset [Algebra.IsAlgebraic L Ω] (B : Finset Ω) : IsOpen {s : Ω ≃ₐ[L] Ω | ∀ x ∈ B, s x = x} := by
  simp only [Set.ofPred_forall]
  exact isOpen_biInter_finset fun z _ => stabilizer_isOpen_of_isIntegral (K := L) z

theorem hsC_cont [Algebra.IsAlgebraic M2 Ω] (a : Ω ≃ₐ[K] Ω) (h : ∀ z ∈ M1, a z ∈ M2) : Continuous (hsC a h) := by
  classical
  refine continuous_of_continuousAt_one _ fun U hU => ?_
  rw [map_one] at hU
  obtain ⟨B, hB⟩ := hs_fin hU
  refine Filter.mem_map.2 (Filter.mem_of_superset ((isOpen_fixing_finset (B.image a)).mem_nhds fun _ _ => rfl) fun t ht => hB _ fun x hx => ?_)
  rw [hsC_ap, ht _ (Finset.mem_image_of_mem _ hx), a.symm_apply_apply]

variable (M) in
def hsN (C : Set (ValuationSubring L)) (P : Set ℕ) (h : L ≤ M) (t : Ω ≃ₐ[L] Ω) : Prop :=
  ∃ n ∈ NuS M {W | W.comap (inclusion h : L →+* M) ∈ C} P, ∀ x, t x = n.1 x

theorem hsN_conj_of_maps_to [Algebra.IsAlgebraic M2 Ω] {C : Set (ValuationSubring L)} {P : Set ℕ} (h1 : L ≤ M1) (h2 : L ≤ M2) (a : Ω ≃ₐ[L] Ω)
    (h : ∀ z ∈ M1, a z ∈ M2) {t : Ω ≃ₐ[L] Ω} (ht : hsN M2 C P h2 t) : hsN M1 C P h1 (a⁻¹ * t * a) := by
  obtain ⟨n, hn, e⟩ := ht
  let c : Ge M2 →* Ge M1 := ((hsC (a.restrictScalars K) h).comp (Ge M2).subtype).codRestrict _ fun u =>
    (hs_mem _).2 fun x hx => a.symm_apply_eq.2 ((hs_mem _).1 u.2 _ (hx.algHom (a.restrictScalars K).toAlgHom))
  have hc : Continuous c := ((hsC_cont _ h).comp continuous_subtype_val).subtype_mk _
  refine ⟨c n, Subgroup.mem_sInf.2 fun U ⟨u1, u2, u3, u4⟩ => Subgroup.mem_sInf.1 hn (U.comap c)
    ⟨u1.comap c, u2.preimage hc, fun q hq hd => u3 q hq (hd.trans ?_), fun V v1 v2 s hs =>
      u4 (V.comap (a : Ω →+* Ω)) ⟨fun e => v1.1 (eq_top_iff.2 fun x _ => ?_),
        fun x hx => v1.2 _ (hx.algHom (a.restrictScalars K).toAlgHom)⟩ (fun hm => v2 ?_) _ fun x hx => ?_⟩,
    fun x => congrArg a.symm (e _)⟩
  · rw [Subgroup.index_comap]
    exact Subgroup.relIndex_dvd_index_of_normal _ _
  · have : a (a.symm x) ∈ V := e.ge (ValuationSubring.mem_top (a.symm x))
    rwa [a.apply_symm_apply] at this
  · rw [Set.mem_ofPred_eq] at hm ⊢
    refine Set.mem_of_eq_of_mem (SetLike.ext fun z => ?_) hm
    show (z : Ω) ∈ V ↔ a (z : Ω) ∈ V
    rw [show a (z : Ω) = z from a.commutes z]
  · have h3 := hs (a x) hx
    have h4 : s.1 (a x) - a x = a ((c s).1 x - x) := by
      rw [map_sub]
      exact congrArg (· - a x) (a.apply_symm_apply _).symm
    rw [h4] at h3
    generalize (c s).1 x - x = y at h3
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at h3 ⊢
    simpa using h3
end

theorem hs_map {G E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] (f : G →* E) (hf : Continuous f) (ho : IsOpen (f.range : Set E))
    (H : Subgroup G) (hH : IsOpen (H : Set G)) : IsOpen (H.map f : Set E) := by
  have := Subgroup.quotient_finite_of_isOpen _ ho
  have := Subgroup.quotient_finite_of_isOpen _ (Subgroup.isOpen_mono (le_sup_left : H ≤ H ⊔ f.ker) hH)
  have : (H.map f).FiniteIndex := ⟨by
    rw [Subgroup.index_map]
    exact mul_ne_zero Subgroup.index_ne_zero_of_finite Subgroup.index_ne_zero_of_finite⟩
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ (hf.isClosedMap _ (H.isClosed_of_isOpen hH))

theorem hs_via {G G' E E1 : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G'] [CompactSpace G'] [Group E]
    [TopologicalSpace E] [T2Space E] [Group E1] [TopologicalSpace E1] (f : G →* E) (J : G' →* E) (m : G' →* E1) (hf : Continuous f)
    (hJ : Continuous J) (hm : Continuous m) (hr : ∀ s, f s ∈ J.range) (hk : J.ker ≤ m.ker) :
    ∃ g : G →* E1, Continuous g ∧ ∀ s t, f s = J t → g s = m t := by
  let q : J.range →* E1 := J.rangeRestrict.liftOfSurjective J.rangeRestrict_surjective ⟨m, by rwa [MonoidHom.ker_rangeRestrict]⟩
  have hq : ∀ t, q (J.rangeRestrict t) = m t := fun t => J.rangeRestrict.liftOfRightInverse_comp_apply _ _ _ t
  have h1 : Continuous J.rangeRestrict := hJ.subtype_mk _
  have h2 : Continuous q := (h1.isClosedMap.isQuotientMap h1 J.rangeRestrict_surjective).continuous_iff.2
    ((funext hq : q ∘ J.rangeRestrict = m).symm ▸ hm)
  exact ⟨q.comp (f.codRestrict _ hr), h2.comp (hf.subtype_mk _), fun s t e => (congrArg q (Subtype.ext e)).trans (hq t)⟩
end ProPGrothendieck
end
noncomputable section
namespace ProPGrothendieck
open IntermediateField
theorem hs_gal {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω)
    [Algebra.IsAlgebraic L Ω] : IsGalois L Ω := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have : IsAlgClosure L Ω := ⟨inferInstance, inferInstance⟩
  infer_instance
theorem hs_alg {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {L M : IntermediateField K Ω} [Algebra.IsAlgebraic L Ω] (h : L ≤ M) :
    Algebra.IsAlgebraic M Ω :=
  ⟨fun x => (Algebra.IsAlgebraic.isAlgebraic (R := L) x).tower_top_of_subalgebra_le (A := L.toSubalgebra) (B := M.toSubalgebra) h⟩
theorem hs_tr {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) [Algebra.IsAlgebraic L Ω] :
    Algebra.trdeg K L = Algebra.trdeg K Ω := by
  rw [← trdeg_add_eq K L (A := Ω), trdeg_eq_zero (R := L), add_zero]
theorem hs_fix {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω} (s : Ω ≃ₐ[L] Ω) {S : Set Ω}
    (h : ∀ x ∈ S, s x = x) : ∀ z ∈ adjoin K S, s z = z := fun z hz => by
  induction hz using adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap c => exact (s.restrictScalars K).commutes c
  | add x y _ _ a b => rw [map_add, a, b]
  | inv x _ a => rw [map_inv₀, a]
  | mul x y _ _ a b => rw [map_mul, a, b]
variable {p : ℕ} [Fact p.Prime] {P : Set ℕ} {K Ω Ω' E : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
  [Field Ω'] [Algebra K Ω'] [IsAlgClosed Ω'] {L : IntermediateField K Ω} [Algebra.IsAlgebraic L Ω] {L' : IntermediateField K Ω'}
  [Algebra.IsAlgebraic L' Ω'] {C' : Set (ValuationSubring L')} {A : Finset Ω} {e : algebraicClosure K Ω' ≃ₐ[K] algebraicClosure K Ω}
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] {φ : (Ω ≃ₐ[L] Ω) →* E} {j : (Ω' ≃ₐ[L'] Ω') →* E}

variable (p C' e φ j) in
def hsG (M' : IntermediateField K Ω') (h : L' ≤ M') (B : Finset Ω) (θ : Ω' →ₐ[K] Ω) : Prop :=
  (∀ x : algebraicClosure K Ω', θ x = e x) ∧ ∀ s : Ω ≃ₐ[L] Ω, (∀ x ∈ B, s x = x) → (∀ z ∈ M', s (θ z) = θ z) ∧
    ∀ t t', φ s = j t → (∀ x, θ (t' x) = s (θ x)) → hsN M' C' {p} h (t'⁻¹ * t)

variable (p P C' A e φ j) in
structure hsD : Prop where
  p2 : p ≠ 2
  pP : p ∈ P
  sp : IsSubPadic p K
  hA : L = adjoin K A
  fg : L'.FG
  tr : Algebra.trdeg K L' = 1
  fin : C'.Finite
  jc : Continuous j
  js : Function.Surjective j
  jk : j.ker = (NuS L' C' P).map (Ge L').subtype
  ab : ∃ x y : Ge L', x * y * x⁻¹ * y⁻¹ ∉ NuS L' C' {p}
  fc : Continuous φ
  fo : IsOpen (φ.range : Set E)
  un : ∀ V : ValuationSubring Ω, (∀ c, algebraMap K Ω c ∈ V) → (A : Set Ω) ⊆ V → ∀ s : Ω ≃ₐ[L] Ω, (∀ x ∈ V, V.valuation (s x - x) < 1) → φ s = 1
  ov : ∀ s t, φ s = j t → ∀ x y : algebraicClosure K Ω', (y : Ω') = t x → (e y : Ω) = s (e x)

theorem hs_ker (kl : ProSigmaHomLevels) (H : hsD p P C' A e φ j) {M' : IntermediateField K Ω'} (h : L' ≤ M') (hf : M'.FG)
    (hk : ∀ u ∈ j.ker, ∀ x ∈ M', u x = x) {u : Ω' ≃ₐ[L'] Ω'} (hu : u ∈ j.ker) : hsN M' C' {p} h u := by
  have h0 := hk u hu
  rw [H.jk] at hu hk
  obtain ⟨s, hs, rfl⟩ := hu
  exact ⟨⟨hsU s.1 h0, (hs_mem _).2 ((hs_mem s.1).1 s.2)⟩, ((kl p P K Ω' L' M' h C' _ H.fg hf H.tr H.fin rfl).2.2.2.1 _ s fun _ => rfl).2
    H.pP (fun v hv => hk _ ⟨v, hv, rfl⟩) hs, fun _ => rfl⟩

theorem hs_lev (hn : HomConjectureSinglePrime) (kl : ProSigmaHomLevels) (H : hsD p P C' A e φ j) {M' : IntermediateField K Ω'} (h : L' ≤ M') (hf : M'.FG)
    (hk : ∀ u ∈ j.ker, ∀ x ∈ M', u x = x) (B0 : Finset Ω) : ∃ B, B0 ⊆ B ∧ (∃ θ, hsG p C' e φ j M' h B θ) ∧
      ∀ θ θ', hsG p C' e φ j M' h B θ → hsG p C' e φ j M' h B θ' → ∀ z ∈ M', θ z = θ' z := by
  classical
  have := hs_gal L
  have := hs_gal L'
  have := hs_alg h
  have := hs_gal M'
  have : CompactSpace E := ⟨by rw [← H.js.range_eq]; exact isCompact_range H.jc⟩
  let i' := hsC (M1 := L') (M2 := M') 1 h
  have o1 : IsOpen (i'.range : Set (Ω' ≃ₐ[L'] Ω')) := by
    obtain ⟨S, rfl⟩ := hf
    exact i'.range.isOpen_of_mem_nhds (Filter.mem_of_superset ((isOpen_fixing_finset S).mem_nhds (x := 1) fun _ _ => rfl)
      fun t ht => ⟨hsU t (hs_fix t ht), rfl⟩)
  obtain ⟨B1, hB1⟩ := hs_fin (((hs_map j H.jc (by rw [MonoidHom.range_eq_top.2 H.js]; exact isOpen_univ) _ o1).preimage
    H.fc).mem_nhds (x := 1) (by rw [Set.mem_preimage, map_one]; exact one_mem _))
  refine ⟨B0 ∪ B1, Finset.subset_union_left, ?_⟩
  let M := adjoin K ((A ∪ (B0 ∪ B1) : Finset Ω) : Set Ω)
  have hL : L ≤ M := H.hA.le.trans (adjoin.mono _ _ _ (Finset.coe_subset.2 Finset.subset_union_left))
  have hB : ∀ x ∈ B0 ∪ B1, x ∈ M := fun x hx => subset_adjoin _ _ (Finset.mem_coe.2 (Finset.mem_union_right _ hx))
  have hM : ∀ s : Ω ≃ₐ[L] Ω, (∀ x ∈ B0 ∪ B1, s x = x) → ∀ z ∈ M, s z = z := fun s hs => hs_fix s fun x hx =>
    (Finset.mem_union.1 hx).elim (fun a => s.commutes ⟨x, H.hA.ge (subset_adjoin _ _ a)⟩) (hs x)
  have := hs_alg hL
  have := hs_gal M
  let i := hsC (M1 := L) (M2 := M) 1 hL
  have hi : ∀ s, ∀ x ∈ B0 ∪ B1, i s x = x := fun s x hx => s.commutes ⟨x, hB x hx⟩
  have hr : ∀ s, ∃ t, j (i' t) = φ (i s) := fun s => by
    obtain ⟨_, ⟨t, rfl⟩, e1⟩ := hB1 (i s) fun x hx => hi s x (Finset.mem_union_right _ hx)
    exact ⟨t, e1⟩
  have tr' : Algebra.trdeg K M' = 1 := by rw [hs_tr, ← hs_tr L', H.tr]
  obtain ⟨k1, -, -, -, k5⟩ := kl p P K Ω' L' M' h C' _ H.fg hf H.tr H.fin rfl
  obtain ⟨-, k2, k3, -⟩ := kl p {p} K Ω' M' M' le_rfl _ _ hf hf tr' k1 rfl
  generalize hN : (NuS M' {W | W.comap (inclusion h : L' →+* M') ∈ C'} {p}).map (Ge M').subtype = N at k2 k3
  have hN' : ∀ t, t ∈ N ↔ hsN M' C' {p} h (i' t) := fun t => by
    rw [← hN]
    exact ⟨fun ⟨n, a, b⟩ => ⟨n, a, fun x => b ▸ rfl⟩, fun ⟨n, a, b⟩ => ⟨n, a, AlgEquiv.ext fun x => (b x).symm⟩⟩
  obtain ⟨g, g1, g2⟩ := hs_via (φ.comp i) (j.comp i') (QuotientGroup.mk' N) (H.fc.comp (hsC_cont _ _)) (H.jc.comp (hsC_cont _ _))
    QuotientGroup.continuous_mk hr fun t ht => by
      rw [QuotientGroup.ker_mk']
      exact (hN' t).2 (hs_ker kl H h hf hk ht)
  have o2 : IsOpen (i.range : Set (Ω ≃ₐ[L] Ω)) := i.range.isOpen_of_mem_nhds
    (Filter.mem_of_superset ((isOpen_fixing_finset (B0 ∪ B1)).mem_nhds (x := 1) fun _ _ => rfl) fun t ht => ⟨hsU t (hM t ht), rfl⟩)
  have o3 : IsOpen (g.range : Set ((Ω' ≃ₐ[M'] Ω') ⧸ N)) := by
    refine Subgroup.isOpen_mono (H₁ := ((i.range.map φ).comap (j.comp i')).map (QuotientGroup.mk' N)) ?_
      (QuotientGroup.isOpenMap_coe _ ((hs_map φ H.fc H.fo _ o2).preimage (H.jc.comp (hsC_cont _ _))))
    rintro _ ⟨t, ⟨_, ⟨s, rfl⟩, e1⟩, rfl⟩
    exact ⟨s, g2 s t e1⟩
  obtain ⟨f, ⟨θ, t1, t2, t3⟩, hu⟩ := hn p {p} K Ω Ω' _ M M' _ (A ∪ (B0 ∪ B1)) e g (QuotientGroup.mk' N) H.p2 rfl H.sp rfl hf tr' k1
    QuotientGroup.continuous_mk (QuotientGroup.mk'_surjective N) ((QuotientGroup.ker_mk' N).trans hN.symm) (k5 H.sp H.ab) g1 o3
    (fun V v1 v2 s hs => (g2 s 1 ((H.un V v1 ((Finset.coe_subset.2 Finset.subset_union_left).trans v2) (i s) hs).trans
      (map_one _).symm)).trans (map_one _))
    fun s t e1 x y hy => by
      obtain ⟨t0, e0⟩ := hr s
      obtain ⟨n, -, b⟩ := (hN' _).1 (QuotientGroup.eq.1 ((g2 s t0 e0.symm).symm.trans e1))
      refine H.ov (i s) (i' t0) e0.symm x y (hy.trans ?_)
      exact t0.symm_apply_eq.1 ((b x).trans ((hs_mem _).1 n.2 _ (mem_algebraicClosure_iff.1 x.2)))
  have back : ∀ θ1, hsG p C' e φ j M' h (B0 ∪ B1) θ1 → ∀ z : M', θ1 z = f z := fun θ1 ⟨a, b⟩ z => by
    have m : ∀ z : M', θ1 z ∈ M := fun z => by
      obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := M) (θ1 z)).2 fun s => (b (i s) (hi s)).1 z z.2
      exact hy ▸ y.2
    rw [← hu ((θ1.comp M'.val).codRestrict M.toSubalgebra m) ⟨θ1, a, fun _ => rfl, fun s t e1 => ?_⟩]
    · rfl
    · obtain ⟨t0, e0⟩ := hr s
      rw [g2 s t0 e0.symm]
      refine QuotientGroup.eq.2 ((hN' _).2 ?_)
      rw [map_mul, map_inv]
      exact (b (i s) (hi s)).2 _ _ e0.symm e1
  refine ⟨⟨θ, t1, fun s hs => ?_⟩, fun θ1 θ2 a b z hz => (back θ1 a ⟨z, hz⟩).trans (back θ2 b ⟨z, hz⟩).symm⟩
  have a : ∀ z ∈ M', s (θ z) = θ z := fun z hz => hM s hs _ (t2 ⟨z, hz⟩ ▸ (f _).2)
  refine ⟨a, fun t t' e1 e2 => ?_⟩
  obtain ⟨t0, e0⟩ := hr (hsU s (hM s hs))
  have b : ∀ z ∈ M', t z = z := fun z hz => by
    have c := hk ((i' t0)⁻¹ * t) (by rw [MonoidHom.mem_ker, map_mul, map_inv, e0, ← e1]; exact inv_mul_cancel _) z hz
    exact (t0.symm_apply_eq.1 c).trans (t0.commutes ⟨z, hz⟩)
  have b' : ∀ z ∈ M', t' z = z := fun z hz => θ.toRingHom.injective ((e2 z).trans (a z hz))
  exact (hN' _).1 (QuotientGroup.eq.1 ((t3 (hsU s (hM s hs)) (hsU t' b') e2).trans (g2 _ (hsU t b) e1)))
end ProPGrothendieck
