import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.GaloisTowers.SubPadicClosure
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.GaloisTowers.GaloisActionOnCurveGroup

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Topology IntermediateField
variable {p : ℕ} [Fact p.Prime] {K Ω E : Type} [Field K] [Field Ω] [Algebra K Ω] [Group E]
theorem carriesHomTo_apply_eq_conj {F R : Type} [Field F] [Algebra F Ω] [Group R] {M : IntermediateField F Ω} {L : IntermediateField K Ω} {ψ : ProPGrothendieck.Ge M → ProPGrothendieck.Ge L} (e : ∀ u x, (ψ u).1 x = u.1 x) (φ : (Ω ≃ₐ[L] Ω) →* E)
    {f : ProPGrothendieck.Ge M → R} (s : Function.Surjective f) {i : R → E} (h : ∀ u, i (f u) = φ (ψ u).1) {κ : MulAut R} (a : Ω ≃ₐ[L] Ω) (c : CarriesHomTo a f (κ ∘ f)) (y : R) : i (κ y) = φ a * i y * (φ a)⁻¹ := by
  obtain ⟨u, hu⟩ := s (κ y)
  obtain ⟨v, v1, v2⟩ := c u
  rw [← hu, ← κ.injective (v2.trans hu), h, h, ← map_mul, eq_mul_inv_iff_mul_eq, ← map_mul]
  exact congrArg φ (AlgEquiv.ext fun z => (e u _).trans ((v1 z).trans (congrArg a (e v z).symm)))
theorem sc_tr (d : Algebra.trdeg K Ω = 1) (T : Finset Ω) [Algebra.IsAlgebraic (adjoin K (T : Set Ω)) Ω] : ∃ t ∈ T, Transcendental K t := by
  by_contra! o
  have := isAlgebraic_adjoin (K := K) (S := (T : Set Ω)) fun x m => (not_not.1 (o x m) : IsAlgebraic K x).isIntegral
  exact zero_ne_one (trdeg_eq_zero.symm.trans ((trdeg_eq_of_isAlgebraic_intermediateField (adjoin K (T : Set Ω))).symm.trans d))
theorem sc_em [IsAlgClosed K] : Nonempty (algebraicClosure K Ω →+* K) := ⟨(IsAlgClosed.lift (R := K) (M := K)).toRingHom⟩
theorem sc_same (s0c : S0c) {n : ℕ} [CharZero K] [IsAlgClosed Ω] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] (p2 : p ≠ 2) (gt : IsGaloisTowerOverSubPadic p n K) (d : Algebra.trdeg K Ω = 1) (T T' : Finset Ω)
    {L L' : IntermediateField K Ω} [Algebra.IsAlgebraic L Ω] [Algebra.IsAlgebraic L' Ω] (hL : L = adjoin K T) (hL' : L' = adjoin K T') {φ : (Ω ≃ₐ[L] Ω) →* E} {j : (Ω ≃ₐ[L'] Ω) →* E}
    (jc : Continuous j) (js : Function.Surjective j) (jn : ∀ u : ProPGrothendieck.Ge L', j u.1 = 1 ↔ u ∈ MaxProPUnramifiedKernel L' ∅ p) (nab : ∃ x y : (ProPGrothendieck.Ge L').map j, x * y ≠ y * x) (φc : Continuous φ) (φo : IsOpen (φ.range : Set E))
    (un : ∀ V : ValuationSubring Ω, (∀ c, algebraMap K Ω c ∈ V) → (T : Set Ω) ⊆ V → ∀ s : Ω ≃ₐ[L] Ω, (∀ x ∈ V, V.valuation (s x - x) < 1) → φ s = 1)
    (cmp : ∀ s t, φ s = j t → ∀ x, IsAlgebraic K x → s x = t x) (ix : ((ProPGrothendieck.Ge L').map j ⊔ Subgroup.centralizer ((ProPGrothendieck.Ge L').map j)).index = 0) :
    ∃! f : L' →ₐ[K] L, ∃ θ : Ω ≃ₐ[K] Ω, (∀ x, IsAlgebraic K x → θ x = x) ∧ (∀ z : L', θ z = f z) ∧ ∀ s t, (∀ x, θ (t x) = s (θ x)) → j t = φ s := by
  classical
  subst hL hL'
  obtain ⟨k, _, _, _, sp, sb⟩ := sc_tow n K gt
  have : CharZero k := (algebraMap k K).charZero
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  let _ : Algebra k Ω := ((algebraMap K Ω).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K Ω := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic k (algebraicClosure K Ω) := .trans k K _
  have : IsScalarTower k (algebraicClosure K Ω) Ω := .of_algebraMap_eq fun _ => rfl
  obtain ⟨ι⟩ := (inH.emb p (algebraicClosure K Ω) k sp).1
  have d0 : Algebra.trdeg k Ω = 1 := by rw [← trdeg_add_eq k K, trdeg_eq_zero, zero_add, d]
  have d1 : Algebra.trdeg (algebraicClosure K Ω) Ω = 1 := by rw [← d, ← trdeg_add_eq K (algebraicClosure K Ω), trdeg_eq_zero (R := K), zero_add]
  have al : ∀ x : Ω, IsAlgebraic k x ↔ IsAlgebraic (algebraicClosure K Ω) x := fun x => ⟨fun h => h.tower_top _, fun h => h.restrictScalars k⟩
  obtain ⟨t, t1, t2⟩ := sc_tr d T
  obtain ⟨t', t1', t2'⟩ := sc_tr d T'
  have cv := isCurve_adjoin_of_transcendental d1 T subset_rfl t1 (mt isAlgebraic_algebraicClosure_iff.1 t2)
  have cv' := isCurve_adjoin_of_transcendental d1 T' (Set.empty_subset _) t1' (mt isAlgebraic_algebraicClosure_iff.1 t2')
  have := cv.2.2.2.1
  have := cv'.2.2.2.1
  have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem d0 (adjoin k (T : Set Ω)) (subset_adjoin _ _ t1) fun o => t2 (o.tower_top K)).2
  have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem d0 (adjoin k (T' : Set Ω)) (subset_adjoin _ _ t1') fun o => t2' (o.tower_top K)).2
  have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem d0 (adjoin k (T ∪ T' : Set Ω)) (subset_adjoin _ _ (.inl t1)) fun o => t2 (o.tower_top K)).2
  have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem d (adjoin K (T ∪ T' : Set Ω)) (subset_adjoin _ _ (.inl t1)) t2).2
  have := isGalois_of_isAlgClosed_of_charZero (adjoin K (T : Set Ω))
  have := isGalois_of_isAlgClosed_of_charZero (adjoin K (T' : Set Ω))
  have := isGalois_of_isAlgClosed_of_charZero (adjoin k (T ∪ T' : Set Ω))
  obtain ⟨ψ, ψc, -, e, -⟩ := sc_two (K := algebraicClosure K Ω) (F := K) (T := T) p subset_rfl fun _ => isAlgebraic_algebraicClosure_iff.symm
  obtain ⟨ψ', ψc', -, e', nu⟩ := sc_two (K := algebraicClosure K Ω) (F := K) (T := T') p (Set.empty_subset _) fun _ => isAlgebraic_algebraicClosure_iff.symm
  obtain ⟨h, H, hh⟩ : ∃ h : _ →* (ProPGrothendieck.Ge _).map j, GaloisHomCondition p (scP _ ∅) h ∧ ∀ u, (h u).1 = j (ψ' u).1 := ⟨(hmH j).comp ψ'.toMonoidHom, ⟨cv', ((jc.comp continuous_subtype_val).comp ψc').subtype_mk _,
    (j.subgroupMap_surjective _).comp ψ'.surjective, Subgroup.ext fun u => by rw [nu, sc_p0, ← jn]; exact Subtype.ext_iff⟩, fun _ => rfl⟩
  have q : IsStableUnramifiedProPQuotient _ _ p h := ⟨H.2.1, H.2.2.1, H.2.2.2.ge, H.2.2.2 ▸ normal_map_Nu _ _ p⟩
  obtain ⟨_, _, hP⟩ := compact_totallyDisconnected_proP_of_qt _ q
  have mem : ∀ a b, (∀ x, IsAlgebraic K x → a x = b x) → φ a * (j b)⁻¹ ∈ (ProPGrothendieck.Ge _).map j := fun a b h => by
    obtain ⟨t, ht⟩ := js (φ a)
    refine ⟨t * b⁻¹, (hm_mem _).2 fun x m => ?_, by rw [map_mul, map_inv, ht]⟩
    rw [AlgEquiv.mul_apply, ← cmp a t ht.symm _ (isAlgebraic_algEquiv_apply₂ _ m), h _ (isAlgebraic_algEquiv_apply₂ _ m)]
    exact b.apply_symm_apply x
  obtain ⟨P, _, _, _, _, g, f, G, fc, fg⟩ : ∃ (P : Type) (_ : Group P) (_ : TopologicalSpace P) (_ : IsTopologicalGroup P) (_ : T2Space P) (g : _ →* P) (f : P →* (ProPGrothendieck.Ge _).map j),
      GaloisHomCondition p (scP _ T) g ∧ Continuous f ∧ ∀ u, ((f ∘ g) u).1 = φ (ψ u).1 := by
    let f : _ →* (ProPGrothendieck.Ge _).map j := (φ.comp ((Subgroup.subtype _).comp ψ.toMonoidHom)).codRestrict _ fun u => by simpa using mem (ψ u).1 1 ((hm_mem _).1 (ψ u).2)
    have fc : Continuous f := ((φc.comp continuous_subtype_val).comp ψc).subtype_mk _
    generalize hN : MaxProPUnramifiedKernel (adjoin (algebraicClosure K Ω) (T : Set Ω)) (scP _ T) p = N
    have : N.Normal := hN ▸ ⟨fun n a g => Subgroup.mem_sInf.2 fun U u => u.1.conj_mem _ (Subgroup.mem_sInf.1 a U u) g⟩
    have : IsClosed (SetLike.coe N) := by
      rw [← hN, MaxProPUnramifiedKernel, Subgroup.coe_sInf]
      exact isClosed_biInter fun U hU => U.isClosed_of_isOpen hU.2.1
    refine ⟨_, _, _, inferInstance, inferInstance, QuotientGroup.mk' N, QuotientGroup.lift N f fun u m => by_contra fun o => ?_, ⟨cv, QuotientGroup.continuous_mk, QuotientGroup.mk_surjective,
      (QuotientGroup.ker_mk' _).trans hN.symm⟩, (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 fc, fun _ => rfl⟩
    obtain ⟨U, _, a, ⟨c, i⟩, b⟩ := exists_open_normal_prime_pow_index_subset_of_quotient _ q {f u}ᶜ isOpen_compl_singleton (Ne.symm o)
    refine b (Subgroup.mem_sInf.1 (hN.ge m) (U.comap f) ⟨inferInstance, a.preimage fc, exists_eq_pow_of_dvd_prime_pow Fact.out (by rw [Subgroup.index_comap, ← i]; exact U.relIndex_dvd_index_of_normal _), fun V v l s w => ?_⟩) rfl
    rw [Subgroup.mem_comap, show f s = 1 from Subtype.ext (un V (fun c => v.2 _ (isAlgebraic_algebraicClosure_iff.2 (isAlgebraic_algebraMap c))) (not_not.1 (mt (comap_mem_poles_iff_not_subset (subset_adjoin _ _) v).2 l)) _ fun x m => (e s x).symm ▸ w x m)]
    exact one_mem _
  obtain ⟨x, y, na⟩ : ∃ a b, f (a * b) ≠ f (b * a) := by
    obtain ⟨hB, _⟩ := (curveProP_openSubgroups_holds p _ _ Ω _ _ h H.1 q).2.2 (sc_em.map ι.comp) H.2.2.2 nab
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, w⟩ := klC hP hB nab (U := f.range) (Subgroup.isOpen_mono (H₁ := φ.range.subgroupOf _) (by
      rintro ⟨_, t, m, rfl⟩ ⟨s, o⟩
      exact ⟨g (ψ.symm ⟨s, (hm_mem _).2 fun x a => (cmp s t o x a).trans ((hm_mem _).1 m x a)⟩), Subtype.ext ((fg _).trans (by rw [ψ.apply_symm_apply]; exact o))⟩) (φo.preimage continuous_subtype_val))
    exact ⟨a, b, by rwa [map_mul, map_mul]⟩
  obtain ⟨μ, μc, hμ⟩ := exists_galois_action_on_curve_group subset_rfl al G (adjoin k (T ∪ T' : Set Ω)) (Set.subset_union_left.trans (subset_adjoin _ _))
  obtain ⟨κ, κc, hκ⟩ := exists_galois_action_on_curve_group (Set.empty_subset _) al H (adjoin k (T ∪ T' : Set Ω)) (Set.subset_union_right.trans (subset_adjoin _ _))
  obtain ⟨r, -, hr⟩ := CuspidalExtension.exists_continuous_galois_restriction₂ (L := adjoin k (T ∪ T' : Set Ω)) (L' := adjoin K (T ∪ T' : Set Ω)) (.id Ω) fun x =>
    ⟨⟨x, (adjoin_le_iff (T := (adjoin K (T ∪ T' : Set Ω)).restrictScalars k)).2 (subset_adjoin K _) x.2⟩, rfl⟩
  obtain ⟨a, ac, ha⟩ := CuspidalExtension.exists_continuous_galois_restriction₂ (L := adjoin K (T : Set Ω)) (L' := adjoin K (T ∪ T' : Set Ω)) (.id Ω) fun x => ⟨⟨x, adjoin.mono _ _ _ Set.subset_union_left x.2⟩, rfl⟩
  obtain ⟨b, bc, hb⟩ := CuspidalExtension.exists_continuous_galois_restriction₂ (L := adjoin K (T' : Set Ω)) (L' := adjoin K (T ∪ T' : Set Ω)) (.id Ω) fun x => ⟨⟨x, adjoin.mono _ _ _ Set.subset_union_right x.2⟩, rfl⟩
  replace hr : ∀ s y, r s y = s y := hr
  replace ha : ∀ s y, a s y = s y := ha
  replace hb : ∀ s y, b s y = s y := hb
  have up : ∀ s : Ω ≃+* Ω, (∀ c, s (algebraMap K Ω c) = algebraMap K Ω c) → (∀ z ∈ (T ∪ T' : Set Ω), s z = z) → ∃ γ : Ω ≃ₐ[adjoin K (T ∪ T' : Set Ω)] Ω, ∀ z, γ z = s z := fun s u v =>
    ⟨.ofRingEquiv (f := s) fun z => ringHom_eq_on_adjoin (f := (s : Ω →+* Ω)) (g := .id Ω) u v z.1 z.2, fun _ => rfl⟩
  have c1 := fun γ => carriesHomTo_apply_eq_conj e φ G.2.2.1 (i := fun y => (f y).1) fg (a γ) ((funext fun z => (hr γ z).trans (ha γ z).symm : ⇑(r γ) = a γ) ▸ hμ (r γ))
  have c2 := fun γ => carriesHomTo_apply_eq_conj e' j H.2.2.1 (i := Subtype.val) hh (b γ) ((funext fun z => (hr γ z).trans (hb γ z).symm : ⇑(r γ) = b γ) ▸ hκ (r γ))
  rw [sc_p0] at H
  obtain ⟨θ, hθ⟩ := sc_bar (N := r.range) s0c p2 sp ι H G fc ⟨x, y, na⟩ ⟨μc, κc, sb Ω _ (algebraMap K Ω) (MulSemiringAction.toRingAut _ Ω)
    (fun z => (MulAction.stabilizer _ z).isClosed_of_isOpen (isOpen_stabilizer_algEquiv _ z)) (fun s c => s.commutes (algebraMap k _ c)) _ fun s => ⟨fun ⟨γ, o⟩ c => o ▸ (hr γ _).trans (γ.commutes (algebraMap K _ c)),
      fun o => (up s.toRingEquiv o fun z m => s.commutes ⟨z, subset_adjoin _ _ m⟩).imp fun γ w => AlgEquiv.ext fun z => (hr γ z).trans (w z)⟩, fun U => by
      obtain ⟨V, oV, hV⟩ := isOpen_induced_iff.1 U.isOpen
      obtain ⟨S, hS⟩ := (mem_nhds_one_galois_iff_exists_finset _).1 ((oV.preimage ((φc.comp ac).mul (jc.comp bc).inv)).mem_nhds (by simpa using hV.ge U.one_mem))
      obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2
        ((mem_nhds_one_galois_iff_exists_finset {s : Ω ≃ₐ[adjoin k (T ∪ T' : Set Ω)] Ω | ∀ z ∈ S, s z = z}).2 ⟨S, fun _ => id⟩))
      refine ⟨W.toOpenSubgroup, ?_⟩
      rintro _ ⟨γ, rfl⟩ m
      refine ⟨⟨_, mem (a γ) (b γ) fun z _ => (ha γ z).trans (hb γ z).symm⟩, hV.le (hS γ fun z o => (hr γ z).symm.trans (interior_subset (hW m) z o)), fun u => Subtype.ext ?_⟩
      rw [c1, Subgroup.coe_mul, Subgroup.coe_mul, c2, Subgroup.coe_inv]
      group, by_contra fun o => by
      rw [← MonoidHom.range_comp, ← Subgroup.index_comap] at o
      rw [← Subgroup.index_comap_of_surjective _ js, ← Subgroup.relIndex_top_right] at ix
      have := b.range.quotient_finite_of_isOpen (Subgroup.isOpen_of_mem_nhds _ ((mem_nhds_one_galois_iff_exists_finset _).2 ⟨T, fun s w => (up s.toRingEquiv (fun c => s.commutes (algebraMap K _ c)) fun z m =>
        m.elim (w z) fun m => s.commutes ⟨z, subset_adjoin _ _ m⟩).imp fun γ w => AlgEquiv.ext fun z => (hb γ z).trans (w z)⟩))
      refine Subgroup.relIndex_ne_zero_trans (K := b.range) ?_ (by rw [Subgroup.relIndex_top_right]; exact Subgroup.index_ne_zero_of_finite) ix
      rw [← Subgroup.index_comap]
      refine ne_zero_of_dvd_ne_zero o (Subgroup.index_dvd_of_le fun γ ⟨q, w⟩ => ?_)
      rw [Subgroup.mem_comap, Subgroup.mem_comap, ← mul_inv_cancel_left q.1 (j _)]
      refine Subgroup.mul_mem_sup q.2 fun x m => ?_
      have : q.1 * x * q.1⁻¹ = j (b γ) * x * (j (b γ))⁻¹ := (congrArg (fun f : MulAut _ => (f ⟨x, m⟩).1) w).trans (c2 γ _)
      rw [eq_mul_inv_iff_mul_eq] at this
      rw [mul_assoc, ← this]
      group⟩ (T ∪ T') fun s o => by
    obtain ⟨γ, w⟩ : ∃ γ : Ω ≃ₐ[adjoin k (T ∪ T' : Set Ω)] Ω, ⇑γ = s := ⟨.ofRingEquiv (f := s.toRingEquiv) fun z => n1_fix s (by simpa using o) z.1 z.2, rfl⟩
    exact ⟨γ, w ▸ hμ γ, w ▸ hκ γ⟩
  refine exists_algHom_algEquiv_descent jc js cmp θ ((ca_iff_carriesOnGeometricGroups e e' fg hh θ).1 hθ) fun θ' c z hz => fixed_tower_holds p _ Ω _ _ _ h p2 ⟨ι⟩ H nab _ _ θ' θ cv.1
    ((ca_iff_carriesOnGeometricGroups e e' fg hh θ').2 c) hθ z fun u m => (e' u z).symm.trans (hz _ ?_)
  rw [MonoidHom.mem_ker, ← hh, MonoidHom.mem_ker.1 m]
  rfl
end ProPGrothendieck.HyperbolicCurves
