import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.MainPart02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Complements.Basic

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.U
open ProPGrothendieck.MotivicMarkedExtensions ProPGrothendieck.MotivicMarkedExtensions.T1 ProPGrothendieck.MotivicMarkedExtensions.T1.K
open Module Function
open ProPGrothendieck.MeasureValuedCocycles (Pf)
variable {p : ℕ} [Fact p.Prime] {K κ P E : Type} [Field K] [Field κ] [Algebra K κ] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] {j : P →* E} {π : E →* (κ ≃ₐ[K] κ)} {𝓘 : Set (Set P)}
def MonotoneInFirstTwoClauses (T : (_ _ _ : Prop) → Prop) : Prop := (∀ d f a : Prop, d → f → a → T d f a) ∧ ∀ d f a d' f' a' : Prop, (d → d') → (f → f') → T d f a → T d' f' a'
theorem layerIdempotentTraces_of_completed {T} (hT : MonotoneInFirstTwoClauses T) {P' E' : Type} [Group P'] [TopologicalSpace P'] [Pf P'] [Group E'] [TopologicalSpace E'] [Pf E'] {k : IntermediateField K κ} (xt : IsGaloisExtensionByGroup j π)
    (hI : ∀ e : E, ∀ x ∈ ⋃₀ 𝓘, e * j x * e⁻¹ ∈ j '' ⋃₀ 𝓘) (O : OpenSubgroup P) (r : O.toSubgroup →* P') (fi : FillsCusps 𝓘 r) {j' : P' →* E'} {π' : E' →* (κ ≃ₐ[k] κ)} (xt' : IsGaloisExtensionByGroup j' π')
    (R : OpenSubgroup E) (m : R →* E') (mc : Continuous m) (ms : Surjective m) (RO : ∀ q, j q ∈ R ↔ q ∈ O) (mj : ∀ (u : O) (e : R), e.1 = j u → m e = j' (r u))
    (hπ : ∀ (e : R) y, π' (m e) y = π e.1 y) (lx : CompletedLayerIdempotentTraces T p 𝓘 j π) : LayerIdempotentTraces T p j' π' := by
  intro O' N' Δ' _ H' ϖ' η' hN' hΔ' hH' hϖ' hη'
  rw [← T1.K.M.m_hc] at hH'
  obtain ⟨rc, rs, rk⟩ := fi
  let Qo : OpenSubgroup P := ⟨(O'.toSubgroup.comap r).map O.toSubgroup.subtype, by
    show IsOpen (((O'.toSubgroup.comap r).map O.toSubgroup.subtype : Subgroup P) : Set P)
    rw [Subgroup.coe_map]
    exact O.isOpen.isOpenMap_subtype_val _ (O'.isOpen.preimage rc)⟩
  have le : ∀ x : Qo, x.1 ∈ O := fun x => by
    obtain ⟨u, -, e⟩ := x.2
    exact e ▸ u.2
  have hr : ∀ x : Qo, r ⟨x.1, le x⟩ ∈ O' := fun x => by
    obtain ⟨u, hu, e⟩ := x.2
    rw [show (⟨x.1, le x⟩ : O.toSubgroup) = u from Subtype.ext e.symm]
    exact hu
  have mQ : ∀ u : O, r u ∈ O' → u.1 ∈ Qo := fun u hu => ⟨u, hu, rfl⟩
  let ι : Qo →* O.toSubgroup := { toFun := fun x => ⟨x.1, le x⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have ιc : Continuous ι := Continuous.subtype_mk continuous_subtype_val _
  have ιi : Injective ι := fun x y e => Subtype.ext (congrArg (fun u : O.toSubgroup => u.1) e)
  let f : Qo →* O' := { toFun := fun x => ⟨r (ι x), hr x⟩, map_one' := Subtype.ext (map_one r), map_mul' := fun x y => Subtype.ext (map_mul r (ι x) (ι y)) }
  have fc : Continuous f := Continuous.subtype_mk (rc.comp ιc) _
  have fs : Surjective f := fun y => by
    obtain ⟨u, a⟩ := rs y.1
    exact ⟨⟨u.1, mQ u (a ▸ y.2)⟩, Subtype.ext a⟩
  have : CompactSpace Qo := isCompact_iff_compactSpace.1 Qo.isClosed.isCompact
  have : Pf R := CuspidalExtension.profinite_openSubgroup R
  obtain ⟨N, Δ, _, H, ϖ, η, hN, hΔ, hH, hϖ, hη⟩ := exists_marked_layer_conj_representation (p := p) xt hI Qo
  have hg : ∀ u : O, u.1 ∈ ⋃₀ 𝓘 → r u = 1 := fun u a => show u ∈ (r.ker : Set O.toSubgroup) from rk ▸ subset_closure (Subgroup.subset_closure a)
  have hk : ∀ l ∈ AbsoluteGenusZero.PadicComplexHoms p (insert 1 {x : Qo | x.1 ∈ ⋃₀ 𝓘}), ∀ x, f x = 1 → l x = 0 := fun l a x e =>
    map_eq_zero_of_mem_closure_subgroup_closure ι ιc ιi {u : O.toSubgroup | u.1 ∈ ⋃₀ 𝓘} (fun u hu => ⟨⟨u.1, mQ u (by rw [hg u hu]; exact one_mem _)⟩, rfl⟩) ((hc_insert_one (p := p) {x : Qo | x.1 ∈ ⋃₀ 𝓘}).le a)
      (rk ▸ (show ι x ∈ (r.ker : Set O.toSubgroup) from congrArg Subtype.val e))
  have s1 : ∀ z : P', z ∈ ⋃₀ ({{1}} : Set (Set P')) ↔ z = 1 := fun z => by simp
  obtain ⟨Φ, hΦ⟩ := lq_bij f fc fs (fun x a => (s1 _).2 (a.elim (fun e => by rw [e]; exact map_one r) fun b => hg (ι x) b)) (fun y b => ⟨1, Set.mem_insert _ _, Subtype.ext ((map_one r).trans ((s1 _).1 b).symm)⟩)
    hk (hH.trans (hc_insert_one _).symm) hH'
  have jπ : ∀ x, π' (j' x) = 1 := fun x => xt'.2.2.2.2.ge ⟨x, rfl⟩
  have jR : ∀ x : Qo, j x.1 ∈ R := fun x => (RO _).2 (le x)
  have K2 : ∀ e : R, (∃ x : O', j' x = m e) → ∃ x : Qo, j x = e.1 := fun e ⟨x, a⟩ => by
    have b : π e.1 = 1 := AlgEquiv.ext fun y => by rw [← hπ, ← a, jπ]; rfl
    obtain ⟨q, c⟩ := xt.2.2.2.2.le b
    have qO := (RO q).1 (c ▸ e.2)
    exact ⟨⟨q, mQ ⟨q, qO⟩ (xt'.2.1 (a.trans (mj ⟨q, qO⟩ e c.symm)) ▸ x.2)⟩, c⟩
  have K1 : ∀ e : R, m e ∈ N' → e.1 ∈ N := fun e a => (hN _).2 fun x => by
    obtain ⟨y, b⟩ := (hN' _).1 a (f x)
    exact K2 (e * ⟨j x, jR x⟩ * e⁻¹) ⟨y, by rw [map_mul, map_mul, map_inv, mj (ι x) ⟨j x, jR x⟩ rfl]; exact b⟩
  have K3 : ∀ (e e₂ : R) (a : e.1 ∈ N) (b : e₂.1 ∈ N), (∃ x : O', j' x = (m e)⁻¹ * m e₂) → ((⟨e.1, a⟩ : N) : N ⧸ Δ) = (⟨e₂.1, b⟩ : N) := fun e e₂ a b h =>
    QuotientGroup.eq.2 ((hΔ _).2 (K2 (e⁻¹ * e₂) (by rwa [map_mul, map_inv])))
  let s : E' → R := surjInv ms
  have hs : ∀ e, m (s e) = e := surjInv_eq ms
  have sN : ∀ e : N', (s e.1).1 ∈ N := fun e => K1 _ ((hs _).symm ▸ e.2)
  let φ₀ : N' →* N ⧸ Δ := MonoidHom.mk' (fun e => ((⟨(s e.1).1, sN e⟩ : N) : N ⧸ Δ)) fun a b =>
    K3 (s (a * b).1) (s a.1 * s b.1) _ (mul_mem (sN a) (sN b)) ⟨1, by simp [hs]⟩
  let φq : N' ⧸ Δ' →* N ⧸ Δ := QuotientGroup.lift Δ' φ₀ fun e a => (QuotientGroup.eq_one_iff _).2 ((hΔ _).2 (K2 (s e.1) (by rw [hs]; exact (hΔ' e).1 a)))
  have K4 : ∀ (e' : N') (e : R) (h : m e = e'.1), φq e' = ((⟨e.1, K1 e (h ▸ e'.2)⟩ : N) : N ⧸ Δ) := fun e' e h => K3 _ _ _ _ ⟨1, by simp [hs, h]⟩
  have φc : Continuous φq := by
    refine (QuotientGroup.isQuotientMap_mk Δ').continuous_iff.2 ?_
    refine ((mc.isClosedMap.restrictPreimage (N' : Set E')).isQuotientMap mc.restrictPreimage (Set.restrictPreimage_surjective _ ms)).continuous_iff.2 ?_
    have : Continuous fun e : m ⁻¹' (N' : Set E') => ((⟨e.1.1, K1 e.1 e.2⟩ : N) : N ⧸ Δ) := continuous_quot_mk.comp (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _)
    convert this using 1
    exact funext fun e => K4 ⟨m e.1, e.2⟩ e.1 rfl
  have hw : ∀ q, ϖ' q = ϖ (φq q) := fun q => by
    obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective q
    rw [K4 e (s e.1) (hs _), hϖ, hϖ']
    exact funext fun y => by rw [← hπ, hs]
  have he : ∀ q l, Φ (η' q l) = η (φq q) (Φ l) := fun q l => by
    obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective q
    rw [K4 e (s e.1) (hs _)]
    refine Subtype.ext (funext fun y => ?_)
    obtain ⟨x, a⟩ := (hN _).1 (inv_mem (sN e)) y
    have b : j y = (s e.1).1 * j x * (s e.1).1⁻¹ := by rw [a]; group
    rw [hΦ, hη ⟨_, sN e⟩ (Φ l) x y b, hΦ]
    refine hη' e l _ _ ?_
    have := congrArg m (Subtype.ext b : (⟨j y, jR y⟩ : R) = s e.1 * ⟨j x, jR x⟩ * (s e.1)⁻¹)
    rwa [map_mul, map_mul, map_inv, mj (ι y) ⟨j y, jR y⟩ rfl, mj (ι x) ⟨j x, jR x⟩ rfl, hs] at this
  have K5 : ∀ n : {n : N | n.1 ∈ R}, m ⟨n.1.1, n.2⟩ ∈ N' := fun n => (hN' _).2 fun y => by
    obtain ⟨x, rfl⟩ := fs y
    obtain ⟨z, b⟩ := (hN _).1 n.1.2 x
    have := congrArg m (Subtype.ext b : (⟨j z, jR z⟩ : R) = ⟨n.1.1, n.2⟩ * ⟨j x, jR x⟩ * (⟨n.1.1, n.2⟩ : R)⁻¹)
    rw [map_mul, map_mul, map_inv, mj (ι z) ⟨j z, jR z⟩ rfl, mj (ι x) ⟨j x, jR x⟩ rfl] at this
    exact ⟨f z, this⟩
  have φo : IsOpenMap φq := IsOpenMap.of_comp (f := fun n : {n : N | n.1 ∈ R} => ((⟨_, K5 n⟩ : N') : N' ⧸ Δ'))
    (continuous_quot_mk.comp (Continuous.subtype_mk (mc.comp (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _)) _))
    (fun q => by
      obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨⟨⟨_, sN e⟩, (s e.1).2⟩, congrArg _ (Subtype.ext (hs _))⟩)
    (by
      refine (congrArg IsOpenMap ?_).mpr ((QuotientGroup.isOpenMap_coe (N := Δ)).comp (IsOpen.isOpenMap_subtype_val (s := {n : N | n.1 ∈ R}) (R.isOpen.preimage continuous_subtype_val)))
      exact funext fun n : {n : N | n.1 ∈ R} => K4 _ ⟨n.1.1, n.2⟩ rfl)
  obtain ⟨Ω', _, _, _, t, C, ρ, ε, S, ⟨σ, a, c1, c2⟩, e1, e2, e3, e4, e5⟩ := lx Qo N Δ H ϖ η hN hΔ hH hϖ hη
  refine ⟨Ω', _, _, inferInstance, t, C, ρ ∘ φq, ε, φq ⁻¹' S, ⟨σ.comp φq, a ∘ φq, fun i => ⟨(c1 i).1, fun z o => ⟨((c1 i).2 z o).1.preimage φc, fun e e' => by simpa using ((c1 i).2 z o).2 (φq e) (φq e')⟩⟩, fun e => hw e ▸ c2 _⟩, e1, e2, fun e => e3 _,
    fun e o => Eq.trans ?_ (e4 _ o), hT.2 _ _ _ _ _ _ (·.preimage φo) (fun ⟨n, n0, h⟩ => ⟨n, n0, fun w q e a b c d => h w q _ a b c (hw e ▸ d)⟩) e5⟩
  rw [← LinearMap.trace_conj' _ Φ]
  congr 1
  exact LinearMap.ext fun l => by rw [LinearEquiv.conj_apply_apply, he, Φ.apply_symm_apply]
end ProPGrothendieck.MonodromyTensorLemmas.U
end
noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.U
open ProPGrothendieck.MotivicMarkedExtensions ProPGrothendieck.MotivicMarkedExtensions.T1 ProPGrothendieck.MotivicMarkedExtensions.T1.K
open Module Function
open ProPGrothendieck.MeasureValuedCocycles (Pf)
theorem exists_extension_layerIdempotentTraces : K.ForallExtensionPreservingSubgroupUnion fun _ _ K κ P E _ _ _ _ _ _ _ _ 𝓘 j π _ => ∀ (O : OpenSubgroup P) (P' : Type) [Group P'] [TopologicalSpace P'] [Pf P'] (r : O.toSubgroup →* P'), FillsCusps 𝓘 r →
  ∃ (k : IntermediateField K κ) (E' : Type) (_ : Group E') (_ : TopologicalSpace E') (_ : Pf E') (j' : P' →* E') (π' : E' →* (κ ≃ₐ[k] κ)) (R : OpenSubgroup E) (m : R →* E'), FiniteDimensional K k ∧ IsGaloisExtensionByGroup j' π' ∧ Continuous m ∧
    (∀ (u : O) (e : R), e = j u → m e = j' (r u)) ∧ (∀ u ∈ O, j u ∈ R) ∧ (∀ e y, π' (m e) y = π e y) ∧ ∀ (p : ℕ) [Fact p.Prime] T, MonotoneInFirstTwoClauses T → CompletedLayerIdempotentTraces T p 𝓘 j π → LayerIdempotentTraces T p j' π' := by
  intro l _ K κ P E _ _ _ _ _ _ _ _ _ _ _ 𝓘 j π _ xt hI O P' _ _ _ r fi
  obtain ⟨ac, ks, kc⟩ := k_act xt
  have inj := xt.2.1
  have cA : IsClosed (j '' (O : Set P)ᶜ) := (O.isOpen.isClosed_compl.isCompact.image xt.1).isClosed
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one cA.isOpen_compl (by
    rintro ⟨q, hq, e⟩
    exact hq ((inj (e.trans (map_one _).symm)) ▸ O.one_mem))
  have h1 : ∀ q, j q ∈ V.toSubgroup → q ∈ O.toSubgroup := fun q hq => by_contra fun h => hV hq ⟨q, h, rfl⟩
  have wO : ∀ v ∈ V.toSubgroup, ∀ u ∈ O.toSubgroup, ac v u ∈ O.toSubgroup := fun v hv u hu => by
    have : ac v u * u⁻¹ ∈ O.toSubgroup := h1 _ (by
      rw [map_mul, ks, map_inv, show v * j u * v⁻¹ * (j u)⁻¹ = v * (j u * v⁻¹ * (j u)⁻¹) by group]
      exact mul_mem hv ((inferInstance : V.toSubgroup.Normal).conj_mem _ (inv_mem hv) _))
    simpa using mul_mem this hu
  have hg : ∀ u : O.toSubgroup, u.1 ∈ ⋃₀ 𝓘 → r u = 1 := fun u a => show u ∈ (r.ker : Set O.toSubgroup) from fi.2.2 ▸ subset_closure (Subgroup.subset_closure a)
  have h2 : ∀ v ∈ V.toSubgroup, ∀ u : O.toSubgroup, ∃ w : O.toSubgroup, j w = v * j u * v⁻¹ ∧ (r u = 1 → r w = 1) := fun v hv u => by
    let c : O.toSubgroup →* O.toSubgroup := { toFun := fun u => ⟨ac v u.1, wO v hv u.1 u.2⟩, map_one' := Subtype.ext (map_one _), map_mul' := fun a b => Subtype.ext (map_mul _ _ _) }
    have cc : Continuous c := Continuous.subtype_mk (kc.comp (continuous_const.prodMk continuous_subtype_val)) _
    have ck : IsClosed ((r.ker.comap c : Subgroup O.toSubgroup) : Set O.toSubgroup) := (isClosed_singleton.preimage fi.1).preimage cc
    refine ⟨c u, ks v u.1, fun e => ?_⟩
    exact closure_minimal ((Subgroup.closure_le (r.ker.comap c)).2 fun w hw => hg (c w) (by
      obtain ⟨z, a, b⟩ := hI v w.1 hw
      rw [← ks] at b
      show ac v w.1 ∈ ⋃₀ 𝓘
      exact inj b ▸ a)) ck (fi.2.2 ▸ (show u ∈ (r.ker : Set O.toSubgroup) from e))
  obtain ⟨R, E', gE, tE, pE, m, j', ms, ji, RO, -, -, mj, mk⟩ := sq_ext (⟨j, xt.1⟩ : P →ₜ* E) inj O.toSubgroup r O.isOpen fi.1 fi.2.1 V.toSubgroup V.isOpen h1 h2
  replace RO : ∀ q, j q ∈ R ↔ q ∈ O := RO
  replace mj : ∀ (u : O) (e : R), e.1 = j u → m e = j' (r u) := mj
  replace mk : ∀ e : R, m e = 1 → ∃ u : O, e.1 = j u := mk
  have : Pf R := CuspidalExtension.profinite_openSubgroup R
  let f : R →* (κ ≃ₐ[K] κ) := π.comp (SubgroupClass.subtype R)
  have cf : Continuous f := xt.2.2.1.comp continuous_subtype_val
  have of : IsOpen (f.range : Set (κ ≃ₐ[K] κ)) := by
    have q : Topology.IsQuotientMap π := xt.2.2.1.isClosedMap.isQuotientMap xt.2.2.1 xt.2.2.2.1
    have := (MonoidHom.isOpenQuotientMap_of_isQuotientMap q).isOpenMap _ R.isOpen
    convert this using 1
    ext s
    constructor
    · rintro ⟨e, rfl⟩
      exact ⟨e, e.2, rfl⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨⟨e, he⟩, rfl⟩
  obtain ⟨k, φ, fd, cφ, sφ, aφ⟩ := sq_gal f cf of
  have jπ : ∀ q, π (j q) = 1 := fun q => xt.2.2.2.2.ge ⟨q, rfl⟩
  let π₀ : E' →* (κ ≃ₐ[k] κ) := m.toMonoidHom.liftOfSurjective ms ⟨φ, fun e he => by
    obtain ⟨u, h⟩ := mk e he
    refine MonoidHom.mem_ker.2 (AlgEquiv.ext fun y => ?_)
    rw [aφ]
    change π e.1 y = y
    rw [h, jπ]
    rfl⟩
  have a : ∀ e, π₀ (m e) = φ e := fun e => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ e
  have qm : Topology.IsQuotientMap m := m.continuous.isClosedMap.isQuotientMap m.continuous ms
  have cπ : Continuous π₀ := qm.continuous_iff.2 (cφ.congr fun e => (a e).symm)
  have b : ∀ (e : R) y, π₀ (m e) y = π e.1 y := fun e y => by rw [a, aφ]; rfl
  have ex : ∀ e', π₀ e' = 1 ↔ ∃ d, j' d = e' := fun e' => by
    obtain ⟨e, rfl⟩ := ms e'
    constructor
    · intro h
      obtain ⟨q, hq⟩ := xt.2.2.2.2.le (show e.1 ∈ π.ker from AlgEquiv.ext fun y => by rw [← b, h]; rfl)
      have qO : q ∈ O := (RO q).1 (hq ▸ e.2)
      exact ⟨r ⟨q, qO⟩, (mj ⟨q, qO⟩ e hq.symm).symm⟩
    · rintro ⟨d, hd⟩
      obtain ⟨u, rfl⟩ := fi.2.1 d
      rw [← hd, ← mj u ⟨j u, (RO _).2 u.2⟩ rfl]
      exact AlgEquiv.ext fun y => by rw [b, jπ]; rfl
  have su : Surjective π₀ := fun s => by
    obtain ⟨e, rfl⟩ := sφ s
    exact ⟨m e, a e⟩
  have xt' : IsGaloisExtensionByGroup j'.toMonoidHom π₀ := ⟨j'.continuous, ji, cπ, su, Subgroup.ext fun e' => MonoidHom.mem_ker.trans ((ex e').trans MonoidHom.mem_range.symm)⟩
  exact ⟨k, E', gE, tE, pE, j'.toMonoidHom, π₀, R, m.toMonoidHom, fd, xt', m.continuous, mj, fun u hu => (RO u).2 hu, b, fun q _ T hT lx =>
    layerIdempotentTraces_of_completed hT xt hI O r fi xt' R m.toMonoidHom m.continuous ms RO mj b lx⟩
end ProPGrothendieck.MonodromyTensorLemmas.U
end
namespace ProPGrothendieck.MonodromyTensorLemmas.U
open ProPGrothendieck.MotivicMarkedExtensions.T1 ProPGrothendieck.MotivicMarkedExtensions.T1.K
def LevelsAreCurvesNearOne (T : (_ _ _ : Prop) → Prop) : Prop := K.ForallExtensionPreservingSubgroupUnion fun l _ _ κ P E _ _ _ _ _ _ _ _ 𝓘 j π _ => IsHyperbolicCurveGroup₂ l 𝓘 → {p | ∃ _ : Fact (Nat.Prime p), CompletedLayerIdempotentTraces T p 𝓘 j π}.Infinite → ∀ [CharZero κ] [IsAlgClosed κ] (c : E →* MulAut P), (∀ e q, j (c e q) = e * j q * e⁻¹) → ∀ v : TowerLevels₃.ProPLevel l (⋃₀ 𝓘), ∃ X, v.ActsOnLevelTowerNearOne π c X
end ProPGrothendieck.MonodromyTensorLemmas.U
