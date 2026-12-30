import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.Lemmas.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.ElementaryQuotients

noncomputable section
namespace ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck IntermediateField

theorem m3_gal {k G : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G] (T : BranchedGaloisCover k G) {N : Subgroup G} (hN : IsClosed (N : Set G)) {d : G}
    (h : ∀ y ∈ fx k T.af N, T.af d y = y) : d ∈ N := by
  by_contra hc
  obtain ⟨W, hW⟩ := exists_openNormalSubgroup_not_mem_sup hN hc
  obtain ⟨g1, g2, -⟩ := ga_holds₂ k G T
  obtain ⟨v, hv, e⟩ := (g2 _ (Subgroup.isOpen_mono (le_sup_right : _ ≤ N ⊔ W.toSubgroup) W.isOpen)).2.2 (T.af d) fun y hy =>
    h y ((g1 _ _).2 fun u hu => (g1 _ _).1 hy u (Subgroup.mem_sup_left hu))
  exact hW (T.inj e ▸ hv)

theorem m3_of (hk : SourceTargetTowersExist) (ex : closedFieldGroupThirdProperty) (eu : closedFieldGroupFirstProperty) (mf : towerGroupProPFinitelyGenerated) : M3 := by
  intro p _ K Ω E _ _ _ _ _ L L' C _ _ _ _ N φ j a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 sp c1 c2 _ c4
  have : CharZero (algebraicClosure K Ω) := algebraRat.charZero _
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have hι := (emb p (algebraicClosure K Ω) K sp).1
  obtain ⟨_, -⟩ := restrictionToConstantsOpenSurjective_holds K Ω L C a2
  obtain ⟨_, cl, -⟩ := restrictionToConstantsOpenSurjective_holds K Ω L' ∅ a3
  obtain ⟨eq, _, _, T, e, T', e', R, R', st, me, -, -⟩ := hk p K Ω E L L' C N φ j a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 hι
  have n0 := c2.map j a6
  have n3 : IsClosed (((N.map (Ge L').subtype).map j : Subgroup E) : Set E) :=
    a5.isClosedMap _ (cl.isClosedEmbedding_subtypeVal.isClosedMap _ c1)
  generalize hN : ((N.map (Ge L').subtype).map j).subgroupOf ((Ge L).map φ) = N' at me
  have mN : ∀ d, d ∈ N' ↔ d.1 ∈ (N.map (Ge L').subtype).map j := fun d => hN ▸ Iff.rfl
  have n1 : N'.Normal := hN ▸ n0.subgroupOf _
  have n2 : IsClosed (N' : Set ((Ge L).map φ)) := hN ▸ n3.preimage continuous_subtype_val
  have n4 : N' ≤ (commutator _).topologicalClosure := fun d hd => by
    obtain ⟨_, ⟨n, hn, rfl⟩, e1⟩ := (mN d).1 hd
    let h' : Ge L' →* (Ge L).map φ := (j.comp (Ge L').subtype).codRestrict _ fun s => eq.le ⟨s, s.2, rfl⟩
    exact (Subtype.ext e1 : h' n = d) ▸ Dr_le_comap_closure_commutator (H := ⊤) h' ((a5.comp continuous_subtype_val).subtype_mk _) (fun s hs => Subtype.ext
      (a7.ge ⟨s, Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_right hs), rfl⟩)) le_top (c4 hn)
  obtain ⟨θ0, h0⟩ := ex p _ _ K sp T T' N' me st n1 n2 n4
  have uq := fun θ1 h1 => eu p _ _ hι T T' N' θ1 θ0 ((mf p _ _ T' _ me).2.2.2 ⊤ le_top) n1 n2 n4 h1 h0
  have g1 := (ga_holds₂ _ _ T').1
  have ei := e.toRingHom.injective
  have ei' := e'.toRingHom.injective
  obtain ⟨w0, hw⟩ := exists_ringHom_factor_of_mem_range e'.toRingHom (algebraMap L' Ω) R'.base
  have hw' : ∀ z, e' (w0 z) = z := hw
  have m : ∀ V z, w0 z ∈ fx _ T'.af V := fun V z => (g1 V _).2 fun d _ => by
    obtain ⟨s, s1, s2⟩ := R'.sur d
    exact ei' ((R'.act s s1 d s2 _).trans (by rw [hw']; exact (s.commutes z).trans (hw' z).symm))
  let w := w0.codRestrict _ (m N')
  have kp : ∀ d, ∀ y ∈ fx _ T'.af N', T'.af d y ∈ fx _ T'.af N' := fun d y hy => (g1 _ _).2 fun u hu => by
    rw [← branchedGaloisCover_action_mul, show u * d = d * (d⁻¹ * u * d) by group, branchedGaloisCover_action_mul, (g1 _ _).1 hy _ (n1.conj_mem' u hu d)]
  let a := e'.comp (fx _ T'.af N').val
  let b := e.comp θ0
  obtain ⟨f0, hf⟩ := exists_ringHom_factor_of_mem_range (algebraMap L Ω) (b.toRingHom.comp w) fun z =>
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) (b (w z))).2 fun s => by
      obtain ⟨t, ht⟩ := a6 (φ s)
      obtain ⟨τ, hτ⟩ := R.tau s
      obtain ⟨τ', hτ'⟩ := R'.tau t
      obtain ⟨κ, hκ⟩ := exists_mulAut_conj_map_geometricGroup φ s
      have cj := fun d => R'.conj hτ' d (κ d) (by rw [hκ, ht])
      have k1 : ∀ y : fx _ T'.af N', τ' y ∈ fx _ T'.af N' := fun y => (g1 _ _).2 fun u hu => by
        obtain ⟨v, rfl⟩ := κ.surjective u
        rw [← cj, (g1 _ _).1 y.2 v ((mN v).2 (by simpa [hκ, mul_assoc] using n0.conj_mem' _ ((mN _).1 hu) (φ s)))]
      let θ1 : fx _ T'.af N' →ₐ[algebraicClosure K Ω] T.KK := ⟨(τ.symm : T.KK →+* T.KK).comp (θ0.toRingHom.comp
        (((τ' : T'.KK →+* T'.KK).comp (fx _ T'.af N').val.toRingHom).codRestrict _ k1)), fun c => by
          have hc : IsAlgebraic K (c : Ω) := mem_algebraicClosure_iff.1 c.2
          let c' : algebraicClosure K Ω := ⟨s c, mem_algebraicClosure_iff.2 (isAlgebraic_algEquiv_apply₂ s hc)⟩
          refine τ.symm_apply_eq.2 (Eq.trans ?_ ((θ0.commutes c').trans (tower_aut_algebraMap_const_eq hτ c c' rfl).symm))
          exact congrArg θ0 (Subtype.ext (tower_aut_algebraMap_const_eq hτ' c c' (b2 s t ht.symm _ hc).symm))⟩
      have h1 := uq θ1 (fun d y y' hy => τ.symm_apply_eq.2 (by
        rw [R.conj hτ d (κ d) (hκ d)]
        exact (h0 (κ d) ⟨_, k1 y⟩ ⟨_, k1 y'⟩ ((congrArg τ' hy).trans (cj d y))).trans (congrArg _ (τ.apply_symm_apply _).symm))) (w z) (m ⊤ z)
      have h2 : (⟨_, k1 (w z)⟩ : fx _ T'.af N') = w z :=
        Subtype.ext (ei' ((hτ' _).trans ((congrArg t (hw' z)).trans ((t.commutes z).trans (hw' z).symm))))
      exact (hτ _).symm.trans (congrArg e ((τ.symm_apply_eq.1 h1).symm.trans (congrArg θ0 h2)))
  have hc : ∀ x (hx : IsAlgebraic K x), ∃ y, a y = x ∧ b y = x := fun x hx =>
    ⟨algebraMap (algebraicClosure K Ω) _ ⟨x, mem_algebraicClosure_iff.2 hx⟩, a.commutes _, b.commutes _⟩
  let f : L' →ₐ[K] L := ⟨f0, fun c => Subtype.ext <| by
    obtain ⟨y, hy, hy'⟩ := hc (algebraMap K Ω c) (isAlgebraic_algebraMap c)
    exact (hf _).trans ((congrArg b (a.toRingHom.injective ((hw' _).trans hy.symm))).trans hy')⟩
  obtain ⟨θ, hθ⟩ := exists_ringEquiv_comp_eq_of_isAlgebraic_fieldRange a.toRingHom b.toRingHom (isAlgebraic_subfield_of_trdeg_eq_one a3.2.1 a3.2.1 (AlgHom.id K L') _ fun z => ⟨w z, hw z⟩)
    (isAlgebraic_subfield_of_trdeg_eq_one a3.2.1 a2.2.1 f _ fun z => ⟨w z, (hf z).symm⟩)
  have h1 : ∀ x, IsAlgebraic K x → θ x = x := fun x hx => by
    obtain ⟨y, hy, hy'⟩ := hc x hx
    exact (congrArg θ hy.symm).trans ((hθ y).trans hy')
  refine ⟨f, ⟨AlgEquiv.ofRingEquiv (f := θ) fun c => h1 _ (isAlgebraic_algebraMap c), h1,
    fun z => (congrArg θ (hw' z).symm).trans ((hθ (w z)).trans (hf z).symm), fun s hs t h => ?_⟩, ?_⟩
  · have ht : t ∈ Ge L' := (hm_mem t).2 fun x hx => θ.injective ((h x).trans (by
      show s (θ x) = θ x
      rw [h1 x hx, (hm_mem s).1 hs x hx]))
    let d : (Ge L).map φ := ⟨_, s, hs, rfl⟩
    let d' : (Ge L).map φ := ⟨_, eq.le ⟨t, ht, rfl⟩⟩
    obtain ⟨_, ⟨n, hn, rfl⟩, e1⟩ := (mN (d⁻¹ * d')).1 (m3_gal T' n2 fun y hy => by
      have h3 : (⟨_, kp d' y hy⟩ : fx _ T'.af N') = ⟨_, kp d y hy⟩ := b.toRingHom.injective ((hθ _).symm.trans
        ((congrArg θ (R'.act t ht d' rfl y)).trans ((h _).trans ((congrArg s (hθ ⟨y, hy⟩)).trans ((R.act s hs d rfl _).symm.trans
          (congrArg e (h0 d ⟨y, hy⟩ _ rfl).symm))))))
      rw [branchedGaloisCover_action_mul, show T'.af d' y = T'.af d y from congrArg Subtype.val h3, ← branchedGaloisCover_action_mul, inv_mul_cancel, map_one]
      rfl)
    exact ⟨n, hn, inv_mul_eq_iff_eq_mul.1 e1.symm⟩
  · rintro f' ⟨θ', u1, u2, u3⟩
    have key : ∀ s ∈ Ge L, ∀ d : (Ge L).map φ, φ s = d → ∀ y ∈ fx _ T'.af N', s (θ' (e' y)) = θ' (e' (T'.af d y)) := fun s hs d hd y hy => by
      let t := hsC (M1 := L') (M2 := L) θ' (fun z hz => u2 ⟨z, hz⟩ ▸ (f' _).2) s
      have h2 : ∀ x, θ' (t x) = s (θ' x) := fun x => θ'.apply_symm_apply _
      have ht : t ∈ Ge L' := (hm_mem t).2 fun x hx => θ'.injective (by rw [h2, u1 x hx, (hm_mem s).1 hs x hx])
      obtain ⟨n, hn, e1⟩ := u3 s hs t h2
      let v : (Ge L).map φ := ⟨_, eq.le ⟨n, n.2, rfl⟩⟩
      rw [← h2, ← R'.act t ht (d * v) (e1.trans (congrArg (· * _) hd)), branchedGaloisCover_action_mul, (g1 _ _).1 hy v ((mN v).2 ⟨n, ⟨n, hn, rfl⟩, rfl⟩)]
    obtain ⟨v, hv⟩ := exists_ringHom_factor_of_mem_range e.toRingHom ((θ' : Ω →+* Ω).comp a.toRingHom) fun y => (R.rng _).2 fun s hs h =>
      (key s hs 1 h y y.2).trans (by rw [map_one]; rfl)
    have h4 := uq ⟨v, fun c => ei ((hv _).trans ((congrArg θ' (a.commutes c)).trans
      ((u1 _ (mem_algebraicClosure_iff.1 c.2)).trans (e.commutes c).symm)))⟩ fun d y y' hy => by
        obtain ⟨s, hs, hd⟩ := R.sur d
        exact ei ((hv y').trans ((congrArg (fun x => θ' (e' x)) hy).trans ((key s hs d hd y y.2).symm.trans
          ((congrArg s (hv y).symm).trans (R.act s hs d hd _).symm))))
    refine AlgHom.ext fun z => Subtype.ext ?_
    exact (u2 z).symm.trans ((congrArg θ' (hw' z).symm).trans ((hv (w z)).symm.trans ((congrArg e (h4 (w z) (m ⊤ z))).trans (hf z).symm)))
end ProPGrothendieck.MetabelianQuotients
