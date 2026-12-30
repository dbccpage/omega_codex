import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Statements

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions
open AbsoluteGrothendieck.L0 (Qb)
theorem exists_ringHom_lift_of_forall_mem_range {A M N : Type} [Field A] [Field M] [Field N] (i : M →+* N) (φ : A →+* N) (h : ∀ z, φ z ∈ Set.range i) :
    ∃ ψ : A →+* M, ∀ z, i (ψ z) = φ z := by
  choose f hf using h
  have hi := i.injective
  refine ⟨⟨⟨⟨f, hi ?_⟩, fun x y => hi ?_⟩, hi ?_, fun x y => hi ?_⟩, hf⟩ <;> simp [hf]
theorem exists_ringAut_restrict_of_mem_range_iff {M N : Type} [Field M] [Field N] (i : M →+* N) (τ : RingAut N) (h : ∀ y, τ y ∈ Set.range i ↔ y ∈ Set.range i) :
    ∃ ψ : RingAut M, ∀ z, i (ψ z) = τ (i z) := by
  obtain ⟨ψ, hψ⟩ := exists_ringHom_lift_of_forall_mem_range i ((τ : N →+* N).comp i) fun z => (h _).2 ⟨z, rfl⟩
  refine ⟨RingEquiv.ofBijective ψ ⟨ψ.injective, fun w => ?_⟩, hψ⟩
  obtain ⟨z, hz⟩ := (h (τ.symm (i w))).1 ⟨w, by simp⟩
  exact ⟨z, i.injective (by rw [hψ]; simp [hz])⟩
theorem exists_mulAut_descend_of_ker_iff {V Q : Type} [Group V] [Group Q] (q : V →* Q) (hq : Function.Surjective q) (κ : V →* V) (hκ : Function.Surjective κ)
    (h : ∀ v, κ v ∈ q.ker ↔ v ∈ q.ker) : ∃ μ : MulAut Q, ∀ v, μ (q v) = q (κ v) := by
  let f : Q →* Q := q.liftOfSurjective hq ⟨q.comp κ, fun v hv => (h v).2 hv⟩
  have hf : ∀ v, f (q v) = q (κ v) := fun v => q.liftOfRightInverse_comp_apply _ _ _ v
  refine ⟨MulEquiv.ofBijective f ⟨(injective_iff_map_eq_one f).2 fun x hx => ?_, fun x => ?_⟩, hf⟩
  · obtain ⟨v, rfl⟩ := hq x
    exact (h v).1 (by rw [hf] at hx; exact hx)
  · obtain ⟨v, rfl⟩ := hq x
    obtain ⟨w, rfl⟩ := hκ v
    exact ⟨_, hf w⟩
variable {k G : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
def inertiaGeneratedClosedSubgroup (T : BranchedGaloisCover k G) (V : Subgroup G) : Subgroup V :=
  (Subgroup.closure {v : V | ∃ O : Place k T.KK, ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af (v : G) O O}).topologicalClosure
omit [IsTopologicalGroup G] in
theorem branchedGaloisCover_action_mul (T : BranchedGaloisCover k G) (d e : G) (z : T.KK) : T.af (d * e) z = T.af d (T.af e z) := by
  rw [map_mul]; rfl
omit [IsTopologicalGroup G] in
theorem exists_place_stabilized_of_tower_lift (T : BranchedGaloisCover k G) {σ : k → k} (hσ : Function.Surjective σ) {τ κ B} (h : T.LiesOverWithActionFixing σ τ κ B) {d : G} {O : Place k T.KK}
    (hd : ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d O O) : ∃ O' : Place k T.KK, ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af (κ d) O' O' := by
  refine ⟨⟨O.1.comap (τ.symm : T.KK →+* T.KK), fun c => ?_, fun e => O.2.2 ?_⟩, fun z => ?_⟩
  · obtain ⟨c, rfl⟩ := hσ c
    rw [← h.1, ValuationSubring.mem_comap]
    simpa using O.2.1 c
  · refine eq_top_iff.2 fun z _ => ?_
    have : τ z ∈ O.1.comap (τ.symm : T.KK →+* T.KK) := by rw [e]; trivial
    rw [ValuationSubring.mem_comap] at this
    simpa using this
  · obtain ⟨z, rfl⟩ := τ.surjective z
    rw [← h.2.1]
    simp only [ValuationSubring.mem_comap]
    simpa using hd z
theorem map_mem_inertiaClosure (T : BranchedGaloisCover k G) {σ : k → k} (hσ : Function.Surjective σ) {τ κ B} (h : T.LiesOverWithActionFixing σ τ κ B) (hc : Continuous κ)
    {V W : Subgroup G} (hW : ∀ w ∈ W, κ w ∈ V) (w : W) (hw : w ∈ inertiaGeneratedClosedSubgroup T W) : (⟨κ w, hW _ w.2⟩ : V) ∈ inertiaGeneratedClosedSubgroup T V := by
  let φ : W →* V := ((κ : G →* G).comp W.subtype).codRestrict V fun w => hW _ w.2
  have hφ : Continuous φ := (hc.comp continuous_subtype_val).subtype_mk _
  have : inertiaGeneratedClosedSubgroup T W ≤ (inertiaGeneratedClosedSubgroup T V).comap φ := by
    refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_)
      ((Subgroup.isClosed_topologicalClosure _).preimage hφ)
    rintro v ⟨O, hO⟩
    exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (exists_place_stabilized_of_tower_lift T hσ h hO))
  exact this hw
omit [IsTopologicalGroup G] in
theorem tower_lift_symm (T : BranchedGaloisCover k G) (σ : k ≃ k) {τ κ B} (h : T.LiesOverWithActionFixing σ τ κ B) : T.LiesOverWithActionFixing σ.symm τ.symm κ.symm ∅ := by
  refine ⟨fun c => τ.injective ?_, fun d z => τ.injective ?_, by simp⟩
  · rw [h.1]; simp
  · rw [h.2.1]; simp
omit [IsTopologicalGroup G] in
theorem tower_lift_conj (T : BranchedGaloisCover k G) (d : G) : T.LiesOverWithActionFixing id (T.af d) (MulAut.conj d) ∅ := by
  refine ⟨T.lin.1 d, fun e z => ?_, by simp⟩
  rw [← branchedGaloisCover_action_mul, ← branchedGaloisCover_action_mul]; simp
def towerStabilizer (T : BranchedGaloisCover k G) (z : T.KK) : Subgroup G where
  carrier := {d | T.af d z = z}
  mul_mem' := fun {a b} ha hb => by
    show T.af (a * b) z = z
    rw [branchedGaloisCover_action_mul, show T.af b z = z from hb]; exact ha
  one_mem' := by show T.af 1 z = z; simp
  inv_mem' := fun {a} ha => by
    show T.af a⁻¹ z = z
    conv_lhs => rw [← show T.af a z = z from ha, ← branchedGaloisCover_action_mul]
    simp
theorem exists_finset_mem_openSubgroup_iff_fixes [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (ga : TowerGaloisCorrespondence k G) (T : BranchedGaloisCover k G) {V : Subgroup G}
    (hV : IsOpen (V : Set G)) : ∃ B : Finset T.KK, ∀ d, d ∈ V ↔ ∀ z ∈ B, T.af d z = z := by
  classical
  obtain ⟨g1, g2, -⟩ := ga T
  obtain ⟨s, hs⟩ := hV.isClosed_compl.isCompact.elim_finite_subcover (fun z : fx k T.af V => (towerStabilizer T z : Set G)ᶜ)
    (fun z => ((towerStabilizer T z).isClosed_of_isOpen (T.lin.2 _)).isOpen_compl) (by
      intro d hd
      by_contra hn
      simp only [Set.mem_iUnion, not_exists, Set.mem_compl_iff, not_not] at hn
      obtain ⟨e, he, h⟩ := (g2 V hV).2.2 (T.af d) fun z hz => hn ⟨z, hz⟩
      exact hd (by rw [T.inj h]; exact he))
  refine ⟨s.image (↑), fun d => ⟨fun hd z hz => ?_, fun h => ?_⟩⟩
  · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hz
    exact (g1 V _).1 z.2 d hd
  · by_contra hd
    obtain ⟨z, hz, h2⟩ := Set.mem_iUnion₂.1 (hs hd)
    exact h2 (h _ (Finset.mem_image_of_mem _ hz))
variable {Q : Type} [Group Q] [TopologicalSpace Q]
omit [IsTopologicalGroup G] in
theorem exists_ov_on_quotient_tower {T : BranchedGaloisCover k G} {V : Subgroup G} {q : V →* Q} (hq : Function.Surjective q) {T1 : BranchedGaloisCover k Q} {i} (hi : Quo T V q T1 i)
    {σ τ κ B} (h : T.LiesOverWithActionFixing σ τ κ B) (κV : V →* V) (hκ : ∀ v, (κV v : G) = κ v) (hs : Function.Surjective κV)
    (hk : ∀ v, κV v ∈ q.ker ↔ v ∈ q.ker) {μ : MulAut Q} (hμ : ∀ v, μ (q v) = q (κV v)) (B1 : Finset T1.KK) (hB : ∀ z ∈ B1, i z ∈ B) :
    ∃ τ1, T1.LiesOverWithActionFixing σ τ1 μ B1 := by
  obtain ⟨ψ, hψ⟩ := exists_ringAut_restrict_of_mem_range_iff (i : T1.KK →+* T.KK) τ fun y => by
    show τ y ∈ Set.range i ↔ y ∈ Set.range i
    rw [hi.2, hi.2]
    refine ⟨fun H v hv => τ.injective ?_, fun H v hv => ?_⟩
    · rw [h.2.1, ← hκ]; exact H _ ((hk v).2 hv)
    · obtain ⟨v, rfl⟩ := hs v
      rw [hκ, ← h.2.1, H v ((hk v).1 hv)]
  replace hψ : ∀ z, i (ψ z) = τ (i z) := hψ
  have ij : Function.Injective i := (i : T1.KK →+* T.KK).injective
  refine ⟨ψ, fun c => ij ?_, fun d z => ij ?_, fun z hz => ij ?_⟩
  · rw [hψ, i.commutes, i.commutes, h.1]
  · obtain ⟨v, rfl⟩ := hq d
    rw [hψ, hμ, hi.1, hi.1, h.2.1, hκ, hψ]
  · rw [hψ, h.2.2 _ (hB z hz)]
theorem tower_stable_quotientTower [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (ga : TowerGaloisCorrespondence k G) (p : ℕ) [Fact p.Prime]
    {K : Type} [Field K] [Algebra K k] {T T' : BranchedGaloisCover k G} {V : Subgroup G} (hV : IsOpen (V : Set G)) {q : V →* Q}
    (hq : Function.Surjective q) (hk : q.ker = inertiaGeneratedClosedSubgroup T' V) {T2 T1 : BranchedGaloisCover k Q} {i2 i} (h2 : Quo T V q T2 i2) (h1 : Quo T' V q T1 i)
    (hs : T.SmallAutomorphismsLiftToTowers p T' K (Tr p)) : T2.SmallAutomorphismsLiftToTowers p T1 K (Tr p) := by
  classical
  intro B B'
  obtain ⟨B0, hB0⟩ := exists_finset_mem_openSubgroup_iff_fixes ga T' hV
  obtain ⟨c, hc⟩ := hs (B.image i2) (B'.image i ∪ B0)
  refine ⟨c, fun σ hσ => ?_⟩
  obtain ⟨τ, τ', κ, o, o', -⟩ := hc σ hσ
  have kV : ∀ d, κ d ∈ V ↔ d ∈ V := fun d => by
    rw [hB0, hB0]
    refine forall₂_congr fun z hz => ?_
    have e := o'.2.2 z (Finset.mem_union_right _ hz)
    conv_lhs => rw [← e, ← o'.2.1]
    exact τ'.injective.eq_iff
  have kV' : ∀ d ∈ V, κ.symm d ∈ V := fun d hd => (kV _).1 (by simpa using hd)
  let κV : V →* V := ((κ : G →* G).comp V.subtype).codRestrict V fun w => (kV _).2 w.2
  have hκ : ∀ v, (κV v : G) = κ v := fun _ => rfl
  have sj : Function.Surjective κV := fun v => ⟨⟨κ.symm v, kV' _ v.2⟩, Subtype.ext (by rw [hκ]; simp)⟩
  have oi := tower_lift_symm T' σ.toEquiv o'
  have kk : ∀ v, κV v ∈ q.ker ↔ v ∈ q.ker := fun v => by
    rw [hk]
    refine ⟨fun H => ?_, fun H => map_mem_inertiaClosure T' σ.surjective o' ((ga T').2.2.1 _ _ _ _ o') (fun w hw => (kV w).2 hw) v H⟩
    have := map_mem_inertiaClosure T' σ.toEquiv.symm.surjective oi ((ga T').2.2.1 _ _ _ _ oi) kV' _ H
    convert this using 1
    exact Subtype.ext (κ.symm_apply_apply v).symm
  obtain ⟨μ, hμ⟩ := exists_mulAut_descend_of_ker_iff q hq κV sj kk
  obtain ⟨τ2, o2⟩ := exists_ov_on_quotient_tower hq h2 o κV hκ sj kk hμ B fun z hz => Finset.mem_image_of_mem _ hz
  obtain ⟨τ1, o1⟩ := exists_ov_on_quotient_tower hq h1 o' κV hκ sj kk hμ B' fun z hz => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz)
  exact ⟨τ2, τ1, μ, o2, o1, trivial⟩
structure EmbeddedTowerLevel (T T' : BranchedGaloisCover k G) where
  V : Subgroup G
  op : IsOpen (V : Set G)
  nm : V.Normal
  M : Type
  [iF : Field M]
  [iA : Algebra k M]
  ac : V → M → M
  i : M →ₐ[k] T'.KK
  th : M →ₐ[k] T.KK
  hi : ∀ v z, i (ac v z) = T'.af v (i z)
  hth : ∀ v z, th (ac v z) = T.af v (th z)
  rg : ∀ y, y ∈ Set.range i ↔ ∀ v ∈ inertiaGeneratedClosedSubgroup T' V, T'.af v y = y
  uq : ∀ W : Subgroup G, W ≤ V → IsOpen (W : Set G) → ∀ θ θ' : M →ₐ[k] T.KK,
    (∀ v : V, (v : G) ∈ W → ∀ z, θ (ac v z) = T.af v (θ z) ∧ θ' (ac v z) = T.af v (θ' z)) → θ = θ'
attribute [instance] EmbeddedTowerLevel.iF EmbeddedTowerLevel.iA
variable {T T' : BranchedGaloisCover k G}
theorem embeddedTowerLevel_injective (L : EmbeddedTowerLevel T T') : Function.Injective L.i := (L.i : L.M →+* T'.KK).injective
theorem exists_level_element_action_compatible_key (L1 L2 : EmbeddedTowerLevel T T') (h : L2.V ≤ L1.V) (d : G) (z1 : L1.M) :
    ∃ z2, L2.i z2 = T'.af d (L1.i z1) ∧ L2.th z2 = T.af d (L1.th z1) := by
  obtain ⟨j, hj⟩ := exists_ringHom_lift_of_forall_mem_range (L2.i : L2.M →+* T'.KK) ((T'.af d : T'.KK →+* T'.KK).comp (L1.i : L1.M →+* T'.KK)) fun z => by
    show T'.af d (L1.i z) ∈ Set.range L2.i
    rw [L2.rg]
    intro v hv
    have hc : Continuous (MulAut.conj d⁻¹) := (continuous_const.mul continuous_id).mul continuous_const
    have := (L1.rg _).1 ⟨z, rfl⟩ _ (map_mem_inertiaClosure T' Function.surjective_id (tower_lift_conj T' d⁻¹) hc
      (fun w hw => L1.nm.conj_mem _ (h hw) _) v hv)
    conv_rhs => rw [← this, ← branchedGaloisCover_action_mul]
    rw [← branchedGaloisCover_action_mul]
    simp [mul_assoc]
  replace hj : ∀ z, L2.i (j z) = T'.af d (L1.i z) := hj
  let θ' : L1.M →ₐ[k] T.KK :=
    { ((T.af d⁻¹ : T.KK →+* T.KK).comp (L2.th : L2.M →+* T.KK)).comp j with
      commutes' := fun c => by
        have : j (algebraMap k _ c) = algebraMap k _ c := embeddedTowerLevel_injective L2 (by rw [hj, L1.i.commutes, L2.i.commutes, T'.lin.1])
        show T.af d⁻¹ (L2.th (j _)) = _
        rw [this, L2.th.commutes, T.lin.1] }
  have hθ : ∀ z, θ' z = T.af d⁻¹ (L2.th (j z)) := fun _ => rfl
  have e := L1.uq L2.V h L2.op L1.th θ' fun v hv z => ⟨L1.hth v z, by
    have : j (L1.ac v z) = L2.ac ⟨d * v * d⁻¹, L2.nm.conj_mem _ hv d⟩ (j z) := embeddedTowerLevel_injective L2 (by
      rw [hj, L1.hi, L2.hi, hj, ← branchedGaloisCover_action_mul, ← branchedGaloisCover_action_mul]; simp)
    rw [hθ, hθ, this, L2.hth, ← branchedGaloisCover_action_mul, ← branchedGaloisCover_action_mul]; simp [mul_assoc]⟩
  refine ⟨j z1, hj _, ?_⟩
  rw [e, hθ, ← branchedGaloisCover_action_mul]; simp
theorem existsUnique_towerMorphism_of_cofinal_levels (C : ∀ N : Subgroup G, IsOpen (N : Set G) → ∃ L : EmbeddedTowerLevel T T', L.V ≤ N) : ∃! θ, T'.Mor T θ := by
  have c2 : ∀ y y' : T'.KK, ∃ (L : EmbeddedTowerLevel T T') (z z' : L.M), L.i z = y ∧ L.i z' = y' := fun y y' => by
    obtain ⟨L, hL⟩ := C (towerStabilizer T' y ⊓ towerStabilizer T' y') ((T'.lin.2 y).inter (T'.lin.2 y'))
    obtain ⟨z, hz⟩ := (L.rg y).2 fun v _ => (hL v.2).1
    obtain ⟨z', hz'⟩ := (L.rg y').2 fun v _ => (hL v.2).2
    exact ⟨L, z, z', hz, hz'⟩
  have c1 : ∀ y : T'.KK, ∃ (L : EmbeddedTowerLevel T T') (z : L.M), L.i z = y := fun y => by
    obtain ⟨L, z, -, h, -⟩ := c2 y y
    exact ⟨L, z, h⟩
  choose Lv zz hz using c1
  let f : T'.KK → T.KK := fun y => (Lv y).th (zz y)
  have hf : ∀ (L : EmbeddedTowerLevel T T') z d y, L.i z = T'.af d y → L.th z = T.af d (f y) := fun L z d y h => by
    obtain ⟨L3, h3⟩ := C (L.V ⊓ (Lv y).V) (L.op.inter (Lv y).op)
    obtain ⟨u, a1, a2⟩ := exists_level_element_action_compatible_key L L3 (h3.trans inf_le_left) 1 z
    obtain ⟨u', b1, b2⟩ := exists_level_element_action_compatible_key (Lv y) L3 (h3.trans inf_le_right) d (zz y)
    have : u = u' := embeddedTowerLevel_injective L3 (by rw [a1, b1, hz, h]; simp)
    rw [← b2, ← this, a2]; simp
  have hf1 : ∀ (L : EmbeddedTowerLevel T T') z, f (L.i z) = L.th z := fun L z => by
    rw [hf L z 1 (L.i z) (by simp)]; simp
  have hc : ∀ c, f (algebraMap k _ c) = algebraMap k _ c := fun c => by
    rw [← (Lv 0).i.commutes, hf1, (Lv 0).th.commutes]
  let θ : T'.KK →ₐ[k] T.KK :=
    { toFun := f
      map_one' := by simpa using hc 1
      map_zero' := by simpa using hc 0
      map_mul' := fun y y' => by
        obtain ⟨L, z, z', rfl, rfl⟩ := c2 y y'
        rw [← map_mul, hf1, hf1, hf1, map_mul]
      map_add' := fun y y' => by
        obtain ⟨L, z, z', rfl, rfl⟩ := c2 y y'
        rw [← map_add, hf1, hf1, hf1, map_add]
      commutes' := hc }
  refine ⟨θ, fun d y => hf _ _ d y (hz _), fun θ' h' => AlgHom.ext fun y => ?_⟩
  have e := (Lv y).uq _ le_rfl (Lv y).op (Lv y).th (θ'.comp (Lv y).i) fun v _ z => ⟨(Lv y).hth v z, by
    simp only [AlgHom.comp_apply]
    rw [(Lv y).hi, h']⟩
  show θ' y = (Lv y).th (zz y)
  rw [e, AlgHom.comp_apply, hz]
theorem allUniqueTowerMorphism_of (F : InF) (H : ConstantDescentStatements) (hq : allQuotientTowerExists) (hu : allEquivariantEmbeddingUnique) (ht : allCurveGroupTowerProperty) : allUniqueTowerMorphism := by
  intro p _ k _ _ _ G _ _ _ _ _ _ K _ _ _ sp T T' cof st
  refine existsUnique_towerMorphism_of_cofinal_levels fun N hN => ?_
  obtain ⟨V, hVN, op, nm, Q, _, _, _, _, _, _, g, a, b, q, T1, i, sg, qc, qs, fu, qu, ke⟩ := cof N hN
  obtain ⟨T2, i2, qu2⟩ := hq k Q G T V q op qc qs
  obtain ⟨θ, hθ⟩ := ht p k Q a b K sg sp T2 T1 fu (tower_stable_quotientTower (F.ga k G) p op qs ke qu2 qu st)
  haveI : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen op).isCompact
  have om : IsOpenMap q := q.isOpenMap_of_sigmaCompact qs qc
  refine ⟨⟨V, op, nm, T1.KK, fun v => T1.af (q v), i, i2.comp θ, qu.1, fun v z => ?_, fun y => ?_, fun W hW oW t t' h => ?_⟩, hVN⟩
  · simp only [AlgHom.comp_apply]
    rw [hθ, qu2.1]
  · rw [qu.2, ke]; rfl
  · refine hu p k Q a b G sg (H.emb p k K sp).1 T1 T W (q.comp (Subgroup.inclusion hW)) t t' fu oW ?_
      fun v z => h (Subgroup.inclusion hW v) v.2 z
    convert om _ (oW.preimage continuous_subtype_val) using 1
    ext x
    exact ⟨fun ⟨w, e⟩ => ⟨_, w.2, e⟩, fun ⟨v, hv, e⟩ => ⟨⟨v, hv⟩, e⟩⟩
end ProPGrothendieck
