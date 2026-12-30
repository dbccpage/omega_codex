import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.TowerGaloisTheory
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.PlaceOrbits

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal

section
variable {k KK G : Type} [Field k] [Field KK] [Algebra k KK] [Group G] {af : G →* RingAut KK}

theorem quo_app (f g : G) (z : KK) : af (f * g) z = af f (af g z) := by rw [map_mul]; rfl

theorem quo_can (f : G) (z : KK) : af f⁻¹ (af f z) = z := by rw [← quo_app, inv_mul_cancel, map_one]; rfl

theorem quo_can' (f : G) (z : KK) : af f (af f⁻¹ z) = z := by rw [← quo_app, mul_inv_cancel, map_one]; rfl

theorem quo_mv (h : ∀ f c, af f (algebraMap k KK c) = algebraMap k KK c) (f : G) (O : Place k KK) :
    ∃ O' : Place k KK, MapsPlaceTo af f O O' := by
  refine ⟨⟨O.1.comap (af f⁻¹ : KK →+* KK), fun c => ?_, fun e => O.2.2 (top_unique fun z _ => ?_)⟩, fun z => ?_⟩
  · show af f⁻¹ _ ∈ O.1
    rw [h]; exact O.2.1 c
  · have : af f z ∈ O.1.comap (af f⁻¹ : KK →+* KK) := by rw [e]; trivial
    have h2 : af f⁻¹ (af f z) ∈ O.1 := this
    rwa [quo_can] at h2
  · show _ ↔ af f⁻¹ (af f z) ∈ O.1
    rw [quo_can]

theorem quo_mul {f g : G} {O O' O'' : Place k KK} (h : MapsPlaceTo af g O O') (h' : MapsPlaceTo af f O' O'') : MapsPlaceTo af (f * g) O O'' :=
  fun z => by rw [quo_app]; exact (h z).trans (h' _)

theorem quo_inv {f : G} {O O' : Place k KK} (h : MapsPlaceTo af f O O') : MapsPlaceTo af f⁻¹ O' O :=
  fun z => by rw [h, quo_can']

theorem quo_mem (h : ∀ f c, af f (algebraMap k KK c) = algebraMap k KK c) (V : Subgroup G) (z : KK) :
    z ∈ fx k af V ↔ ∀ d ∈ V, af d z = z := by
  let L : IntermediateField k KK :=
    { carrier := {z | ∀ d ∈ V, af d z = z}
      mul_mem' := fun ha hb d hd => by rw [map_mul, ha d hd, hb d hd]
      add_mem' := fun ha hb d hd => by rw [map_add, ha d hd, hb d hd]
      algebraMap_mem' := fun c d _ => h d c
      inv_mem' := fun x hx d hd => by rw [map_inv₀, hx d hd] }
  exact ⟨fun hz => (IntermediateField.adjoin_le_iff (T := L)).2 (fun _ h => h) hz, fun hz => IntermediateField.subset_adjoin _ _ hz⟩

theorem quo_act {Q : Type} [Group Q] (q : G →* Q) (hs : Function.Surjective q) (L : IntermediateField k KK)
    (hL : ∀ z, z ∈ L ↔ ∀ v ∈ q.ker, af v z = z) : ∃ bf : Q →* RingAut L, ∀ v z, (bf (q v) z).1 = af v z.1 := by
  have hm : ∀ (v : G) (z : L), af v z.1 ∈ L := fun v z => (hL _).2 fun n hn => by
    have := (hL _).1 z.2 _ ((inferInstance : q.ker.Normal).conj_mem' n hn v)
    rw [quo_app, quo_app] at this
    rw [← quo_can' (af := af) v (af n _), this]
  let φ : G →* RingAut L :=
    { toFun := fun v =>
        { toFun := fun z => ⟨_, hm v z⟩
          invFun := fun z => ⟨_, hm v⁻¹ z⟩
          left_inv := fun z => Subtype.ext (quo_can v z.1)
          right_inv := fun z => Subtype.ext (quo_can' v z.1)
          map_mul' := fun x y => Subtype.ext (map_mul (af v) x.1 y.1)
          map_add' := fun x y => Subtype.ext (map_add (af v) x.1 y.1) }
      map_one' := RingEquiv.ext fun z => Subtype.ext (by show af 1 z.1 = z.1; rw [map_one]; rfl)
      map_mul' := fun f g => RingEquiv.ext fun z => Subtype.ext (quo_app f g z.1) }
  have hk : q.ker ≤ φ.ker := fun n hn => RingEquiv.ext fun z => Subtype.ext ((hL _).1 z.2 n hn)
  refine ⟨q.liftOfSurjective hs ⟨φ, hk⟩, fun v z => ?_⟩
  rw [MonoidHom.liftOfRightInverse_comp_apply]
  rfl
end

variable {k G Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Group Q] [TopologicalSpace Q]

theorem quo_fix' (T : BranchedGaloisCover k G) (N : Subgroup G) (hN : IsClosed (N : Set G)) (v : G)
    (h : ∀ z, (∀ d ∈ N, T.af d z = z) → T.af v z = z) : v ∈ N := by
  obtain ⟨d, hd, e⟩ := exists_mem_closed_subgroup_eq_of_fixes T.lin.2 N hN (T.af v) h
  exact T.inj e ▸ hd

theorem quo_fix (T : BranchedGaloisCover k G) {V : Subgroup G} (hV : IsOpen (V : Set G)) (N : Subgroup V) (hN : IsClosed (N : Set V)) (v : V)
    (h : ∀ z, (∀ d ∈ N, T.af d z = z) → T.af v z = z) : v ∈ N := by
  obtain ⟨d, hd, e⟩ := quo_fix' T (N.map V.subtype) ((V.isClosed_of_isOpen hV).isClosedMap_subtype_val _ hN) v
    fun z hz => h z fun d hd => hz _ ⟨d, hd, rfl⟩
  exact Subtype.ext e ▸ hd

section
variable {T : BranchedGaloisCover k G} {V : Subgroup G} {q : V →* Q} {L : Type} [Field L] [Algebra k L] {bf : Q →* RingAut L}
  {i : L →ₐ[k] T.KK} (hs : Function.Surjective q) (he : ∀ v z, i (bf (q v) z) = T.af v (i z))
  (hr : ∀ y, y ∈ Set.range i ↔ ∀ v ∈ q.ker, T.af v y = y)
include hs he

omit [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace Q] in
theorem quo_cst (d : Q) (c : k) : bf d (algebraMap k L c) = algebraMap k L c := by
  obtain ⟨v, rfl⟩ := hs d
  apply i.injective
  show i _ = i _
  rw [he, AlgHom.commutes, T.lin.1]

theorem quo_lin [T2Space Q] (hV : IsOpen (V : Set G)) (hc : Continuous q) : Lin k bf := by
  refine ⟨quo_cst hs he, fun z => ?_⟩
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen hV).isCompact
  rw [← (hc.isClosedMap.isQuotientMap hc hs).isOpen_preimage]
  convert (T.lin.2 (i z)).preimage (continuous_subtype_val (p := (· ∈ V))) using 1
  ext v
  show bf (q v) z = z ↔ T.af v (i z) = i z
  rw [← he]
  exact (i.injective.eq_iff).symm

include hr

theorem quo_inj [T2Space Q] (hV : IsOpen (V : Set G)) (hc : Continuous q) : Function.Injective bf := by
  rw [injective_iff_map_eq_one]
  intro d hd
  obtain ⟨v, rfl⟩ := hs d
  refine quo_fix T hV q.ker (isClosed_singleton.preimage hc) v fun z hz => ?_
  obtain ⟨y, rfl⟩ := (hr z).2 hz
  rw [← he, hd]; rfl

omit [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace Q] in
theorem map_fixedField_eq_fixedField_comap (W : Subgroup Q) : (fx k bf W).map i = fx k T.af ((W.comap q).map V.subtype) := by
  ext y
  rw [tower_mem_fixedField_iff, IntermediateField.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩ _ ⟨v, hv, rfl⟩
    exact (he v z).symm.trans (congrArg i ((quo_mem (quo_cst hs he) W z).1 hz _ hv))
  · intro h
    obtain ⟨z, rfl⟩ := (hr y).2 fun v hv => h _ ⟨v, show q v ∈ W from hv ▸ W.one_mem, rfl⟩
    refine ⟨z, (quo_mem (quo_cst hs he) W z).2 fun d hd => ?_, rfl⟩
    obtain ⟨v, rfl⟩ := hs d
    exact i.injective ((he v z).trans (h _ ⟨v, hd, rfl⟩))

omit [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace Q] in
theorem map_fixedField_top_eq_fixedField : (fx k bf ⊤).map i = fx k T.af V := by
  rw [map_fixedField_eq_fixedField_comap hs he hr, Subgroup.comap_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

omit [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace Q] in
theorem genus_fixedField_top_of_genus_fixedField (hG : GenusBasicProperties k) {n : ℕ} (h : IsFunctionFieldOfGenus k (fx k T.af V) n) : IsFunctionFieldOfGenus k (fx k bf ⊤) n := by
  let e := (((fx k bf ⊤).equivMap i).trans (IntermediateField.equivOfEq (map_fixedField_top_eq_fixedField hs he hr))).symm
  exact ((hG _ _ n h).1 (RingEquiv.refl k) e.toRingEquiv e.commutes n).2 rfl

omit hs he in
theorem quo_orb [T2Space Q] (hV : IsOpen (V : Set G)) (hc : Continuous q) :
    (∀ P : Place k L, ∃ O : Place k T.KK, O.1.comap (i : L →+* T.KK) = P.1) ∧
    (∀ O : Place k T.KK, ∃ P : Place k L, O.1.comap (i : L →+* T.KK) = P.1) ∧
    ∀ O O' : Place k T.KK, O.1.comap (i : L →+* T.KK) = O'.1.comap (i : L →+* T.KK) ↔ ∃ n : q.ker, MapsPlaceTo T.af n.1.1 O O' := by
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen hV).isCompact
  have hk : IsClosed (q.ker : Set V) := isClosed_singleton.preimage hc
  have : CompactSpace q.ker := isCompact_iff_compactSpace.1 hk.isCompact
  exact CompactGroupGalois.compact_group_place_orbits k L q.ker T.KK ((T.af.comp V.subtype).comp q.ker.subtype) i
    ⟨fun f c => T.lin.1 _ c, fun z => (T.lin.2 z).preimage (continuous_subtype_val.comp continuous_subtype_val)⟩
    fun z => ⟨fun h => (hr z).2 fun v hv => h ⟨v, hv⟩, fun h f => (hr z).1 h f.1 f.2⟩

omit [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace Q] hs hr in
theorem quo_dn {v : V} {O O' : Place k T.KK} {P P' : Place k L} (h : O.1.comap (i : L →+* T.KK) = P.1)
    (h' : O'.1.comap (i : L →+* T.KK) = P'.1) (hm : MapsPlaceTo T.af v.1 O O') : MapsPlaceTo bf (q v) P P' := fun z => by
  rw [← h, ← h']
  show i z ∈ O.1 ↔ i _ ∈ O'.1
  rw [he]
  exact hm _

omit hs in
theorem quo_up [T2Space Q] (hV : IsOpen (V : Set G)) (hc : Continuous q) {v : V} {O O' : Place k T.KK} {P P' : Place k L}
    (h : O.1.comap (i : L →+* T.KK) = P.1) (h' : O'.1.comap (i : L →+* T.KK) = P'.1) (hm : MapsPlaceTo bf (q v) P P') :
    ∃ w : V, q w = q v ∧ MapsPlaceTo T.af w.1 O O' := by
  obtain ⟨-, h2, h3⟩ := quo_orb hr hV hc
  obtain ⟨O1, h1⟩ := quo_mv T.lin.1 v.1 O
  obtain ⟨P1, hP⟩ := h2 O1
  have h4 := quo_mul (quo_inv (quo_dn he h hP h1)) hm
  obtain ⟨n, hn⟩ := (h3 O1 O').1 (by
    rw [hP, h']
    ext z
    rw [h4 z, mul_inv_cancel, map_one]; rfl)
  exact ⟨n.1 * v, by rw [map_mul, show q n.1 = 1 from n.2, one_mul], quo_mul h1 hn⟩

theorem quo_ram [T2Space Q] (hV : IsOpen (V : Set G)) (hc : Continuous q) : ∃ S : Finset (Place k L),
    ∀ (P : Place k L) (d : Q), d ≠ 1 → MapsPlaceTo bf d P P → ∃ P0 ∈ S, ∃ f, MapsPlaceTo bf f P0 P := by
  classical
  obtain ⟨S, hS⟩ := T.ram
  obtain ⟨h1, h2, -⟩ := quo_orb hr hV hc
  choose tr htr using h2
  choose mv hmv using quo_mv T.lin.1
  have : Finite (G ⧸ V) := V.quotient_finite_of_isOpen hV
  have := Fintype.ofFinite (G ⧸ V)
  refine ⟨(S ×ˢ (Finset.univ : Finset (G ⧸ V))).image fun x => tr (mv x.2.out⁻¹ x.1), fun P d hd hm => ?_⟩
  obtain ⟨v, rfl⟩ := hs d
  obtain ⟨O, hO⟩ := h1 P
  obtain ⟨w, hw, hwm⟩ := quo_up he hr hV hc hO hO hm
  obtain ⟨O0, h0, f, hf⟩ := hS O w.1 (fun e => hd (by rw [← hw, show w = 1 from Subtype.ext e, map_one])) hwm
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul V f⁻¹
  refine ⟨_, Finset.mem_image.2 ⟨(O0, (f⁻¹ : G)), Finset.mem_product.2 ⟨h0, Finset.mem_univ _⟩, rfl⟩, q u,
    quo_dn he (htr _) hO ?_⟩
  have := quo_mul (quo_inv (hmv (((f⁻¹ : G) : G ⧸ V).out)⁻¹ O0)) hf
  rwa [inv_inv, hu, mul_inv_cancel_left, ← hu] at this
end

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem map_fixedField_top_eq_of_quotientTower {T : BranchedGaloisCover k G} {V : Subgroup G} {q : V →* Q} {T1 : BranchedGaloisCover k Q} {i : T1.KK →ₐ[k] T.KK}
    (hs : Function.Surjective q) (h : Quo T V q T1 i) : (fx k T1.af ⊤).map i = fx k T.af V := map_fixedField_top_eq_fixedField hs h.1 h.2

theorem quo_of (F : InF) : allQuotientTowerExists := by
  intro k _ _ _ Q _ _ _ _ _ _ G _ _ _ _ _ _ T V q hV hc hs
  let L := fx k (T.af.comp V.subtype) q.ker
  have hL : ∀ z, z ∈ L ↔ ∀ v ∈ q.ker, T.af v z = z := quo_mem (af := T.af.comp V.subtype) (fun f c => T.lin.1 _ c) q.ker
  obtain ⟨bf, he⟩ := quo_act (af := T.af.comp V.subtype) q hs L hL
  have he' : ∀ v z, L.val (bf (q v) z) = T.af v (L.val z) := he
  have hr : ∀ y, y ∈ Set.range L.val ↔ ∀ v ∈ q.ker, T.af v y = y := fun y =>
    Iff.trans ⟨fun ⟨z, e⟩ => e ▸ z.2, fun h => ⟨⟨y, h⟩, rfl⟩⟩ (hL y)
  obtain ⟨n, hn⟩ := ((F.ga k G T).2.1 V hV).1
  exact ⟨{ KK := L, af := bf, lin := quo_lin hs he' hV hc, inj := quo_inj hs he' hr hV hc
           curveCondition := ⟨n, genus_fixedField_top_of_genus_fixedField hs he' hr (F.gn k) hn⟩, ram := quo_ram hs he' hr hV hc }, L.val, he', hr⟩
end ProPGrothendieck
