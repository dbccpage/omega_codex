import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.EquivarianceExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.EquivariantEmbeddingUniqueness
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.InertiaGeneratedSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.OpenSubgroupRank

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.L0 (Qb)

variable {p : ℕ} [Fact p.Prime] {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} {a b : Fin g → (⊤ : Subgroup Q)}

theorem genus_level_full_tower (F : InF) (T : BranchedGaloisCover k Q) (hT : T.IsFreeOnPlacesWithGenus g) (D : Subgroup Q) (hD : IsOpen (D : Set Q)) (h : ℕ)
    (hG : IsFunctionFieldOfGenus k (fx k T.af D) h) : h + D.index = 1 + D.index * g := by
  have hfx := (F.ga k Q T).1
  let j : fx k T.af ⊤ →ₐ[k] T.KK := (fx k T.af ⊤).val
  have hj : ProfiniteSurfaceGroupLocal.Fix T.af j := fun z =>
    ⟨fun h => ⟨⟨z, (hfx ⊤ z).2 fun d _ => h d⟩, rfl⟩, by
      rintro ⟨m, rfl⟩ f
      exact (hfx ⊤ _).1 m.2 f trivial⟩
  obtain ⟨⟨i1, i2, i3, e0⟩, hfr⟩ := hT
  obtain ⟨M', _, _, _, _, _, j', i, S', hj', -, hS', hRH⟩ :=
    ProfiniteSurfaceGroupLocal.RiemannHurwitz₂.riemannHurwitzOpenSubgroup_of_place_orbits ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits k _ Q T.KK T.af j D ⊥ ∅ T.lin hj hD inferInstance bot_le
      (fun f hf => T.inj (hf.trans (map_one _).symm)) (fun O _ _ _ f hf => hfr O f hf)
  have h0 : S' = ∅ := Finset.eq_empty_of_forall_notMem fun W hW => by
    obtain ⟨_, h1, -⟩ := (hS' W).1 hW
    exact Finset.notMem_empty _ h1
  have hr : j'.fieldRange = fx k T.af D := by
    ext z
    rw [hfx, AlgHom.mem_fieldRange, ← hj' z]
    exact ⟨fun h d hd => h ⟨d, hd⟩, fun h d => h d d.2⟩
  let E : M' ≃ₐ[k] fx k T.af D := (AlgEquiv.ofInjectiveField j').trans (equivOfEq hr)
  have e1 := ((F.gn k M' _ _ ⟨_, inferInstance, inferInstance, rfl⟩).1 (RingEquiv.refl k) E.toRingEquiv
    (fun c => E.commutes c) h).1 hG
  rw [h0, e0, ← e1] at hRH
  simp only [Finset.card_empty, Nat.cast_zero, add_zero] at hRH
  have he' : (h : ℤ) + D.index = 1 + D.index * g := by linarith
  exact_mod_cast he'

theorem genus_open_subgroup_surface (hS : IsOddProPSurfaceGroup p a b) (D : Subgroup Q) (hD : IsOpen (D : Set Q)) {n : ℕ} {a' b' : Fin n → (⊤ : Subgroup D)}
    (hS' : IsOddProPSurfaceGroup p a' b') : n + D.index = 1 + D.index * g := by
  have : CompactSpace D := isCompact_iff_compactSpace.1 (D.isClosed_of_isOpen hD).isCompact
  obtain ⟨h, a1, b1, h1, he⟩ := ProcyclicUniformWeights.UniformWeights₂.exists_surfSys_genus_add_index p hS.2.1 a b hS.2.2 D hD
  have h2 := ProcyclicUniformWeights.UniformWeights₂.finrank_hc_eq_two_mul_genus p ⊤ isOpen_univ _ _ (GenusZeroAndOpenSubgroups.BetaCaseModular.surf_top p D a1 b1 h1)
  have h3 := ProcyclicUniformWeights.UniformWeights₂.finrank_hc_eq_two_mul_genus p ⊤ isOpen_univ _ _ hS'.2.2
  omega

theorem exists_fullTower_of_linear_action_extension (F : InF) (tf : ∀ d : Q, IsOfFinOrder d → d = 1) (D : Subgroup Q) (hD : IsOpen (D : Set Q)) {n : ℕ} (T1 : BranchedGaloisCover k D)
    (hT : T1.IsFreeOnPlacesWithGenus n) (he : n + D.index = 1 + D.index * g) (af : Q →* RingAut T1.KK)
    (hc : ∀ d c, af d (algebraMap k _ c) = algebraMap k _ c) (hx : af.comp D.subtype = T1.af) :
    ∃ (T0 : BranchedGaloisCover k Q) (e : T1.KK ≃ₐ[k] T0.KK), T0.IsFreeOnPlacesWithGenus g ∧ ∀ (v : D) z, e (T1.af v z) = T0.af v (e z) := by
  have : Finite (Q ⧸ D) := D.quotient_finite_of_isOpen hD
  have hi : D.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hv : ∀ v : D, af v = T1.af v := fun v => by rw [← hx]; rfl
  have key : ∀ d : Q, (∀ (m : ℕ) (v : D), (v : Q) = d ^ m → v = 1) → d = 1 := fun d h => by
    obtain ⟨m, h0, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hi d
    exact tf d (isOfFinOrder_iff_pow_eq_one.2 ⟨m, h0, congrArg Subtype.val (h m ⟨_, hm⟩ rfl)⟩)
  have hO : ∀ z, IsOpen {f : Q | af f z = z} := fun z => by
    refine Subgroup.isOpen_mono (H₁ := (towerStabilizer T1 z).map D.subtype)
      (H₂ := (MulAction.stabilizer (RingAut T1.KK) z).comap af) ?_ (hD.isOpenMap_subtype_val _ (T1.lin.2 z))
    rintro _ ⟨v, h, rfl⟩
    show af v z = z
    rw [hv]; exact h
  have hf : ∀ (O : Place k T1.KK) (d : Q), ProfiniteSurfaceGroupLocal.MapsPlaceTo af d O O → d = 1 := fun O d h => key d fun m v e => hT.2 O v (by
    have : ∀ m : ℕ, ProfiniteSurfaceGroupLocal.MapsPlaceTo af (d ^ m) O O := fun m => by
      induction m with
      | zero => intro z; simp
      | succ m ih =>
        intro z
        rw [pow_succ, map_mul]
        exact (h z).trans (ih _)
    intro z
    rw [← hv, e]; exact this m z)
  have hj : Function.Injective af := (injective_iff_map_eq_one af).2 fun d h => key d fun m v e => T1.inj (by
    rw [← hv, e, map_pow, h, one_pow, map_one])
  have hle : fx k af ⊤ ≤ fx k T1.af ⊤ := adjoin.mono _ _ _ fun z hz v _ => by rw [← hv]; exact hz _ trivial
  obtain ⟨m, -, hm, -⟩ := (F.gn k _ (fx k af ⊤) n hT.1).2 (inclusion hle) fun hb => by
    have hG : IsGalois k T1.KK := ProfiniteSurfaceGroupLocal.CompactGroupGalois.isGalois_of_isOpen_stabiliser hO fun z hz => by
      have h1 : z ∈ fx k af ⊤ := subset_adjoin _ _ fun d _ => hz d
      have h2 : inclusion hle ⟨z, h1⟩ ∈ (inclusion hle).fieldRange := ⟨_, rfl⟩
      rw [hb, mem_bot] at h2
      obtain ⟨c, h3⟩ := h2
      exact ⟨c, congrArg Subtype.val h3⟩
    obtain ⟨_, _, _, -⟩ := hT.1
    have h4 : Algebra.IsAlgebraic k (RatFunc k) := Algebra.IsAlgebraic.tower_bot k (RatFunc k) (fx k T1.af ⊤)
    exact RatFunc.transcendental_X (h4.isAlgebraic _)
  let T0 : BranchedGaloisCover k Q :=
    { KK := T1.KK, af := af, lin := ⟨hc, hO⟩, inj := hj, curveCondition := ⟨m, hm⟩
      ram := ⟨∅, fun O d hd h => absurd (hf O d h) hd⟩ }
  have h0 : T0.IsFreeOnPlacesWithGenus m := ⟨hm, hf⟩
  have h1 := genus_level_full_tower F T0 h0 D hD n (by
    show IsFunctionFieldOfGenus k (fx k af D) n
    rw [← fx_comp_subtype_top, hx]; exact hT.1)
  have h2 : m = g := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hi) (by omega)
  exact ⟨T0, AlgEquiv.refl, h2 ▸ h0, fun v z => by
    show T1.af v z = af v z
    rw [hv]⟩

omit [CharZero k] [IsAlgClosed k] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
  [TotallyDisconnectedSpace Q] in
theorem fx_comp_top_eq_range {KK V : Type} [Field KK] [Algebra k KK] [Group V] (af : Q →* RingAut KK) (φ : V →* Q) :
    fx k (af.comp φ) ⊤ = fx k af φ.range := by
  unfold fx
  congr 1
  ext z
  exact ⟨fun h _ ⟨v, e⟩ => e ▸ h v trivial, fun h d _ => h _ ⟨d, rfl⟩⟩

def fullTowerPullback {V : Type} [Group V] [TopologicalSpace V] (T : BranchedGaloisCover k Q) (hT : T.IsFreeOnPlacesWithGenus g) (φ : V →* Q) (hc : Continuous φ)
    (hi : Function.Injective φ) {h : ℕ} (hG : IsFunctionFieldOfGenus k (fx k (T.af.comp φ) ⊤) h) : BranchedGaloisCover k V where
  KK := T.KK
  af := T.af.comp φ
  lin := ⟨fun _ c => T.lin.1 _ c, fun z => (T.lin.2 z).preimage hc⟩
  inj := T.inj.comp hi
  curveCondition := ⟨h, hG⟩
  ram := ⟨∅, fun O _ hd hO => absurd (hi ((hT.2 O _ hO).trans (map_one φ).symm)) hd⟩

omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem fullTowerPullback_ful {V : Type} [Group V] [TopologicalSpace V] (T : BranchedGaloisCover k Q) (hT : T.IsFreeOnPlacesWithGenus g) (φ : V →* Q) (hc : Continuous φ)
    (hi : Function.Injective φ) {h : ℕ} (hG : IsFunctionFieldOfGenus k (fx k (T.af.comp φ) ⊤) h) : (fullTowerPullback T hT φ hc hi hG).IsFreeOnPlacesWithGenus h :=
  ⟨hG, fun O _ hO => hi ((hT.2 O _ hO).trans (map_one φ).symm)⟩

def normalCoreConjHom {Q : Type} [Group Q] (D : Subgroup Q) (d : Q) : D.normalCore →* D :=
  (Subgroup.inclusion D.normalCore_le).comp (MulAut.conjNormal d : MulAut D.normalCore).toMonoidHom

theorem coe_normalCoreConjHom_apply {Q : Type} [Group Q] (D : Subgroup Q) (d : Q) (v : D.normalCore) : (normalCoreConjHom D d v : Q) = d * v * d⁻¹ := rfl

theorem normalCoreConjHom_range {Q : Type} [Group Q] (D : Subgroup Q) (d : Q) : (normalCoreConjHom D d).range = D.normalCore.subgroupOf D := by
  ext x
  rw [Subgroup.mem_subgroupOf]
  refine ⟨?_, fun h => ⟨⟨d⁻¹ * x * d⁻¹⁻¹, D.normalCore_normal.conj_mem _ h _⟩, Subtype.ext ?_⟩⟩
  · rintro ⟨v, rfl⟩
    exact D.normalCore_normal.conj_mem _ v.2 d
  · rw [coe_normalCoreConjHom_apply]; simp [mul_assoc]

theorem exists_intertwiner_normalCoreConjHom (F : InF) (ht : allCurveGroupTowerProperty) {K : Type} [Field K] [Algebra K k] [Algebra.IsAlgebraic K k] (D : Subgroup Q) {n : ℕ}
    (T1 : BranchedGaloisCover k D) (hS : IsOddProPSurfaceGroup p a b) (sp : IsSubPadic p K) (hD : IsOpen (D : Set Q)) (he : n + D.index = 1 + D.index * g) (hT : T1.IsFreeOnPlacesWithGenus n) (d : Q)
    (hst : ∀ (B : Finset T1.KK) (N : Subgroup Q), IsOpen (N : Set Q) → ∃ c : Finset k, ∀ σ : k ≃ₐ[K] k, (∀ x ∈ c, σ x = x) →
      ∃ (τ : RingAut T1.KK) (κ : MulAut Q) (κ' : MulAut D), T1.LiesOverWithActionFixing σ τ κ' B ∧ (∀ v : D, (κ' v : Q) = κ v) ∧ d * (κ d)⁻¹ ∈ N) :
    ∃ θ : RingAut T1.KK, (∀ c, θ (algebraMap k _ c) = algebraMap k _ c) ∧
      ∀ v z, θ (T1.af (normalCoreConjHom D 1 v) z) = T1.af (normalCoreConjHom D d v) (θ z) := by
  classical
  have hV := isOpen_normalCore_of_isOpen₆ D hD
  have : CompactSpace D := isCompact_iff_compactSpace.1 (D.isClosed_of_isOpen hD).isCompact
  have : CompactSpace D.normalCore := isCompact_iff_compactSpace.1 (D.normalCore.isClosed_of_isOpen hV).isCompact
  have hW : IsOpen (D.normalCore.subgroupOf D : Set D) := hV.preimage continuous_subtype_val
  obtain ⟨h, a1, b1, h1, he1⟩ := ProcyclicUniformWeights.UniformWeights₂.exists_surfSys_genus_add_index p hS.2.1 a b hS.2.2 _ hV
  have hSV : IsOddProPSurfaceGroup p _ _ := ⟨hS.1, GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.proP_subgroup_of_isOpen p hS.2.1 hV, GenusZeroAndOpenSubgroups.BetaCaseModular.surf_top p _ a1 b1 h1⟩
  have hG : ∀ e, IsFunctionFieldOfGenus k (fx k (T1.af.comp (normalCoreConjHom D e)) ⊤) h := fun e => by
    rw [fx_comp_top_eq_range, normalCoreConjHom_range]
    refine genus_fixedField_openSubgroup_fullTower F T1 hT _ hW h ?_
    have e1 : (D.normalCore.subgroupOf D).index * D.index = D.normalCore.index := Subgroup.relIndex_mul_index D.normalCore_le
    rw [← e1] at he1
    zify at he he1 ⊢
    linear_combination he1 - ((D.normalCore.subgroupOf D).index : ℤ) * he
  have hc : ∀ e, Continuous (normalCoreConjHom D e) := fun e =>
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  have hi : ∀ e, Function.Injective (normalCoreConjHom D e) := fun e =>
    (Subgroup.inclusion_injective D.normalCore_le).comp (MulAut.conjNormal e : MulAut D.normalCore).injective
  let A : Q → BranchedGaloisCover k D.normalCore := fun e => fullTowerPullback T1 hT _ (hc e) (hi e) (hG e)
  have hA : ∀ e, (A e).IsFreeOnPlacesWithGenus h := fun e => fullTowerPullback_ful T1 hT _ (hc e) (hi e) (hG e)
  obtain ⟨θ, hθ⟩ := ht p k _ _ _ K hSV sp (A d) (A 1) (hA 1) (by
    intro (B : Finset T1.KK) (B' : Finset T1.KK)
    obtain ⟨B0, hB0⟩ := exists_finset_mem_openSubgroup_iff_fixes (F.ga k D) T1 hW
    obtain ⟨c, hc⟩ := hst (B ∪ B' ∪ B0) ((⨅ z ∈ B, towerStabilizer T1 z).map D.subtype) (hD.isOpenMap_subtype_val _ (by
      simp only [Subgroup.coe_iInf]
      exact isOpen_biInter_finset fun z _ => T1.lin.2 z))
    refine ⟨c, fun σ hσ => ?_⟩
    obtain ⟨τ, κ, κ', o, hκ, u, hu, eu⟩ := hc σ hσ
    replace eu : (u : Q) = d * (κ d)⁻¹ := eu
    have kV : ∀ x : D, κ x ∈ D.normalCore ↔ (x : Q) ∈ D.normalCore := fun x => by
      rw [← hκ, ← Subgroup.mem_subgroupOf, ← Subgroup.mem_subgroupOf, hB0, hB0]
      refine forall₂_congr fun z hz => ?_
      have e := o.2.2 z (Finset.mem_union_right _ hz)
      conv_lhs => rw [← e, ← o.2.1]
      exact τ.injective.eq_iff
    let κV : D.normalCore →* D.normalCore := ((κ : Q →* Q).comp D.normalCore.subtype).codRestrict _
      fun w => (kV ⟨w, D.normalCore_le w.2⟩).2 w.2
    have hκV : ∀ v, (κV v : Q) = κ v := fun _ => rfl
    let μ : MulAut D.normalCore := MulEquiv.ofBijective κV ⟨fun x y e => Subtype.ext (κ.injective (congrArg Subtype.val e)), fun v => by
      obtain ⟨x, hx⟩ := κ'.surjective ⟨v, D.normalCore_le v.2⟩
      have e : κ x = v := by rw [← hκ, hx]
      exact ⟨⟨x, (kV x).1 (e ▸ v.2)⟩, Subtype.ext e⟩⟩
    have hμ : ∀ v, (μ v : Q) = κ v := fun _ => rfl
    refine ⟨T1.af u * τ, τ, μ, ⟨fun c => ?_, fun v (z : T1.KK) => ?_, fun z hz => ?_⟩, ⟨o.1, fun v (z : T1.KK) => ?_, fun z hz => ?_⟩, trivial⟩
    · exact (congrArg (T1.af u) (o.1 c)).trans (T1.lin.1 _ _)
    · show T1.af u (τ (T1.af (normalCoreConjHom D d v) z)) = T1.af (normalCoreConjHom D d (μ v)) (T1.af u (τ z))
      have : u * κ' (normalCoreConjHom D d v) = normalCoreConjHom D d (μ v) * u := Subtype.ext (by
        simp only [Subgroup.coe_mul, hκ, coe_normalCoreConjHom_apply, hμ, eu, map_mul, map_inv]
        group)
      rw [o.2.1, ← branchedGaloisCover_action_mul, ← branchedGaloisCover_action_mul, this]
    · show T1.af u (τ z) = z
      rw [o.2.2 z (Finset.mem_union_left _ (Finset.mem_union_left _ hz))]
      exact Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hu z) hz
    · show τ (T1.af (normalCoreConjHom D 1 v) z) = T1.af (normalCoreConjHom D 1 (μ v)) (τ z)
      have : κ' (normalCoreConjHom D 1 v) = normalCoreConjHom D 1 (μ v) := Subtype.ext (by simp [hκ, coe_normalCoreConjHom_apply, hμ])
      rw [o.2.1, this]
    · exact o.2.2 z (Finset.mem_union_left _ (Finset.mem_union_right _ hz)))
  have hs := F.auxiliaryFullCondition k _ (A d) h _ h1.1 (hA d) ⟨A 1, θ, hA 1, hθ, rfl⟩
  refine ⟨RingEquiv.ofBijective (θ : (A 1).KK →+* (A d).KK) ⟨RingHom.injective _, fun (z : (A d).KK) => ?_⟩, θ.commutes, hθ⟩
  have : z ∈ θ.fieldRange := by rw [hs]; trivial
  exact this

theorem action_extends_of_allEquivariantEmbeddingUnique (F : InF) (_Z : PadicConstantsStatements) (H : ConstantDescentStatements) (hu : allEquivariantEmbeddingUnique) (ht : allCurveGroupTowerProperty) : OpenSubgroupActionExtends := by
  intro p _ k _ _ _ Q _ _ _ _ _ _ g a b K _ _ _ D n a' b' T1 hS sp hD hS' hT hst
  have he := genus_open_subgroup_surface hS D hD hS'
  have hV := isOpen_normalCore_of_isOpen₆ D hD
  have : CompactSpace D := isCompact_iff_compactSpace.1 (D.isClosed_of_isOpen hD).isCompact
  have hW : IsOpen (D.normalCore.subgroupOf D : Set D) := hV.preimage continuous_subtype_val
  choose θ hc hθ using fun d => exists_intertwiner_normalCoreConjHom F ht D T1 hS sp hD he hT d fun B N => hst B N d
  have uq : ∀ d (η : RingAut T1.KK), (∀ c, η (algebraMap k _ c) = algebraMap k _ c) →
      (∀ v z, η (T1.af (normalCoreConjHom D 1 v) z) = T1.af (normalCoreConjHom D d v) (η z)) → θ d = η := fun d η c1 c2 => by
    let ψ : T1.KK →ₐ[k] T1.KK :=
      { (η.trans (θ d).symm).toRingHom with
        commutes' := fun c => by
          show (θ d).symm (η _) = _
          rw [c1, RingEquiv.symm_apply_eq, hc] }
    have hψ : ∀ z, θ d (ψ z) = η z := fun z => (θ d).apply_symm_apply _
    have e := hu p k D a' b' D hS' (H.emb p k K sp).1 T1 T1 _ (D.normalCore.subgroupOf D).subtype ψ (AlgHom.id k _) hT hW
      (by rw [Subgroup.range_subtype]; exact hW) fun v z => ⟨(θ d).injective (by
        obtain ⟨w, hw⟩ : v.1 ∈ (normalCoreConjHom D 1).range := by rw [normalCoreConjHom_range]; exact v.2
        show θ d (ψ (T1.af v.1 z)) = θ d (T1.af v.1 (ψ z))
        rw [← hw, hψ, hθ, c2, hψ]), rfl⟩
    refine RingEquiv.ext fun z => ?_
    rw [← hψ, e]; rfl
  let af : Q →* RingAut T1.KK := MonoidHom.mk' θ fun d e => uq _ _
    (fun c => (congrArg (θ d) (hc e c)).trans (hc d c)) fun v z => by
      show θ d (θ e _) = T1.af _ (θ d (θ e z))
      have h1 : normalCoreConjHom D e v = normalCoreConjHom D 1 (MulAut.conjNormal e v) := Subtype.ext (by simp [coe_normalCoreConjHom_apply])
      have h2 : normalCoreConjHom D (d * e) v = normalCoreConjHom D d (MulAut.conjNormal e v) := Subtype.ext (by simp [coe_normalCoreConjHom_apply, mul_assoc])
      rw [hθ, h1, hθ, h2]
  refine exists_fullTower_of_linear_action_extension F (F.tf p Q a b hS) D hD T1 hT he af hc (MonoidHom.ext fun d => uq _ _ (T1.lin.1 d) fun v z => ?_)
  have h1 : d * normalCoreConjHom D 1 v = normalCoreConjHom D (D.subtype d) v * d := Subtype.ext (by simp [coe_normalCoreConjHom_apply])
  rw [← branchedGaloisCover_action_mul, ← branchedGaloisCover_action_mul, h1]

end ProPGrothendieck
