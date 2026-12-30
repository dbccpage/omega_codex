import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.IntermediateTheorems

noncomputable section
namespace ProPGrothendieck.ProSigmaSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Group Q] [TopologicalSpace Q]

omit [TopologicalSpace Q] in
theorem exists_surjective_restrict_mulAut {V : Subgroup Q} (κ : MulAut Q) (h : ∀ d, κ d ∈ V ↔ d ∈ V) :
    ∃ κV : V →* V, Function.Surjective κV ∧ ∀ v, (κV v : Q) = κ v :=
  ⟨((κ : Q →* Q).comp V.subtype).codRestrict V fun w => (h _).2 w.2,
    fun v => ⟨⟨κ.symm v, (h _).1 (by simp)⟩, Subtype.ext (κ.apply_symm_apply v)⟩, fun _ => rfl⟩

theorem fam_fix {T : BranchedGaloisCover k Q} {V : Subgroup Q} {N : Subgroup V} {σ τ κ B} (h : T.LiesOverWithActionFixing σ τ κ B) {κV : V →* V}
    (hs : Function.Surjective κV) (hκ : ∀ v, (κV v : Q) = κ v) (hk : ∀ v, κV v ∈ N ↔ v ∈ N) (y : T.KK) :
    (∀ v ∈ N, T.af v (τ y) = τ y) ↔ ∀ v ∈ N, T.af v y = y := by
  refine ⟨fun H v hv => τ.injective ?_, fun H v hv => ?_⟩
  · rw [h.2.1, ← hκ]; exact H _ ((hk v).2 hv)
  · obtain ⟨v, rfl⟩ := hs v
    rw [hκ, ← h.2.1, H v ((hk v).1 hv)]

theorem exists_lift_restrict_of_range_stable {D : Type} [Group D] [TopologicalSpace D] {T : BranchedGaloisCover k Q} {V : Subgroup Q} {r : V →* D} (hr : Function.Surjective r)
    {U : BranchedGaloisCover k D} {J : U.KK →ₐ[k] T.KK} (hJ : ∀ v z, J (U.af (r v) z) = T.af v (J z)) {σ τ κ B} (h : T.LiesOverWithActionFixing σ τ κ B) {κV : V →* V}
    (hκ : ∀ v, (κV v : Q) = κ v) {μ : MulAut D} (hμ : ∀ v, μ (r v) = r (κV v))
    (hτ : ∀ y, τ y ∈ Set.range J ↔ y ∈ Set.range J) (B1 : Finset U.KK) (hB : ∀ z ∈ B1, J z ∈ B) :
    ∃ ψ, U.LiesOverWithActionFixing σ ψ μ B1 ∧ ∀ z, J (ψ z) = τ (J z) := by
  obtain ⟨ψ, hψ⟩ := exists_ringAut_restrict_of_mem_range_iff (J : U.KK →+* T.KK) τ hτ
  replace hψ : ∀ z, J (ψ z) = τ (J z) := hψ
  have ij : Function.Injective J := (J : U.KK →+* T.KK).injective
  refine ⟨ψ, ⟨fun c => ij ?_, fun d z => ij ?_, fun z hz => ij ?_⟩, hψ⟩
  · rw [hψ, J.commutes, J.commutes, h.1]
  · obtain ⟨v, rfl⟩ := hr d
    rw [hψ, hμ, hJ, hJ, h.2.1, hκ, hψ]
  · rw [hψ, h.2.2 _ (hB z hz)]

theorem fam_pin {T : BranchedGaloisCover k Q} {V : Subgroup Q} {B0 : Finset T.KK} (h0 : ∀ d, d ∈ V ↔ ∀ z ∈ B0, T.af d z = z)
    {σ τ κ B} (h : T.LiesOverWithActionFixing σ τ κ B) (hB : B0 ⊆ B) (d : Q) : κ d ∈ V ↔ d ∈ V := by
  rw [h0, h0]
  refine forall₂_congr fun z hz => ?_
  have e := h.2.2 z (hB hz)
  conv_lhs => rw [← e, ← h.2.1]
  exact τ.injective.eq_iff

variable [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]

variable (p) in
structure FullTowerOfLevel (T : BranchedGaloisCover k Q) (V : Subgroup Q) (n : ℕ) where
  F : Type
  [i1 : Group F]
  [i2 : TopologicalSpace F]
  [i3 : IsTopologicalGroup F]
  [i4 : CompactSpace F]
  [i5 : T2Space F]
  [i6 : TotallyDisconnectedSpace F]
  q : V →* F
  up : ProfiniteSurfaceGroupLocal.Up p V q
  α : Fin n → (⊤ : Subgroup F)
  β : Fin n → (⊤ : Subgroup F)
  sg : IsOddProPSurfaceGroup p α β
  S : BranchedGaloisCover k F
  fu : S.IsFreeOnPlacesWithGenus n
  j : S.KK →ₐ[k] T.KK
  hj : ∀ v z, j (S.af (q v) z) = T.af v (j z)
  st : ∀ σ τ κ B, T.LiesOverWithActionFixing σ τ κ B → (∀ d, κ d ∈ V ↔ d ∈ V) → ∀ y, τ y ∈ Set.range j ↔ y ∈ Set.range j
attribute [instance] FullTowerOfLevel.i1 FullTowerOfLevel.i2 FullTowerOfLevel.i3 FullTowerOfLevel.i4 FullTowerOfLevel.i5 FullTowerOfLevel.i6

theorem nonempty_fullTowerOfLevel (lv : aLV) {P : Set ℕ} {g : ℕ} {a b : Fin g → Q} (sq : IsOddProSigmaSurfaceGroup p P a b) (hι : Nonempty (k →+* Qb p)) (T : BranchedGaloisCover k Q)
    (al : EverySurfaceLevelHasCurve p T g) {V : Subgroup Q} (hV : IsOpen (V : Set Q)) (nV : V.Normal) :
    Nonempty (FullTowerOfLevel p T V (V.index * (g - 1) + 1)) := by
  obtain ⟨⟨F, _, _, _, _, _, _, q, up⟩, u2⟩ := ProfiniteSurfaceGroupLocal.largest_proL_quotient_holds p Q V hV
  obtain ⟨-, α, β, sg, -⟩ := lv p P Q F a b sq V q hV nV up
  obtain ⟨T1, i, hi⟩ := allQuotientTowerExists_holds k F Q T V q hV up.1 up.2.1
  obtain ⟨_, S, θ, fu, mo, rfl⟩ := al F V q T1 i hV nV up hi
  refine ⟨{ F := F, q := q, up := up, α := α, β := β, sg := sg, S := S, fu := fu, j := i.comp θ,
            hj := fun v z => ?_, st := fun σ τ κ B o kV y => ?_ }⟩
  · simp only [AlgHom.comp_apply]
    rw [mo, hi.1]
  · obtain ⟨κV, sj, hκ⟩ := exists_surjective_restrict_mulAut κ kV
    obtain ⟨μ, -, hμ⟩ := (u2 F q up).2.2.2.1 κ ((inF.ga k Q T).2.2.1 _ _ _ _ o) kV
    have hμ' : ∀ v, μ (q v) = q (κV v) := fun v => (hμ v _ (hκ v)).symm
    have hτ : ∀ y, τ y ∈ Set.range i ↔ y ∈ Set.range i := fun y => by
      rw [hi.2, hi.2]
      exact fam_fix o sj hκ (fun v => by rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← hμ', map_eq_one_iff _ μ.injective]) y
    obtain ⟨ψ, o1, hψ⟩ := exists_lift_restrict_of_range_stable up.2.1 hi.1 o hκ hμ' hτ ∅ (by simp)
    obtain ⟨K2, s2, h2⟩ := (inF.twistAux₂ k F T1 _ _ _ _ o1).2 _ _ ⟨S, θ, fu, mo, rfl⟩
    rw [inQ.unq p k F α β sg hι T1 _ _ s2 ⟨S, θ, fu, mo, rfl⟩] at h2
    have ij : Function.Injective i := (i : T1.KK →+* T.KK).injective
    refine ⟨fun ⟨z, hz⟩ => ?_, fun ⟨z, hz⟩ => ?_⟩
    · obtain ⟨w, rfl⟩ := (hτ y).1 ⟨_, hz⟩
      obtain ⟨x, hx⟩ := (h2 w).1 ⟨z, ij (hz.trans (hψ w).symm)⟩
      exact ⟨x, congrArg i hx⟩
    · obtain ⟨x, hx⟩ := (h2 (θ z)).2 ⟨z, rfl⟩
      exact ⟨x, (congrArg i hx).trans ((hψ _).trans (congrArg τ hz))⟩

theorem fam_le {K : Type} [Field K] [Algebra K k] [Algebra.IsAlgebraic K k] (sp : IsSubPadic p K) {T : BranchedGaloisCover k Q} (st : T.SmallAutomorphismsLiftToTowers p T K (Tr p))
    {V V' : Subgroup Q} (hV : IsOpen (V : Set Q)) (hV' : IsOpen (V' : Set Q)) (le : V' ≤ V) {n n' : ℕ}
    (L : FullTowerOfLevel p T V n) (L' : FullTowerOfLevel p T V' n') : Set.range L.j ⊆ Set.range L'.j := by
  classical
  obtain ⟨-, -, -, u4, u5⟩ := (ProfiniteSurfaceGroupLocal.largest_proL_quotient_holds p Q V hV).2 L.F L.q L.up
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen hV).isCompact
  have : CompactSpace V' := isCompact_iff_compactSpace.1 (V'.isClosed_of_isOpen hV').isCompact
  let r0 : V' →* L.F := L.q.comp (Subgroup.inclusion le)
  have hD : IsOpen (r0.range : Set L.F) := by
    convert L.q.isOpenMap_of_sigmaCompact L.up.2.1 L.up.1 _ (hV'.preimage continuous_subtype_val) using 1
    ext x
    exact ⟨fun ⟨w, e⟩ => ⟨_, w.2, e⟩, fun ⟨v, hv, e⟩ => ⟨⟨v, hv⟩, e⟩⟩
  have : CompactSpace r0.range := isCompact_iff_compactSpace.1 (r0.range.isClosed_of_isOpen hD).isCompact
  let r : V' →* r0.range := r0.rangeRestrict
  have rs : Function.Surjective r := r0.rangeRestrict_surjective
  have rc : Continuous r := (L.up.1.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
  have rk : ∀ v, v ∈ r.ker ↔ L.q (Subgroup.inclusion le v) = 1 := fun v => Subtype.ext_iff
  have hk : L'.q.ker ≤ r.ker := fun v hv => by
    obtain ⟨w, hw, e⟩ := u5 V' L'.F L'.q le hV' L'.up ⟨v, hv, rfl⟩
    rw [rk, ← show w = Subgroup.inclusion le v from Subtype.ext e]
    exact hw
  let ρ0 : L'.F →* r0.range := L'.q.liftOfSurjective L'.up.2.1 ⟨r, hk⟩
  have hρ0 : ∀ v, ρ0 (L'.q v) = r v := fun v => L'.q.liftOfRightInverse_comp_apply _ _ _ v
  have c0 : Continuous ρ0 := by
    rw [(L'.up.1.isClosedMap.isQuotientMap L'.up.1 L'.up.2.1).continuous_iff]
    exact rc.congr fun v => (hρ0 v).symm
  obtain ⟨U, i, hi⟩ := allQuotientTowerExists_holds k r0.range L'.F L'.S ⊤ (ρ0.comp (⊤ : Subgroup L'.F).subtype) isOpen_univ
    (c0.comp continuous_subtype_val) fun x => by
      obtain ⟨v, rfl⟩ := rs x
      exact ⟨⟨L'.q v, trivial⟩, hρ0 v⟩
  obtain ⟨h, a', b', T', e, -, sg', fu', he⟩ := exists_fullTower_restrict_openSubgroup inF L.sg L.S L.fu r0.range hD
  let J : U.KK →ₐ[k] T.KK := L'.j.comp i
  let J' : T'.KK →ₐ[k] T.KK := L.j.comp e.toAlgHom
  have hJ : ∀ v z, J (U.af (r v) z) = T.af v (J z) := fun v z => by
    rw [← hρ0]
    exact (congrArg L'.j (hi.1 ⟨L'.q v, trivial⟩ z)).trans (L'.hj v _)
  have hJ' : ∀ v z, J' (T'.af (r v) z) = T.af v (J' z) := fun v z =>
    (congrArg L.j (he _ z)).trans (L.hj (Subgroup.inclusion le v) _)
  have ij : Function.Injective L'.j := (L'.j : L'.S.KK →+* T.KK).injective
  have rJ : ∀ y, y ∈ Set.range J ↔ y ∈ Set.range L'.j ∧ ∀ v ∈ r.ker, T.af v y = y := fun y => by
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨⟨_, rfl⟩, fun v hv => ?_⟩
      rw [← hJ, show r v = 1 from hv, map_one]; rfl
    · rintro ⟨⟨w, rfl⟩, H⟩
      obtain ⟨z, rfl⟩ := (hi.2 w).2 fun ⟨x, _⟩ hx => by
        obtain ⟨v, rfl⟩ := L'.up.2.1 x
        exact ij ((L'.hj v w).trans (H v ((hρ0 v).symm.trans hx)))
      exact ⟨z, rfl⟩
  have rJ' : Set.range J' = Set.range L.j := e.surjective.range_comp L.j
  obtain ⟨θ, hθ⟩ := main_leaves.2.2.2.2.1 p k r0.range a' b' K sg' sp U T' fu' (by
    intro B B'
    obtain ⟨B0, h0⟩ := exists_finset_mem_openSubgroup_iff_fixes (inF.ga k Q) T hV
    obtain ⟨B1, h1⟩ := exists_finset_mem_openSubgroup_iff_fixes (inF.ga k Q) T hV'
    obtain ⟨c, hc⟩ := st ((B.image J ∪ B'.image J') ∪ (B0 ∪ B1)) ∅
    refine ⟨c, fun σ hσ => ?_⟩
    obtain ⟨τ, -, κ, o, -, -⟩ := hc σ hσ
    have kV := fam_pin h0 o (Finset.subset_union_left.trans Finset.subset_union_right)
    have kV' := fam_pin h1 o (Finset.subset_union_right.trans Finset.subset_union_right)
    obtain ⟨κV, sj, hκ⟩ := exists_surjective_restrict_mulAut κ kV'
    obtain ⟨μ, -, hμ⟩ := u4 κ ((inF.ga k Q T).2.2.1 _ _ _ _ o) kV
    have kk : ∀ v, κV v ∈ r.ker ↔ v ∈ r.ker := fun v => by
      rw [rk, rk, hμ (Subgroup.inclusion le v) _ (hκ v), map_eq_one_iff _ μ.injective]
    obtain ⟨ν, hν⟩ := exists_mulAut_descend_of_ker_iff r rs κV sj kk
    obtain ⟨ψ, o1, -⟩ := exists_lift_restrict_of_range_stable rs hJ o hκ hν (fun y => by
      rw [rJ, rJ, L'.st _ _ _ _ o kV', fam_fix o sj hκ kk]) B fun z hz =>
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz))
    obtain ⟨ψ', o2, -⟩ := exists_lift_restrict_of_range_stable rs hJ' o hκ hν (fun y => by rw [rJ', L.st _ _ _ _ o kV]) B' fun z hz =>
        Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz))
    exact ⟨ψ, ψ', ν, o1, o2, trivial⟩)
  have E := main_leaves.2.2.1 p k r0.range a' b' Q sg' (inH.emb p k K sp).1 T' T V' r J' (J.comp θ) fu' hV'
    (by rw [MonoidHom.range_eq_top.2 rs]; exact isOpen_univ) fun v z => ⟨hJ' v z, (congrArg J (hθ _ z)).trans (hJ v _)⟩
  rw [← rJ', E]
  rintro _ ⟨z, rfl⟩
  exact ⟨_, rfl⟩

omit [Fact p.Prime] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem fam_mem {T : BranchedGaloisCover k Q} {V : Subgroup Q} {n : ℕ} (L : FullTowerOfLevel p T V n) (y : T.KK) :
    y ∈ (fx k L.S.af ⊤).map L.j ↔ y ∈ Set.range L.j ∧ ∀ v ∈ V, T.af v y = y := by
  have ij : Function.Injective L.j := (L.j : L.S.KK →+* T.KK).injective
  rw [IntermediateField.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, rfl⟩, fun v hv => (L.hj ⟨v, hv⟩ z).symm.trans (congrArg L.j ((quo_mem L.S.lin.1 _ z).1 hz _ trivial))⟩
  · rintro ⟨⟨z, rfl⟩, H⟩
    refine ⟨z, (quo_mem L.S.lin.1 _ z).2 fun d _ => ?_, rfl⟩
    obtain ⟨v, rfl⟩ := L.up.2.1 d
    exact ij ((L.hj v z).trans (H v v.2))

theorem allProSigmaSurfaceFamilyExists_of_levels (lv : aLV) : allProSigmaSurfaceFamilyExists := by
  intro p _ P k _ _ _ Q _ _ _ _ _ _ g a b K _ _ _ sq sp T st al
  let L := fun V : OpenNormalSubgroup Q => (nonempty_fullTowerOfLevel lv sq (inH.emb p k K sp).1 T al V.isOpen' V.isNormal').some
  have gn : ∀ V, IsFunctionFieldOfGenus k ((fx k (L V).S.af ⊤).map (L V).j) (V.toSubgroup.index * (g - 1) + 1) := fun V =>
    let e := (fx k (L V).S.af ⊤).equivMap (L V).j
    ((inF.gn k _ _ _ (L V).fu.1).1 (RingEquiv.refl k) e.toRingEquiv e.commutes _).2 rfl
  refine ⟨fun V => (fx k (L V).S.af ⊤).map (L V).j, ⟨fun V' V le y hy => ?_, fun V => ?_⟩, fun V hV => ?_⟩
  · rw [fam_mem] at hy ⊢
    exact ⟨fam_le sp st V.isOpen' V'.isOpen' le _ _ hy.1, fun v hv => hy.2 v (le hv)⟩
  · have nV := V.isNormal'
    have hs : ∀ d y, T.af d y ∈ Set.range (L V).j ↔ y ∈ Set.range (L V).j := fun d =>
      (L V).st _ _ _ _ (tower_lift_conj T d) fun x => ⟨fun h => by simpa [mul_assoc] using nV.conj_mem' _ h d, fun h => nV.conj_mem _ h d⟩
    refine ⟨fun d z hz => ?_, fun d => ⟨fun H => ?_, fun hd z hz => ((fam_mem _ z).1 hz).2 d hd⟩, _, le_rfl, gn V⟩
    · rw [fam_mem] at hz ⊢
      refine ⟨(hs d z).2 hz.1, fun v hv => ?_⟩
      conv_rhs => rw [← hz.2 _ (nV.conj_mem' v hv d)]
      rw [← branchedGaloisCover_action_mul, ← branchedGaloisCover_action_mul]
      simp [mul_assoc]
    · have ij : Function.Injective (L V).j := ((L V).j : (L V).S.KK →+* T.KK).injective
      obtain ⟨ψ, hψ⟩ := exists_ringAut_restrict_of_mem_range_iff ((L V).j : (L V).S.KK →+* T.KK) (T.af d) (hs d)
      replace hψ : ∀ z, (L V).j (ψ z) = T.af d ((L V).j z) := hψ
      obtain ⟨x, -, rfl⟩ := (((inF.ga k _ (L V).S).2.1 ⊤ isOpen_univ).2.2 ψ fun z hz => ij ((hψ z).trans (H _ ⟨z, hz, rfl⟩)))
      obtain ⟨u, rfl⟩ := (L V).up.2.1 x
      have h1 : ∀ z, T.af ((u : Q)⁻¹ * d) ((L V).j z) = (L V).j z := fun z => by
        rw [branchedGaloisCover_action_mul, ← hψ, (L V).hj, quo_can]
      have h2 := (lv p P Q _ a b sq _ _ V.isOpen' nV (L V).up).1 ((u : Q)⁻¹ * d) fun w w' e => (L V).S.inj
        (RingEquiv.ext fun z => ij (by
          rw [(L V).hj, e, ← h1 z, ← branchedGaloisCover_action_mul, inv_mul_cancel_right, branchedGaloisCover_action_mul, ← (L V).hj, h1]))
      exact (V.toSubgroup.mul_mem_cancel_left (inv_mem u.2)).1 h2
  · have h := gn V
    have e : V.toSubgroup.index * (g - 1) + 1 = g := by
      have := sq.2.2.1.1
      rw [hV, Subgroup.index_top]; omega
    exact (congrArg (IsFunctionFieldOfGenus k _) e).mp h
end ProPGrothendieck.ProSigmaSurfaceGroups
