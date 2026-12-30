import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.LevelCurveFamily

noncomputable section
namespace ProPGrothendieck.ProSigmaFreeGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.ProSigmaSurfaceGroups (exists_surjective_restrict_mulAut fam_fix exists_lift_restrict_of_range_stable fam_pin)
variable {p : ℕ} [Fact p.Prime] {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Group Q] [TopologicalSpace Q]

theorem exists_mor_factor_of_equivariant {D : Type} [Group D] [TopologicalSpace D] {T : BranchedGaloisCover k Q} {V : Subgroup Q} {r : V →* D} (hr : Function.Surjective r)
    {W U : BranchedGaloisCover k D} {w : W.KK →ₐ[k] T.KK} (hw : Quo T V r W w) {J : U.KK →ₐ[k] T.KK}
    (hJ : ∀ v z, J (U.af (r v) z) = T.af v (J z)) : ∃ a, U.Mor W a ∧ w.comp a = J := by
  have iw : Function.Injective w := (w : W.KK →+* T.KK).injective
  have m : ∀ z, J z ∈ w.range := fun z => (hw.2 _).2 fun v hv => by
    rw [← hJ, show r v = 1 from hv, map_one]; rfl
  let a : U.KK →ₐ[k] W.KK := (AlgEquiv.ofInjective w iw).symm.toAlgHom.comp (J.codRestrict w.range m)
  have ha : ∀ z, w (a z) = J z := fun z =>
    congrArg Subtype.val ((AlgEquiv.ofInjective w iw).apply_symm_apply ⟨J z, m z⟩)
  refine ⟨a, fun d z => iw ?_, AlgHom.ext ha⟩
  obtain ⟨v, rfl⟩ := hr d
  rw [ha, hw.1, ha, hJ]

variable [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]

variable (p) in
structure largestTowerOfLevel (T : BranchedGaloisCover k Q) (V : Subgroup Q) (n : ℕ) where
  F : Type
  [i1 : Group F]
  [i2 : TopologicalSpace F]
  [i3 : IsTopologicalGroup F]
  [i4 : CompactSpace F]
  [i5 : T2Space F]
  [i6 : TotallyDisconnectedSpace F]
  q : V →* F
  up : ProfiniteSurfaceGroupLocal.Up p V q
  fr : Fr p F n
  S : BranchedGaloisCover k F
  mx : FreeGroupTowers.Max S n
  j : S.KK →ₐ[k] T.KK
  hj : ∀ v z, j (S.af (q v) z) = T.af v (j z)
  st : ∀ σ τ κ B, T.LiesOverWithActionFixing σ τ κ B → (∀ d, κ d ∈ V ↔ d ∈ V) → ∀ y, τ y ∈ Set.range j ↔ y ∈ Set.range j
attribute [instance] largestTowerOfLevel.i1 largestTowerOfLevel.i2 largestTowerOfLevel.i3 largestTowerOfLevel.i4 largestTowerOfLevel.i5 largestTowerOfLevel.i6

theorem nonempty_largestTowerOfLevel (lv : aLV) {P : Set ℕ} {r : ℕ} (fq : IsFreeProSigmaOfRank p P Q r) (hι : Nonempty (k →+* Qb p)) (T : BranchedGaloisCover k Q)
    (al : EveryFreeLevelHasCurve p r T) {V : Subgroup Q} (hV : IsOpen (V : Set Q)) (nV : V.Normal) :
    Nonempty (largestTowerOfLevel p T V (rk V r)) := by
  obtain ⟨⟨F, _, _, _, _, _, _, q, up⟩, u2⟩ := ProfiniteSurfaceGroupLocal.largest_proL_quotient_holds p Q V hV
  obtain ⟨fr, -⟩ := lv p P Q F r fq V q hV nV up
  obtain ⟨T1, i, hi⟩ := allQuotientTowerExists_holds k F Q T V q hV up.1 up.2.1
  obtain ⟨_, S, θ, mx, mo, rfl⟩ := al F V q T1 i hV nV up hi
  refine ⟨{ F := F, q := q, up := up, fr := fr, S := S, mx := mx, j := i.comp θ,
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
    obtain ⟨K2, s2, h2⟩ := allTowerTwist_holds k F _ T1 _ _ _ _ _ o1 ⟨S, θ, mx, mo, rfl⟩
    rw [aUNQ_holds_free p k F _ fr hι T1 _ _ s2 ⟨S, θ, mx, mo, rfl⟩] at h2
    have ij : Function.Injective i := (i : T1.KK →+* T.KK).injective
    refine ⟨fun ⟨z, hz⟩ => ?_, fun ⟨z, hz⟩ => ?_⟩
    · obtain ⟨w, rfl⟩ := (hτ y).1 ⟨_, hz⟩
      obtain ⟨x, hx⟩ := (h2 w).1 ⟨z, ij (hz.trans (hψ w).symm)⟩
      exact ⟨x, congrArg i hx⟩
    · obtain ⟨x, hx⟩ := (h2 (θ z)).2 ⟨z, rfl⟩
      exact ⟨x, (congrArg i hx).trans ((hψ _).trans (congrArg τ hz))⟩

theorem largestTowerOfLevel_range_subset {K : Type} [Field K] [Algebra K k] [Algebra.IsAlgebraic K k] (sp : IsSubPadic p K) {T : BranchedGaloisCover k Q} (st : T.SmallAutomorphismsLiftToTowers p T K (Tr p))
    {V V' : Subgroup Q} (hV : IsOpen (V : Set Q)) (hV' : IsOpen (V' : Set Q)) (le : V' ≤ V) {n n' : ℕ}
    (L : largestTowerOfLevel p T V n) (L' : largestTowerOfLevel p T V' n') : Set.range L.j ⊆ Set.range L'.j := by
  classical
  have hι := (inH.emb p k K sp).1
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
  have rm : ∀ v, v ∈ r.ker ↔ L.q (Subgroup.inclusion le v) = 1 := fun v => Subtype.ext_iff
  have hk : L'.q.ker ≤ r.ker := fun v hv => by
    obtain ⟨w, hw, e⟩ := u5 V' L'.F L'.q le hV' L'.up ⟨v, hv, rfl⟩
    rw [rm, ← show w = Subgroup.inclusion le v from Subtype.ext e]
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
  obtain ⟨⟨T', e, he⟩, hm⟩ := allTowerRestriction_holds p k L.F n L.fr hι r0.range L.S hD
  have cf : Cof p T' := (allFreeTowerIsLargest_holds p k r0.range _ ((allFreeProPSchreier_holds p L.F n L.fr).2.2 _ hD) hι T' ((hm T' e he).1 L.mx)).1
  obtain ⟨W, w, hw⟩ := allQuotientTowerExists_holds k r0.range Q T V' r hV' rc rs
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
  have tho : ∀ (X : BranchedGaloisCover k r0.range) (I : X.KK →ₐ[k] T.KK), (∀ v z, I (X.af (r v) z) = T.af v (I z)) →
      (∀ τ : RingAut T.KK, (∀ y, τ y ∈ Set.range L'.j ↔ y ∈ Set.range L'.j) →
        (∀ y, (∀ v ∈ r.ker, T.af v (τ y) = τ y) ↔ ∀ v ∈ r.ker, T.af v y = y) → ∀ y, τ y ∈ Set.range I ↔ y ∈ Set.range I) →
      ∃! θ, T'.Mor X θ := fun X I hI rI => main_leaves.2.2.2.2.2.1 p k r0.range K sp X T' cf (by
    intro B B'
    obtain ⟨B0, h0⟩ := exists_finset_mem_openSubgroup_iff_fixes (inF.ga k Q) T hV
    obtain ⟨B1, h1⟩ := exists_finset_mem_openSubgroup_iff_fixes (inF.ga k Q) T hV'
    obtain ⟨c, hc⟩ := st ((B.image I ∪ B'.image J') ∪ (B0 ∪ B1)) ∅
    refine ⟨c, fun σ hσ => ?_⟩
    obtain ⟨τ, -, κ, o, -, -⟩ := hc σ hσ
    have kV := fam_pin h0 o (Finset.subset_union_left.trans Finset.subset_union_right)
    have kV' := fam_pin h1 o (Finset.subset_union_right.trans Finset.subset_union_right)
    obtain ⟨κV, sj, hκ⟩ := exists_surjective_restrict_mulAut κ kV'
    obtain ⟨μ, -, hμ⟩ := u4 κ ((inF.ga k Q T).2.2.1 _ _ _ _ o) kV
    have kk : ∀ v, κV v ∈ r.ker ↔ v ∈ r.ker := fun v => by
      rw [rm, rm, hμ (Subgroup.inclusion le v) _ (hκ v), map_eq_one_iff _ μ.injective]
    obtain ⟨ν, hν⟩ := exists_mulAut_descend_of_ker_iff r rs κV sj kk
    obtain ⟨ψ, o1, -⟩ := exists_lift_restrict_of_range_stable rs hI o hκ hν (rI τ (L'.st _ _ _ _ o kV') (fam_fix o sj hκ kk)) B fun z hz =>
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz))
    obtain ⟨ψ', o2, -⟩ := exists_lift_restrict_of_range_stable rs hJ' o hκ hν (fun y => by rw [rJ', L.st _ _ _ _ o kV]) B' fun z hz =>
        Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz))
    exact ⟨ψ, ψ', ν, o1, o2, trivial⟩)
  obtain ⟨θ, hθ, -⟩ := tho U J hJ fun τ a b y => by rw [rJ, rJ, a, b]
  obtain ⟨a, ma, ea⟩ := exists_mor_factor_of_equivariant rs hw hJ'
  obtain ⟨b, mb, eb⟩ := exists_mor_factor_of_equivariant rs hw (J := J.comp θ) fun v z => (congrArg J (hθ _ z)).trans (hJ v _)
  have E := (tho W w hw.1 fun τ _ b y => by rw [hw.2, hw.2, b]).unique ma mb
  rw [← rJ', ← ea, E, eb]
  rintro _ ⟨z, rfl⟩
  exact ⟨_, rfl⟩

example (P : Set ℕ) (r : ℕ) (K : Type) [Field K] [Algebra K k] [Algebra.IsAlgebraic K k] :
    (∀ T : BranchedGaloisCover k Q, IsFreeProSigmaOfRank p P Q r ∧ IsSubPadic p K ∧ T.SmallAutomorphismsLiftToTowers p T K (fun _ _ => True) ∧ EveryFreeLevelHasCurve p r T →
      ∃ Z : OpenNormalSubgroup Q → Set T.KK, (∀ V V', V' ≤ V → Z V ⊆ Z V') ∧ (∀ V d, Set.MapsTo (T.af d) (Z V) (Z V)) ∧ ∀ V,
        ∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : IsTopologicalGroup F) (_ : CompactSpace F) (_ : T2Space F)
          (_ : TotallyDisconnectedSpace F) (U : BranchedGaloisCover k F) (θ : U.KK →ₐ[k] T.KK) (q : V.toSubgroup →* F), Z V = Set.range θ ∧
          (∀ v : V.toSubgroup, θ ∘ U.af (q v) = T.af v ∘ θ) ∧ ProfiniteSurfaceGroupLocal.Up p V.toSubgroup q ∧ FreeGroupTowers.Max U (V.toSubgroup.index * (r - 1) + 1)) ↔
    ProSigmaFreeGroups.ProSigmaFreeFamilyExists p P k Q r K := by
  refine ⟨fun H fq sp T st al => ?_, fun H T ⟨fq, sp, st, al⟩ => ?_⟩
  · obtain ⟨Z, a, b, c⟩ := H T ⟨fq, sp, st, al⟩
    choose F _ _ _ _ _ _ U θ q e hq up mx using c
    have m : ∀ V y, y ∈ (θ V).fieldRange ↔ y ∈ Z V := fun V y => by rw [e]; rfl
    exact ⟨fun V => (θ V).fieldRange, fun V' V le y hy => (m _ _).2 (a V V' le ((m _ _).1 hy)), fun V =>
      ⟨fun d z hz => (m _ _).2 (b V d ((m _ _).1 hz)), F V, _, _, inferInstance, inferInstance, inferInstance, inferInstance,
        q V, U V, θ V, up V, mx V, rfl, fun v z => congrFun (hq V v) z⟩⟩
  · obtain ⟨Z, a, b⟩ := H fq sp T st al
    refine ⟨fun V => Z V, fun V V' le => a le, fun V d z hz => (b V).1 d z hz, fun V => ?_⟩
    obtain ⟨F, _, _, _, _, _, _, q, U, θ, up, mx, e, hq⟩ := (b V).2
    exact ⟨F, _, _, ‹_›, ‹_›, ‹_›, ‹_›, U, θ, q, (congrArg SetLike.coe e).symm.trans θ.coe_fieldRange, fun v => funext (hq v), up, mx⟩

theorem allProSigmaFreeFamilyExists_of_levels (lv : aLV) : ProSigmaFreeGroups.allProSigmaFreeFamilyExists := by
  intro p _ P k _ _ _ Q _ _ _ _ _ _ r K _ _ _ fq sp T st al
  let L := fun V : OpenNormalSubgroup Q => (nonempty_largestTowerOfLevel lv fq (inH.emb p k K sp).1 T al V.isOpen' V.isNormal').some
  refine ⟨fun V => (L V).j.fieldRange, fun V' V le y hy => largestTowerOfLevel_range_subset sp st V.isOpen' V'.isOpen' le (L V) (L V') hy, fun V =>
    ⟨fun d z hz => ?_, (L V).F, _, _, inferInstance, inferInstance, inferInstance, inferInstance,
      (L V).q, (L V).S, (L V).j, (L V).up, (L V).mx, rfl, (L V).hj⟩⟩
  have nV := V.isNormal'
  exact ((L V).st _ _ _ _ (tower_lift_conj T d) (fun x => ⟨fun h => by simpa [mul_assoc] using nV.conj_mem' _ h d,
    fun h => nV.conj_mem _ h d⟩) z).2 hz
end ProPGrothendieck.ProSigmaFreeGroups
