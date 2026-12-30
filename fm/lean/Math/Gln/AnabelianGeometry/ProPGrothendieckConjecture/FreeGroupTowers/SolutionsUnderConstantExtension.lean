import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.BranchPointsConstantExtension

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
section
variable {k k' Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k']
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {r : ℕ}

omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
example : (∀ (T : BranchedGaloisCover k Q) (U : BranchedGaloisCover k' Q) (J : T.KK →+* U.KK) (ι : k →+* k'),
    (∀ c, J (algebraMap k _ c) = algebraMap k' _ (ι c)) → (∀ d z, U.af d (J z) = J (T.af d z)) →
    (∀ y, y ∈ adjoin k' (Set.range J)) →
    ((∀ (P : Place k' U.KK) d, d ≠ 1 → ¬ ProfiniteSurfaceGroupLocal.MapsPlaceTo U.af d P P) ↔ ∀ (O : Place k T.KK) d, d ≠ 1 → ¬ ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d O O) ∧
    (Max U r ↔ Max T r) ∧
    (∀ L, Sol U r L → (∀ L', Sol U r L' → L' = L) → ∃ T1 θ, Max T1 r ∧ T1.Mor T θ) ∧
    ∀ (T1 : BranchedGaloisCover k Q) θ, T1.Mor T θ → Max T1 r → Sol U r (adjoin k' (J '' θ.fieldRange))) ↔ FreeTowerConstantExtension k k' Q r := by
  have n1 : ∀ {k : Type} [Field k] [CharZero k] [IsAlgClosed k] (T : BranchedGaloisCover k Q),
      (∀ (O : Place k T.KK) d, d ≠ 1 → ¬ ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d O O) ↔ Unr T := fun T => forall₂_congr fun _ _ => not_imp_not
  constructor
  · intro h ι T U J e
    obtain ⟨a, b, c, d⟩ := h T U J ι e.cst (fun d z => (e.eqv d z).symm) fun y => e.gen ▸ trivial
    refine ⟨b.symm, by rw [← n1, ← n1, a], ?_, fun ⟨L, h1, h2⟩ => ?_⟩
    · rintro _ ⟨T1, θ, h1, h2, rfl⟩
      exact d T1 θ h2 h1
    · obtain ⟨T1, θ, h3, h4⟩ := c L h1 h2
      exact ⟨_, T1, θ, h3, h4, rfl⟩
  · intro h T U J ι e1 e2 e3
    obtain ⟨a, b, c, d⟩ := h ι T U J ⟨e1, fun d z => (e2 d z).symm, eq_top_iff.2 fun y _ => e3 y⟩
    refine ⟨by rw [n1, n1, b], a.symm, fun L h1 h2 => ?_, fun T1 θ h1 h2 => c _ ⟨T1, θ, h2, h1, rfl⟩⟩
    obtain ⟨_, T1, θ, h3, h4, -⟩ := d ⟨L, h1, h2⟩
    exact ⟨T1, θ, h3, h4⟩

variable {ι : k →+* k'} {T : BranchedGaloisCover k Q} {U : BranchedGaloisCover k' Q} {J : T.KK →+* U.KK} (hE : T.Ext ι U J)
include hE

theorem solution_adjoin_of_solution (K1 : IntermediateField k T.KK) (h : Sol T r K1) : Sol U r (adjoin k' (J '' K1)) := by
  have hB := bcx_holds k k' Q
  have hG := glu_holds₂ k k' Q
  obtain ⟨T1, θ, hF, hM, rfl⟩ := h
  obtain ⟨U1, J1, hE1⟩ := hB ι T1
  have key := fun (t : T1.KK →+* T.KK) (ht : ∀ c, t (algebraMap k _ c) = algebraMap k _ c) =>
    (hG ι T T1 U U1 J J1 hE hE1).1 t (RingEquiv.refl _) (RingEquiv.refl _) ht fun _ => rfl
  obtain ⟨t, ⟨h1, h2⟩, -⟩ := key θ.toRingHom θ.commutes
  let θ' : U1.KK →ₐ[k'] U.KK := ⟨t, h2⟩
  refine ⟨U1, θ', (largestTower_iff_of_constantExtension hE1 r).1 hF, fun d z => ?_, ?_⟩
  · have hu := (key (θ.toRingHom.comp (T1.af d).toRingHom) fun c => by
      show θ (T1.af d _) = _
      rw [T1.lin.1, θ.commutes]).unique (y₁ := t.comp (U1.af d).toRingHom) (y₂ := (U.af d).toRingHom.comp t)
      ⟨fun w => by
        show t (U1.af d (J1 w)) = _
        rw [← hE1.eqv, h1]; rfl, fun c => by
        show t (U1.af d _) = _
        rw [U1.lin.1, h2]⟩
      ⟨fun w => by
        show U.af d (t (J1 w)) = J (θ (T1.af d w))
        rw [h1, hM, hE.eqv]; rfl, fun c => by
        show U.af d (t _) = _
        rw [h2, U.lin.1]⟩
    exact DFunLike.congr_fun hu z
  · rw [AlgHom.fieldRange_eq_map, ← hE1.gen, adjoin_map]
    congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨θ w, ⟨w, rfl⟩, (h1 w).symm⟩
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨J1 w, ⟨w, rfl⟩, h1 w⟩

theorem solution_descends_of_unique (hT : FreeSolutionsMoveAlongTwist k' Q r) (h : ∃! K1, Sol U r K1) : ∃ K1, Sol T r K1 := by
  classical
  have hGN := gn_holds₂ k
  have hGA' := ga_holds₂ k' Q
  have hG := glu_holds₂ k k' Q
  have hX := kex_holds k k' Q
  have hA := finiteOrbitsTranscendenceOne_holds k Q
  have hS := rational_residue_of_isAlgebraic k
  obtain ⟨K1, ⟨U1, θ, hF, hM, hR⟩, hu⟩ := h
  have hθ : Function.Injective θ := θ.toRingHom.injective
  have hm : ∀ y, y ∈ K1 ↔ ∃ w, θ w = y := fun y => by rw [← hR]; rfl
  have hK : ∀ (σ : k' ≃+* k') τ, U.LiesOverWithActionFixing σ τ 1 ∅ → ∀ z ∈ K1, τ z ∈ K1 := fun σ τ h z hz => by
    obtain ⟨K2, h2, h3⟩ := hT U σ τ 1 ∅ K1 h ⟨U1, θ, hF, hM, hR⟩
    rw [← hu K2 h2]; exact (h3 z).2 hz
  have lev := dn_level hGA' hG hE K1 hK
  let K0 : IntermediateField k T.KK := (K1.toSubfield.comap J).toIntermediateField fun c => by
    show J _ ∈ K1
    rw [hE.cst]; exact K1.algebraMap_mem _
  have hK0 : ∀ z, z ∈ K0 ↔ J z ∈ K1 := fun _ => Iff.rfl
  have st : ∀ d, ∀ z ∈ K0, T.af d z ∈ K0 := fun d z hz => by
    obtain ⟨w, hw⟩ := (hm _).1 ((hK0 z).1 hz)
    rw [hK0, hE.eqv, ← hw, ← hM]
    exact (hm _).2 ⟨_, rfl⟩
  have st' : ∀ d z, T.af d z ∈ K0 ↔ z ∈ K0 := fun d z => ⟨fun h => by
    have := st d⁻¹ _ h
    rwa [← RingAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, RingAut.one_apply] at this, st d z⟩
  let af : Q →* RingAut K0 :=
    { toFun := fun d => dn_res K0 (T.af d) (st' d)
      map_one' := RingEquiv.ext fun z => Subtype.ext (by show T.af 1 z.1 = z.1; rw [map_one]; rfl)
      map_mul' := fun d e => RingEquiv.ext fun z => Subtype.ext (by
        show T.af (d * e) z.1 = T.af d (T.af e z.1); rw [map_mul]; rfl) }
  have haf : ∀ d z, (af d z).1 = T.af d z.1 := fun _ _ => rfl
  choose f hf using fun z : K0 => (hm _).1 ((hK0 z.1).1 z.2)
  let J1 : K0 →+* U1.KK :=
    { toFun := f
      map_one' := hθ (by simp [hf])
      map_mul' := fun x y => hθ (by simp [hf])
      map_zero' := hθ (by simp [hf])
      map_add' := fun x y => hθ (by simp [hf]) }
  have hJ : ∀ z, θ (J1 z) = J z.1 := hf
  have he : ∀ d z, J1 (af d z) = U1.af d (J1 z) := fun d z => hθ (by rw [hJ, hM, hJ, haf, hE.eqv])
  have hg : adjoin k' (Set.range J1) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    let V : Subgroup Q := (MulAction.stabilizer (RingAut U.KK) (θ w)).comap U.af
    have h1 := lev V (U.lin.2 (θ w)) (θ w) ((hm _).2 ⟨w, rfl⟩) fun d hd => hd
    have h2 : adjoin k' (J '' {z | J z ∈ K1 ∧ ∀ d ∈ V, T.af d z = z}) ≤ (adjoin k' (Set.range J1)).map θ := by
      rw [adjoin_le_iff]
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨J1 ⟨z, hz.1⟩, subset_adjoin k' _ ⟨_, rfl⟩, hJ _⟩
    obtain ⟨w', hw', e⟩ := h2 h1
    rwa [← hθ e]
  have hC := constant_extension_of_subfield (hX ι T U J hE) K0 θ J1 hJ hg
  have lin : ProfiniteSurfaceGroupLocal.Lin k af := ⟨fun d c => Subtype.ext (T.lin.1 d c), fun z => by
    convert T.lin.2 z.1 using 3
    exact Subtype.ext_iff⟩
  have inj : Function.Injective af := by
    rw [injective_iff_map_eq_one]
    intro d hd
    refine U1.inj ?_
    rw [map_one]
    have h1 : adjoin k' (Set.range J1) ≤ fx k' U1.af (Subgroup.zpowers d) := by
      refine adjoin.mono _ _ _ ?_
      rintro _ ⟨z, rfl⟩ e ⟨m, rfl⟩
      simp only
      rw [← he, map_zpow, hd, one_zpow]; rfl
    ext w
    exact ((hGA' U1).1 _ w).1 (h1 (by rw [hg]; trivial)) d (Subgroup.mem_zpowers d)
  obtain ⟨-, hfx, hal⟩ := hA K0 af lin
  have curveCondition : ∃ m, IsFunctionFieldOfGenus k (fx k af ⊤) m := by
    obtain ⟨m, hm0⟩ := T.curveCondition
    have hs : ∀ z : fx k af ⊤, (K0.val.comp (fx k af ⊤).val) z ∈ (fx k T.af ⊤).toSubalgebra := fun z =>
      subset_adjoin k _ fun d hd => congrArg Subtype.val ((hfx ⊤ z.1).1 z.2 d hd)
    let j : fx k af ⊤ →ₐ[k] fx k T.af ⊤ := (K0.val.comp (fx k af ⊤).val).codRestrict _ hs
    obtain ⟨m', -, h, -⟩ := (hGN _ (fx k af ⊤) m hm0).2 j fun hb => by
      obtain ⟨x, hx⟩ := exists_nonconstant_of_genus U1.curveCondition.choose_spec
      have h1 := lev ⊤ isOpen_univ (θ x.1) ((hm _).2 ⟨_, rfl⟩) fun d hd => by
        rw [← hM, ((hGA' U1).1 _ x.1).1 x.2 d hd]
      have h2 : adjoin k' (J '' {z | J z ∈ K1 ∧ ∀ d ∈ (⊤ : Subgroup Q), T.af d z = z}) ≤ ⊥ := by
        rw [adjoin_le_iff]
        rintro _ ⟨z, hz, rfl⟩
        have h3 : j ⟨⟨z, hz.1⟩, (hfx ⊤ _).2 fun d hd => Subtype.ext (hz.2 d hd)⟩ ∈ (⊥ : IntermediateField k _) :=
          hb ▸ ⟨_, rfl⟩
        obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 h3
        have h4 : algebraMap k T.KK c = z := congrArg Subtype.val hc
        exact IntermediateField.mem_bot.2 ⟨ι c, by rw [← h4, hE.cst]⟩
      obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 (h2 h1)
      exact hx c (Subtype.ext (hθ ((θ.commutes c).trans hc)))
    exact ⟨m', h⟩
  have hRs : AllPlacesRational k K0 := by
    obtain ⟨m, h⟩ := curveCondition
    obtain ⟨x, -, -, hx⟩ := hal m h
    exact hS K0 x hx
  have := nonempty_place_of_genus curveCondition.choose_spec
  obtain ⟨g, hg'⟩ := exists_place_restriction_meetsBranchOrbits_image hC hRs (Rs_tower_of_rationalResidueOfAlgebraic k' Q (rational_residue_of_isAlgebraic k') U1) lin U1.lin inj he
  let T1 : BranchedGaloisCover k Q :=
    { KK := K0, af := af, lin := lin, inj := inj, curveCondition := curveCondition
      ram := ⟨_, hg' _ U1.ram.choose_spec⟩ }
  have hE1 : T1.Ext ι U1 J1 := ⟨hC.cst, he, hg⟩
  exact ⟨_, T1, K0.val, (largestTower_iff_of_constantExtension hE1 r).2 hF, fun _ _ => rfl, rfl⟩
end

theorem allConstantExtension_of_allTowerTwist (hT : allTowerTwist) : allConstantExtension := fun _ _ _ _ k' _ _ _ G _ _ _ _ _ _ r _ _ _ _ e =>
  ⟨largestTower_iff_of_constantExtension e r, unramified_iff_of_constantExtension e, solution_adjoin_of_solution e, solution_descends_of_unique e (hT k' G r)⟩
end ProPGrothendieck.FreeGroupTowers
