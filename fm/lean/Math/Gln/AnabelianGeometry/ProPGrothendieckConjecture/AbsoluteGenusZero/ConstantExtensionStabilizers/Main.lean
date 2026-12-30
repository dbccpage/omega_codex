import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CappedLevelSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.MapSubspace
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Descent.SmoothAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalFibres.PlacesBaseChange

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField
theorem exists_algebraMap_eq_of_isAlgebraic₃ {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] {x : K} (h : IsAlgebraic k x) : ∃ c, algebraMap k K c = x :=
  h.isIntegral.mem_range_algebraMap_of_minpoly_splits (K := k) (IsAlgClosed.splits _)
section
variable {k k' K F : Type} [Field k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k'] [Field K] [Algebra k K] [IsAlgClosed K] [Field F] [Algebra k' F] [IsAlgClosed F]
  {ι : k →+* k'} {J : K →+* F} (hJ : ∀ c, J (algebraMap k K c) = algebraMap k' F (ι c)) {M : IntermediateField k K} {M' : IntermediateField k' F} {C C₀}
  (c : Cv M C) (c' : Cv M' C₀) (e : M' = adjoin k' (J '' M))
include hJ c c' e
theorem exists_continuous_surjective_restriction₂ : ∃ r : Ge M' →* Ge M, Continuous r ∧ Function.Surjective r ∧ ∀ u z, J ((r u).1 z) = u.1 (J z) := by
  have : CharZero k := ι.charZero
  have := c.2.2.2.1
  have := c'.2.2.2.1
  obtain ⟨x, ht⟩ : ∃ x : M, Transcendental k' (J x) := by
    by_contra hn
    have : Algebra.IsAlgebraic k' M' := e ▸ isAlgebraic_adjoin (by
      rintro _ ⟨w, hw, rfl⟩
      exact (not_not.1 fun h => hn ⟨⟨w, hw⟩, h⟩ : IsAlgebraic _ _).isIntegral)
    exact zero_ne_one (trdeg_eq_zero.symm.trans c'.2.1)
  have hx : Transcendental k x.1 := fun h => ht (h.ringHom_of_comp_eq ι J ι.injective (RingHom.ext fun c => (hJ c).symm))
  have hK : Algebra.trdeg k K = 1 := by rw [← trdeg_add_eq k M, c.2.1, trdeg_eq_zero, add_zero]
  obtain ⟨r0, hc, hr⟩ := exists_continuous_restriction_hom ((J.comp (algebraMap M K)).codRestrict M' fun z => e ▸ subset_adjoin _ _ ⟨z, z.2, rfl⟩) J fun _ => rfl
  refine ⟨(r0.comp (Ge M').subtype).codRestrict _ fun u => algEquiv_mem_geometricGroup_of_isAlgClosed M _, (hc.comp continuous_subtype_val).subtype_mk _, fun s => ?_, fun u z => hr u.1 z⟩
  obtain ⟨u, hu⟩ := exists_algEquiv_extending ι J hJ M M' e x.1 (isAlgebraic_adjoin_of_trdeg_eq_one hK _ hx) ht s.1
  exact ⟨⟨u, algEquiv_mem_geometricGroup_of_isAlgClosed M' u⟩, Subtype.ext (AlgEquiv.ext fun z => J.injective ((hr u z).trans (hu z).symm))⟩
theorem exists_places_over_cusps (P : Set ℕ) {r : Ge M' →* Ge M} (hc : Continuous r) (hs : Function.Surjective r) (hr : ∀ u z, J ((r u).1 z) = u.1 (J z)) :
    ∃ C', Cv M' C' ∧ ∀ u ∈ NuS M' C' P, r u ∈ NuS M C P := by
  have := c.2.2.2.1
  have := c'.2.2.2.1
  have h1 : Algebra.trdeg k' F = 1 := by rw [← trdeg_add_eq k' M', c'.2.1, trdeg_eq_zero, add_zero]
  let j : M →+* M' := (J.comp (algebraMap M K)).codRestrict M' fun z => e ▸ subset_adjoin _ _ ⟨z, z.2, rfl⟩
  refine ⟨⋃ A ∈ C, {W | (∀ a, algebraMap k' M' a ∈ W) ∧ W.comap j = A ∧ ∃ x, x ∉ A}, ⟨c'.1, c'.2.1, c'.2.2.1, this, c.2.2.2.2.biUnion fun A _ => ?_⟩, fun u hu => ?_⟩
  · rcases Set.eq_empty_or_nonempty {W : ValuationSubring M' | (∀ a, algebraMap k' M' a ∈ W) ∧ W.comap j = A ∧ ∃ x, x ∉ A} with q | ⟨W, a, rfl, x, hx⟩
    · rw [q]; exact Set.finite_empty
    refine (NodalFibres.finite_poles_of_nonconstant h1 c'.1 (j x) fun o => hx ?_).subset fun W' ⟨a', b, _⟩ => ⟨a', fun o => hx (b ▸ o)⟩
    obtain ⟨d, hd⟩ := exists_algebraMap_eq_of_isAlgebraic₃ o
    have : algebraMap k' M' d = j x := Subtype.ext hd
    show j x ∈ W
    exact this ▸ a d
  refine Subgroup.mem_sInf.2 fun U ⟨h1, h2, h3, h4⟩ => ?_
  refine Subgroup.mem_sInf.1 hu (U.comap r) ⟨h1.comap r, h2.preimage hc, by rwa [Subgroup.index_comap_of_surjective _ hs], fun V hV n s hs => ?_⟩
  have key : ∀ z, J z ∈ V → (r s).1 z - z = 0 ∨ J ((r s).1 z - z)⁻¹ ∉ V := fun z hz => by
    have := hs _ hz
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, ← hr, ← map_sub, map_eq_zero, ← map_inv₀] at this
    exact this
  by_cases h : V.comap J = ⊤
  · have ht : ∀ z, J z ∈ V := fun z => (h ▸ ValuationSubring.mem_top z : z ∈ V.comap J)
    have : r s = 1 := Subtype.ext (AlgEquiv.ext fun z => sub_eq_zero.1 ((key z (ht z)).resolve_right fun h => h (ht _)))
    simp [this]
  · refine h4 (V.comap J) ⟨h, fun x hx => ?_⟩ (fun o => n (Set.mem_biUnion o ⟨fun a => hV.2 _ (isAlgebraic_algebraMap a), rfl,
      not_forall.1 fun o => h (valuationSubring_eq_top_of_isAlgebraic (V.comap J) o)⟩)) _ fun z hz => ?_
    · obtain ⟨c, rfl⟩ := exists_algebraMap_eq_of_isAlgebraic₃ hx
      change J _ ∈ V
      rw [hJ]
      exact hV.2 _ (isAlgebraic_algebraMap _)
    · rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]
      exact key z hz
end
theorem type_and_stabilizers_constant_extension {p : ℕ} [Fact p.Prime] {k k' Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k']
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    (hp : p ≠ 2) (hk : Nonempty (k' →+* PadicAlgCl p)) {P : Set ℕ} (T : BranchedGaloisCover k Q) (U : BranchedGaloisCover k' Q) (ty : TowerLevels₃.TowerHasGroupType p P T) (ι : k →+* k') (J : T.KK →+* U.KK)
    (hc : ∀ c, J (algebraMap k _ c) = algebraMap k' _ (ι c)) (he : ∀ d z, J (T.af d z) = U.af d (J z))
    (le : fx k' U.af ⊤ ≤ adjoin k' (Set.range J)) : TowerLevels₃.TowerHasGroupType p P U ∧ TowerLevels₃.PlaceStabilizers k' U.af = TowerLevels₃.PlaceStabilizers k T.af := by
  have gen : adjoin k' (Set.range J) = ⊤ := by
    have := tower_isGalois_fixedField_top U
    refine eq_top_iff.2 fun z _ => ?_
    have e := InfiniteGalois.fixedField_fixingSubgroup (extendScalars le)
    refine (mem_extendScalars le).1 (e.le fun σ => ?_)
    obtain ⟨d, -, hd⟩ := ((ga_holds₂ k' Q U).2.1 ⊤ isOpen_univ).2.2 σ.1.toRingEquiv fun y hy => σ.1.commutes ⟨y, hy⟩
    obtain rfl : d = 1 := (injective_iff_map_eq_one _).1 T.inj d (RingEquiv.ext fun y => J.injective ((he d y).trans
      (hd ▸ σ.2 ⟨J y, (mem_extendScalars le).2 (subset_adjoin _ _ ⟨y, rfl⟩)⟩)))
    exact RingEquiv.congr_fun (hd.trans (map_one _)) z
  have ex : T.Ext ι U J := ⟨hc, he, gen⟩
  have c := kex_holds k k' Q ι T U J ex
  refine ⟨ty.imp (fun ⟨n, a, b, s, f⟩ => ⟨n, a, b, s, ((glu_holds₂ k k' Q ι T T U U J J ex ex).2.2.2.2 n).1 f⟩) fun ⟨r, s, m⟩ => ⟨r, s, (FreeGroupTowers.largestTower_iff_of_constantExtension ex r).1 m⟩,
    (TowerLevels₃.curveTower_CM TowerLevels₃.fx_holds₂ TowerLevels₃.gs_holds₂ p k' Q hp hk k U.KK T U.af U.lin U.inj fun V n hn => ?_).2⟩
  obtain ⟨J', c', -⟩ := (constantExtension_subfield k k' ι _ _ J c (fx k T.af V)).2
  exact (constantExtensionFixedField_holds k k' Q ι _ _ J c T.af U.af T.lin U.lin.1 he).2 V ▸ constantExtension_genus k k' ι _ _ J' c' n hn

theorem markedGroupConstantExtension_holds : MarkedGroupConstantExtension := by
  intro p _ Ω K F Q _ _ _ _ _ _ _ _ _ _ _ ι J M M' C h 𝓘 hp hJ m c' e
  have : CharZero Ω := ι.charZero
  let k := algebraicClosure Ω K
  let k' := algebraicClosure (PadicAlgCl p) F
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap Ω _).injective
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed Ω
  have : CharZero k' := charZero_of_injective_algebraMap (algebraMap (PadicAlgCl p) _).injective
  have : IsAlgClosed k' := IsAlgClosure.isAlgClosed (PadicAlgCl p)
  have i : k' →+* PadicAlgCl p := (IsAlgClosed.lift (R := PadicAlgCl p) (M := PadicAlgCl p) (S := k')).toRingHom
  let ι' : k →+* k' := (J.comp (algebraMap k K)).codRestrict k' fun z => mem_algebraicClosure_iff.2
    ((mem_algebraicClosure_iff.1 z.2).ringHom_of_comp_eq ι J ι.injective (RingHom.ext fun c => (hJ c).symm))
  obtain ⟨r, rc, rs, hr⟩ := exists_continuous_surjective_restriction₂ hJ m.1 c' e
  obtain ⟨C', cv, nu⟩ := exists_places_over_cusps hJ m.1 c' e {p} rc rs hr
  have a1 : Continuous (h.comp r) := m.2.1.comp rc
  have a2 : Function.Surjective (h.comp r) := m.2.2.1.comp rs
  have a3 : NuS M' C' {p} ≤ (h.comp r).ker := fun u hu => m.2.2.2.1.ge (nu u hu)
  obtain ⟨-, ⟨T, t, R⟩, -⟩ := ProSigmaSurfaceGroups.res_main _ K M C m.1 {p} Q h m.2.1 m.2.2.1 m.2.2.2.1.ge
  obtain ⟨ty, rfl⟩ := (TowerLevels₃.curveTower_F0 p {p} _ K Q M C h hp rfl ⟨i.comp ι'⟩ m.1 m.2.1 m.2.2.1 m.2.2.2.1.ge T t R).1 𝓘 m
  obtain ⟨-, ⟨U, u, S⟩, b⟩ := ProSigmaSurfaceGroups.res_main _ F M' C' cv {p} Q _ a1 a2 a3
  have ie : Function.Injective u := u.toRingHom.injective
  choose f hf using fun z => (S.1 (J (t z))).2 fun s hs => by rw [← hr, (R.1 _).1 ⟨z, rfl⟩ _ hs]
  let J1 : T.KK →+* U.KK :=
    { toFun := f
      map_one' := ie (by simp [hf])
      map_mul' := fun x y => ie (by simp [hf])
      map_zero' := ie (by simp [hf])
      map_add' := fun x y => ie (by simp [hf]) }
  have h1 : ∀ z, u (J1 z) = J (t z) := hf
  obtain ⟨ty', sb⟩ := type_and_stabilizers_constant_extension hp ⟨i⟩ T U ty ι' J1 (fun c => ie (by rw [h1, t.commutes, u.commutes]; rfl))
    (fun d z => ie (by obtain ⟨s, rfl⟩ := a2 d; rw [S.2, h1, h1, ← hr]; exact congrArg J (R.2 _ z))) fun z hz => by
      have w : CurvesBelowTowersStatements.GeometricFunctionField M' ≤ (adjoin k' (Set.range J1)).map u := by
        have v : M' ≤ ((adjoin k' (Set.range J1)).map u).restrictScalars (PadicAlgCl p) := e ▸ adjoin_le_iff.2 (by
          rintro _ ⟨y, hy, rfl⟩
          obtain ⟨x, rfl⟩ := (R.1 y).2 fun s _ => s.1.commutes ⟨y, hy⟩
          exact ⟨J1 x, subset_adjoin _ _ ⟨x, rfl⟩, h1 x⟩)
        exact adjoin_le_iff.2 v
      obtain ⟨y, hy, q⟩ := w ((b U u S).1.le ⟨z, hz, rfl⟩)
      exact ie q ▸ hy
  obtain ⟨D, hD⟩ := (TowerLevels₃.curveTower_F0 p {p} _ F Q M' C' _ hp rfl ⟨i⟩ cv a1 a2 a3 U u S).2
    (Subgroup.Normal.map inferInstance _ fun s => ⟨⟨s, algEquiv_mem_geometricGroup_of_isAlgClosed M' s⟩, rfl⟩) ty'
  exact ⟨r, D, hr, sb ▸ hD⟩
end ProPGrothendieck.AbsoluteGenusZero
