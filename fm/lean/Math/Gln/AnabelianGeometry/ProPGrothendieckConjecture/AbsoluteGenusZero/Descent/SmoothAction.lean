import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.FixedFieldCurve
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.EqualGenusRamification
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.FixedField
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.EquivariantFixedFields
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.ExtensionAndLimit
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.CurveTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.GeometricQuotientTowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.BranchPointsConstantExtension

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField
theorem tower_descends_of_faithful {p : ℕ} [Fact p.Prime] {k k' Q N : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k']
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] [Field N] [Algebra k N]
    (hp : p ≠ 2) (hk : Nonempty (k' →+* PadicAlgCl p)) {P : Set ℕ} (U : BranchedGaloisCover k' Q) (ty : TowerLevels₃.TowerHasGroupType p P U) (ι : k →+* k') (J : N →+* U.KK) (af : Q →* RingAut N) (x : N)
    (hc : ∀ c, J (algebraMap k N c) = algebraMap k' _ (ι c)) (he : ∀ d z, J (af d z) = U.af d (J z)) (hi : Function.Injective af)
    (hx : fx k' U.af ⊤ = k'⟮J x⟯) (ha : Algebra.IsAlgebraic k⟮x⟯ N) :
    ∃ l c r, TowerLevels₃.TowerHasGroupType p P (⟨N, af, l, hi, c, r⟩ : BranchedGaloisCover k Q) ∧ TowerLevels₃.PlaceStabilizers k af = TowerLevels₃.PlaceStabilizers k' U.af := by
  classical
  have fi : ∀ d z, af d z = z ↔ U.af d (J z) = J z := fun d z => by rw [← he]; exact J.injective.eq_iff.symm
  have lin : ProfiniteSurfaceGroupLocal.Lin k af := ⟨fun d c => (fi d _).2 (by rw [hc, U.lin.1]), fun z => by simp only [fi]; exact U.lin.2 _⟩
  have gen : adjoin k' (Set.range J) = ⊤ := by
    have le : fx k' U.af ⊤ ≤ adjoin k' (Set.range J) := hx ▸ adjoin.mono _ _ _ (by simp)
    have := tower_isGalois_fixedField_top U
    refine eq_top_iff.2 fun z _ => ?_
    have e := InfiniteGalois.fixedField_fixingSubgroup (extendScalars le)
    refine (mem_extendScalars le).1 (e.le fun σ => ?_)
    obtain ⟨d, -, hd⟩ := ((ga_holds₂ k' Q U).2.1 ⊤ isOpen_univ).2.2 σ.1.toRingEquiv fun y hy => σ.1.commutes ⟨y, hy⟩
    obtain rfl : d = 1 := (injective_iff_map_eq_one _).1 hi d (RingEquiv.ext fun y => (fi d y).2
      (hd ▸ σ.2 ⟨J y, (mem_extendScalars le).2 (subset_adjoin _ _ ⟨y, rfl⟩)⟩))
    exact RingEquiv.congr_fun (hd.trans (map_one _)) z
  have tr : Transcendental k' (J x) := fun a => by
    obtain ⟨y, hy, t⟩ := gal_tr U.curveCondition.choose_spec
    rw [hx] at hy
    have := isAlgebraic_adjoin_simple a.isIntegral
    exact t (isAlgebraic_iff.1 (this.1 ⟨y, hy⟩))
  have c := constantExtensionLinearDisjoint_holds₂ k k' ι N U.KK J x hc gen ha tr
  have e : fx k af ⊤ = k⟮x⟯ := by
    refine le_antisymm (fun z hz => ((constantExtension_subfield k k' ι _ _ J c _).1 z).1 ?_) (adjoin.mono _ _ _ ?_)
    · have : J z ∈ k'⟮J x⟯ := hx ▸ subset_adjoin _ _ fun d hd => (fi d z).1 ((TowerLevels₃.mem_fx_iff lin.1).1 hz d hd)
      exact adjoin.mono _ _ _ (Set.singleton_subset_iff.2 (Set.mem_image_of_mem J (mem_adjoin_simple_self k x))) this
    · rintro _ rfl d hd
      exact (fi d _).2 ((TowerLevels₃.mem_fx_iff U.lin.1).1 (hx ▸ mem_adjoin_simple_self k' _) d hd)
  have t0 : Transcendental k x := fun a => tr (a.ringHom_of_comp_eq ι J ι.injective (RingHom.ext fun c => (hc c).symm))
  have curveCondition : ∃ n, IsFunctionFieldOfGenus k (fx k af ⊤) n := by
    rw [e]
    have φ := RatFunc.algEquivOfTranscendental x t0
    exact ⟨_, (TowerLevels₃.gn_iff_of_surjective φ.toAlgHom φ.surjective).1 ⟨_, inferInstance, inferInstance, rfl⟩⟩
  have := FreeGroupTowers.nonempty_place_of_genus curveCondition.choose_spec
  obtain ⟨g, hg⟩ := FreeGroupTowers.exists_place_restriction_meetsBranchOrbits_image c (rational_residue_of_isAlgebraic k N x ha) (Rs_tower_of_rationalResidueOfAlgebraic k' Q (rational_residue_of_isAlgebraic k') U) lin U.lin hi he
  obtain ⟨S, hS⟩ := U.ram
  let T : BranchedGaloisCover k Q := ⟨N, af, lin, hi, curveCondition, _, hg S hS⟩
  have ex : T.Ext ι U J := ⟨hc, he, gen⟩
  refine ⟨lin, curveCondition, T.ram, ty.imp (fun ⟨n, a, b, s, f⟩ => ⟨n, a, b, s, ((glu_holds₂ k k' Q ι T T U U J J ex ex).2.2.2.2 n).2 f⟩) fun ⟨r, s, m⟩ => ⟨r, s, (FreeGroupTowers.largestTower_iff_of_constantExtension ex r).2 m⟩,
    (TowerLevels₃.curveTower_CM TowerLevels₃.fx_holds₂ TowerLevels₃.gs_holds₂ p k' Q hp hk k U.KK T U.af U.lin U.inj fun V n hn => ?_).2.symm⟩
  obtain ⟨J', c', -⟩ := (constantExtension_subfield k k' ι _ _ J c (fx k af V)).2
  exact (constantExtensionFixedField_holds k k' Q ι _ _ J c af U.af lin U.lin.1 he).2 V ▸ constantExtension_genus k k' ι _ _ J' c' n hn
theorem curve_group_of_smooth_action {p : ℕ} [Fact p.Prime] {K k Q E F N : Type} [Field K] [Field k] [CharZero k] [IsAlgClosed k] [Algebra K k] [Algebra.IsAlgebraic K k]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [Field F] [Algebra (PadicAlgCl p) F] [IsAlgClosed F] [Field N] [Algebra k N] (hp : p ≠ 2) (sp : IsSubPadic p K)
    {j : Q →* E} {π : E →* (k ≃ₐ[K] k)} {κ : E →* MulAut Q} (ex : TowerLevels₃.IsGaloisExtensionBy j π κ) (sj : Function.Surjective π) {𝓘 : Set (Set Q)} {M : IntermediateField (PadicAlgCl p) F} {C}
    {h : Ge M →* Q} (m : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p {p} 𝓘 M C h) (ι : k →+* PadicAlgCl p) (J : N →+* F) (Φ : E →* RingAut N) (x : N) (sl : TowerLevels₃.IsSmoothSemilinearAction₂ π Φ)
    (hc : ∀ c, J (algebraMap k N c) = algebraMap _ F (ι c)) (he : ∀ s z, J (Φ (j (h s)) z) = s.1 (J z)) (hi : Function.Injective (Φ.comp j))
    (hx : M ≤ (PadicAlgCl p)⟮J x⟯) (fx' : ∀ s : Ge M, s.1 (J x) = J x) (ha : Algebra.IsAlgebraic k⟮x⟯ N) : SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} 𝓘 j π := by
  let k' := algebraicClosure (PadicAlgCl p) F
  have : CharZero k' := charZero_of_injective_algebraMap (algebraMap (PadicAlgCl p) _).injective
  have : IsAlgClosed k' := IsAlgClosure.isAlgClosed (PadicAlgCl p)
  have i : Nonempty (k' →+* PadicAlgCl p) := ⟨(IsAlgClosed.lift (R := PadicAlgCl p) (M := PadicAlgCl p) (S := k')).toRingHom⟩
  obtain ⟨-, ⟨U, e, r⟩, b⟩ := ProSigmaSurfaceGroups.res_main _ F M C m.1 {p} Q h m.2.1 m.2.2.1 m.2.2.2.1.ge
  obtain ⟨ty, rfl⟩ := (TowerLevels₃.curveTower_F0 p {p} _ F Q M C h hp rfl i m.1 m.2.1 m.2.2.1 m.2.2.2.1.ge U e r).1 𝓘 m
  have ie : Function.Injective e := e.toRingHom.injective
  choose f hf using fun z => (r.1 (J z)).2 fun s hs => by rw [← he, hs, map_one, map_one]; rfl
  let J1 : N →+* U.KK :=
    { toFun := f
      map_one' := ie (by simp [hf])
      map_mul' := fun x y => ie (by simp [hf])
      map_zero' := ie (by simp [hf])
      map_add' := fun x y => ie (by simp [hf]) }
  have hJ : ∀ z, e (J1 z) = J z := hf
  have hx' : fx k' U.af ⊤ = k'⟮J1 x⟯ := by
    refine le_antisymm (fun z hz => ?_) (adjoin.mono _ _ _ ?_)
    · have u : CurvesBelowTowersStatements.GeometricFunctionField M ≤ k'⟮J1 x⟯.map e := by
        rw [adjoin_map, Set.image_singleton, hJ]
        have v : (PadicAlgCl p)⟮J x⟯ ≤ k'⟮J x⟯.restrictScalars (PadicAlgCl p) := adjoin_simple_le_iff.2 (mem_adjoin_simple_self k' _)
        exact adjoin_le_iff.2 fun y hy => v (hx hy)
      obtain ⟨y, hy, q⟩ := u ((b U e r).1.le ⟨z, hz, rfl⟩)
      exact ie q ▸ hy
    · rintro _ rfl d -
      obtain ⟨s, rfl⟩ := m.2.2.1 d
      exact ie (by rw [r.2, hJ, fx'])
  obtain ⟨l, c, a, t, s⟩ := tower_descends_of_faithful hp i U ty ((algebraMap _ k').comp ι) J1 (Φ.comp j) x (fun c => ie (by rw [hJ, hc, e.commutes]; rfl))
    (fun d z => ie (by obtain ⟨s, rfl⟩ := m.2.2.1 d; rw [hJ, r.2, hJ]; exact he s z)) hi hx' ha
  exact s ▸ TowerLevels₃.curveTower_FN TowerLevels₃.curveTower_F0 p k Q hp ⟨ι⟩ K E j π κ sp ex sj {p} _ Φ t sl rfl
end ProPGrothendieck.AbsoluteGenusZero
