import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.ConstantExtensionStabilizers.Main
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.EqualGenusRamification


noncomputable section

namespace ProPGrothendieck.AbsoluteGenusZero
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField

theorem type_and_stabilizers_constant_extension_atEveryPrime {p : ℕ} [Fact p.Prime] {k k' Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k']
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    (hp : 2 ≤ p) (hk : Nonempty (k' →+* PadicAlgCl p)) {P : Set ℕ} (T : BranchedGaloisCover k Q) (U : BranchedGaloisCover k' Q) (ty : TowerLevels₃.TowerHasGroupTypeAtEveryPrime p P T) (ι : k →+* k') (J : T.KK →+* U.KK)
    (hc : ∀ c, J (algebraMap k _ c) = algebraMap k' _ (ι c)) (he : ∀ d z, J (T.af d z) = U.af d (J z))
    (le : fx k' U.af ⊤ ≤ adjoin k' (Set.range J)) : TowerLevels₃.TowerHasGroupTypeAtEveryPrime p P U ∧ TowerLevels₃.PlaceStabilizers k' U.af = TowerLevels₃.PlaceStabilizers k T.af := by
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
    (TowerLevels₃.curveTower_CM_atEveryPrime TowerLevels₃.fx_holds₂ TowerLevels₃.gs_holds₂ p k' Q hp hk k U.KK T U.af U.lin U.inj fun V n hn => ?_).2⟩
  obtain ⟨J', c', -⟩ := (constantExtension_subfield k k' ι _ _ J c (fx k T.af V)).2
  exact (constantExtensionFixedField_holds k k' Q ι _ _ J c T.af U.af T.lin U.lin.1 he).2 V ▸ constantExtension_genus k k' ι _ _ J' c' n hn

end ProPGrothendieck.AbsoluteGenusZero
