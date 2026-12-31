import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.RestrictedGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.SmallLifts

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionThirdCase
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
open Classical in
theorem adjoin_eq_fixedField_iff_adjoin_image {k k' Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k'] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
    [TotallyDisconnectedSpace Q] {ι : k →+* k'} {T : BranchedGaloisCover k Q} {U : BranchedGaloisCover k' Q} {J : T.KK →+* U.KK} (e : T.Ext ι U J) (B : Finset T.KK) :
    adjoin k B = fx k T.af ⊤ ↔ adjoin k' (B.image J) = fx k' U.af ⊤ := by
  have g := glu_holds₂ k k' Q ι T T U U J J e e
  have h : adjoin k' (J '' adjoin k (B : Set T.KK)) = adjoin k' (B.image J : Set U.KK) := by
    rw [Finset.coe_image]
    refine le_antisymm (adjoin_le_iff.2 ?_) (adjoin.mono _ _ _ (Set.image_mono (subset_adjoin _ _)))
    rintro _ ⟨z, m, rfl⟩
    exact (adjoin_le_iff (T := ((adjoin k' (J '' B)).toSubfield.comap J).toIntermediateField fun c => show J _ ∈ adjoin k' (J '' B) from e.cst c ▸ IntermediateField.algebraMap_mem _ _)).2
      (fun y m => subset_adjoin k' (J '' B) ⟨y, m, rfl⟩) m
  rw [g.2.2.2.1 ⊤ isOpen_univ, ← h]
  exact ⟨fun a => a ▸ rfl, fun a => SetLike.ext fun z => by rw [← g.2.2.1, a, g.2.2.1]⟩
theorem oneFibre_UP_holds : AlgebraicClosureTransfer := by
  classical
  rintro p _ Y E _ _ _ _ _ _ j κ W - - - k _ _ _ _ _ ⟨T, B, C, fl, gn, h⟩ Ω _ _ _ i
  let _ := i.toAlgebra
  let ι : k →ₐ[W.N] Ω := IsAlgClosed.lift
  have hι : ∀ z, ι (algebraMap _ _ z) = i z := ι.commutes
  obtain ⟨U, J, e⟩ := bcx_holds k Ω Y.Q ι T
  refine ⟨U, B.image J, C.image ι, ((glu_holds₂ k Ω Y.Q ι T T U U J J e e).2.2.2.2 _).1 fl, (adjoin_eq_fixedField_iff_adjoin_image e B).1 gn, fun s a _ c m => ?_⟩
  have := W.tb.isAlgebraic_field
  have := Algebra.IsAlgebraic.trans (adjoin W.K (Set.range W.t)) W.N k
  obtain ⟨σ, hσ⟩ := exists_algEquiv_restrict_of_fixes_base₄ (K := adjoin W.K (Set.range W.t)) (ι : k →+* Ω) s fun z => by
    show s (ι (algebraMap W.N k z.1)) = ι (algebraMap W.N k z.1)
    rw [hι, m, (W.fix _).2 (adjoin.mono _ _ _ Set.subset_union_left z.2)]
  obtain ⟨τ, o⟩ := h σ.toRingEquiv a trivial (fun z n => ι.injective ((hσ z).trans (c _ (Finset.mem_image_of_mem _ n)))) fun z => ι.injective ((hσ _).trans (by
    show s (ι _) = ι _
    rw [hι, hι, m]))
  obtain ⟨τ', o', k⟩ := exists_lift_constantExtension_of_lift (glu_holds₂ k Ω Y.Q) e σ.toRingEquiv s hσ o
  exact ⟨τ', o'.1, o'.2.1, fun z n => by obtain ⟨y, l, rfl⟩ := Finset.mem_image.1 n; rw [k, o.2.2 y l]⟩
end ProPGrothendieck.OpenSubgroupCriterionThirdCase
