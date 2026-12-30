import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.RootsOfUnityStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.CoversOfLine.InertiaOutsidePoints
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.CoverRootsOfUnity.KummerCharacters

namespace AbsoluteGrothendieck.CurveGroupType.CoverRootsOfUnity
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.CurveGroupType.Cv
open AbsoluteGrothendieck.LocalLinesDensityOne (Geo)
noncomputable section

theorem relIndex_pos_of_isOpen {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] {U : Subgroup F}
    (hU : IsOpen (U : Set F)) (H : Subgroup F) : 0 < U.relIndex H := by
  have : Finite (F ⧸ U) := U.quotient_finite_of_isOpen hU
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := U.subgroupOf H))

set_option synthInstance.maxHeartbeats 200000 in
theorem coverRootsOfUnity_statement : Eps_Cut := by
  intro k _ _ _ M _ _ _ _ _ F _ _ _ _ _ _ m y D S π ζ ν U ρ n1 b cb tb x ε hy hl hD hπ hζ hν hU hC hb hx hε hγ
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have : CharZero (RatFunc k) := charZero_of_injective_algebraMap (algebraMap k (RatFunc k)).injective
  have : Algebra.IsAlgebraic (RatFunc k) (AlgebraicClosure M) := Algebra.IsAlgebraic.trans _ M _
  have : IsAlgClosure (RatFunc k) (AlgebraicClosure M) := ⟨inferInstance, this⟩
  have := CurveSurfaceGroup.isGalois_of_isAlgClosure_charZero₂ M (AlgebraicClosure M)
  have := CurveSurfaceGroup.isGalois_of_isAlgClosure_charZero₂ (RatFunc k) (AlgebraicClosure M)
  obtain ⟨h2, hS, -, a, ha, hu⟩ := hl
  obtain ⟨a', ha', hne⟩ := Finset.exists_mem_ne (show 1 < D.card from h2) a
  obtain ⟨c, rfl⟩ := (hD a).1 ha
  obtain ⟨c', rfl⟩ := (hD a').1 ha'
  obtain ⟨O0, hO0⟩ := GenusZeroProLGluing.exists_place_over_point₃ (Ω := AlgebraicClosure M) (y c)
  obtain ⟨V, hV⟩ := exists_place_comap_of_centred_at (M := M) hO0
  have hV1 := (liesOver_X_sub_C_iff_mem_nonunits hV (y c)).2 hO0.2.2
  obtain ⟨j, rfl⟩ := (hb.2 V).1 ((hS V).2 (Or.inr ⟨_, ha, hV1⟩))
  obtain ⟨γ, ⟨O, o1, o2⟩, hg⟩ := hγ j
  obtain ⟨u, hxu⟩ := hx j
  let δ : Geo k (AlgebraicClosure M) := ⟨γ.restrictScalars (RatFunc k), mem_geometricGroup_ratFunc _⟩
  have e1 : (ρ γ : F) = π δ := hC.1 γ δ fun _ => rfl
  have e2 : IsConj (π δ) (x j : F) := e1 ▸ U.subtype.map_isConj hg
  refine rootsOfUnitySystem_eq_of_isConj_pow (η := fun l : ℕ+ => algebraMap k (AlgebraicClosure M) (ε l)) (δ := δ) (i := cb j) hy hπ hζ hν
    (fun l => (hε.1 l).map_of_injective (algebraMap k (AlgebraicClosure M)).injective)
    (fun e : c = c' => hne (e ▸ rfl)) ⟨O, ⟨isAlgebraic_algebraMap _, fun s => ?_, (liesOver_X_sub_C_iff_mem_nonunits o1.1 (y c)).1 hV1⟩,
      ⟨δ.2, o1.2⟩, fun l r hr => ?_⟩
    (relIndex_pos_of_isOpen hU (Subgroup.zpowers (tb j * π (ν (cb j)) * (tb j)⁻¹))) (e2.trans (IsConj.symm ?_))
  · rw [IsScalarTower.algebraMap_apply k M (AlgebraicClosure M), ← ValuationSubring.mem_comap, o1.1]
    exact (b j).2.1 s
  · beta_reduce
    rw [IsScalarTower.algebraMap_apply k M (AlgebraicClosure M)]
    exact o2 _ l r (hu _ hV1) (by rw [hr, ← IsScalarTower.algebraMap_apply, algebraMap_ratFunc_X_sub_C])
  · refine isConj_iff.2 ⟨u * tb j, ?_⟩
    rw [hxu, cu, conj_pow, mul_inv_rev]
    simp only [mul_assoc]

end
end AbsoluteGrothendieck.CurveGroupType.CoverRootsOfUnity
