import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.TowerRestriction.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateOnTheLine.PlacesOverCusps
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.IntermediateStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.TowerRestriction.Basic

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.TowerRestriction₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.LN

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem restrictedTower_full_atEveryPrime (h : InAtEveryPrime p) (hZ : Zen_Cut_atEveryPrime p) {X Y : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {B : ArithAtEveryPrime Y} {ι : Y.F →* X.F}
    (hS : IsOpenNormalSubgroupWithCuspsAtEveryPrime A B ι) (T : Pre0AtEveryPrime A) (hF : T.Full) : (restrictedTowerAtEveryPrime h.w.w.gal hS T hF.1).Full := by
  have hM := restrictedTower_moves_iff_atEveryPrime h.w.w.gal hS T hF.1
  refine ⟨rfl, restrictedTower_tower_atEveryPrime _ hS T hF.1 hF.2.1, fun e s => ?_, fun O => ?_⟩
  · obtain ⟨c, t, hc⟩ := hS.2.2.2.2.2.2.1 e s
    obtain ⟨O, hO, hu⟩ := hF.2.2.1 c t
    refine ⟨O, fun d => by rw [hM, hO, hc], fun O1 h1 => hu O1 ?_⟩
    have h2 : ι (s * Y.x e * s⁻¹) ≠ 1 := fun k => (hZ Y).1 e (by
      simpa using (map_eq_one_iff ι hS.2.1).1 k)
    have h3 := (hM _ _ _).1 ((h1 _).2 (CoordinateOnTheLine.self_mem_cyc₅ _))
    have h4 := (hc _).1 (CoordinateOnTheLine.self_mem_cyc₅ _)
    rcases hF.2.2.2 O1 with k | ⟨c1, t1, k⟩
    · exact (h2 (k _ h3)).elim
    · have h5 := (k _).1 h3
      have h6 : Cyc (t1 * X.x c1 * t1⁻¹) = Cyc (t * X.x c * t⁻¹) :=
        le_antisymm ((TowerFormsPoints.genusZeroGroupCentreless_holds_atEveryPrime p h.w.w X c t _ h4 h2).2.1 _ h5) ((TowerFormsPoints.genusZeroGroupCentreless_holds_atEveryPrime p h.w.w X c1 t1 _ h5 h2).2.1 _ h4)
      exact h6 ▸ k
  · rcases hF.2.2.2 O with k | ⟨c, t, k⟩
    · exact Or.inl fun d hd => (map_eq_one_iff ι hS.2.1).1 (k _ ((hM _ _ _).1 hd))
    · obtain ⟨e, s, hc⟩ := hS.2.2.2.2.2.2.2 c t
      exact Or.inr ⟨e, s, fun d => by rw [hM, k, hc]⟩

theorem moves_left_self_of_right_eq_one_atEveryPrime {Y : CtxAtEveryPrime p} {B : ArithAtEveryPrime Y} (T : Pre0AtEveryPrime B) (hE : T.E = ⊤) (O : Place (Qb p) T.KK) (e : T.E)
    (he : (e : ArithSemidirectProduct₂AtEveryPrime B).right = 1) (h : ∀ z, z ∈ O.1 ↔ T.act e z ∈ O.1) : T.MapsPlaceTo₃ (e : ArithSemidirectProduct₂AtEveryPrime B).left O O := by
  have h1 : e = ⟨SemidirectProduct.inl (e : ArithSemidirectProduct₂AtEveryPrime B).left, mem_geometricSubgroup_of_eq_top_atEveryPrime T hE _⟩ :=
    Subtype.ext (SemidirectProduct.ext rfl he)
  rw [h1] at h
  exact (moves_place_iff_lineAction_atEveryPrime T hE _ _ _).2 h

def fullTowerRamifiedAtEveryPrime {Y : CtxAtEveryPrime p} {B : ArithAtEveryPrime Y} (T : Pre0AtEveryPrime B) (hF : T.Full) : PreAtEveryPrime B where
  toPre0AtEveryPrime := T
  ram := by
    classical
    refine ⟨Finset.univ.image (CoordinateOnTheLine.cuspGroupPlaceAtEveryPrime T hF), fun O e he h1 h => ?_⟩
    have hm := moves_left_self_of_right_eq_one_atEveryPrime T hF.1 O e he h
    rcases hF.2.2.2 O with k | ⟨c, t, k⟩
    · exact (h1 (Subtype.ext (SemidirectProduct.ext (k _ hm) he))).elim
    · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ c), ⟨SemidirectProduct.inl t, mem_geometricSubgroup_of_eq_top_atEveryPrime T hF.1 t⟩, rfl,
        (moves_place_iff_lineAction_atEveryPrime T hF.1 _ _ _).1 (CoordinateOnTheLine.mv_cuspGroupPlace_of_stabilizer_eq_cyc_conj_atEveryPrime T hF O c t k)⟩
  cusp := fun O => by
    rcases hF.2.2.2 O with k | ⟨c, t, k⟩
    · refine ⟨⟨0, Y.hyp.2.1.1⟩, 1, fun e he h => ?_⟩
      rw [k _ (moves_left_self_of_right_eq_one_atEveryPrime T hF.1 O e he h)]
      exact one_mem _
    · exact ⟨c, t, fun e he h => (k _).1 (moves_left_self_of_right_eq_one_atEveryPrime T hF.1 O e he h)⟩

theorem restriction_full_tower_full_atEveryPrime (h : InAtEveryPrime p) (hZ : Zen_Cut_atEveryPrime p) : Res_Cut_atEveryPrime p := fun _ _ _ _ _ T hS hF =>
  ⟨fullTowerRamifiedAtEveryPrime _ (restrictedTower_full_atEveryPrime h hZ hS T.toPre0AtEveryPrime hF), AlgEquiv.refl, restrictedTower_full_atEveryPrime h hZ hS T.toPre0AtEveryPrime hF,
    restrictedTower_action_atEveryPrime h.w.w.gal hS T.toPre0AtEveryPrime hF.1⟩

end

end AbsoluteGrothendieck.ProPCurveIsomorphisms.TowerRestriction₂
