import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.TowerRestriction.Basic

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.TowerRestriction₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.LN
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem restrictedTower_full (h : In p) (hZ : Zen_Cut p) {X Y : Ctx p} {A : Arith X} {B : Arith Y} {ι : Y.F →* X.F}
    (hS : IsOpenNormalSubgroupWithCusps A B ι) (T : Pre0 A) (hF : T.Full) : (restrictedTower h.w.w.gal hS T hF.1).Full := by
  have hM := restrictedTower_moves_iff h.w.w.gal hS T hF.1
  refine ⟨rfl, restrictedTower_tower _ hS T hF.1 hF.2.1, fun e s => ?_, fun O => ?_⟩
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
        le_antisymm ((TowerFormsPoints.genusZeroGroupCentreless_holds p h.w.w X c t _ h4 h2).2.1 _ h5) ((TowerFormsPoints.genusZeroGroupCentreless_holds p h.w.w X c1 t1 _ h5 h2).2.1 _ h4)
      exact h6 ▸ k
  · rcases hF.2.2.2 O with k | ⟨c, t, k⟩
    · exact Or.inl fun d hd => (map_eq_one_iff ι hS.2.1).1 (k _ ((hM _ _ _).1 hd))
    · obtain ⟨e, s, hc⟩ := hS.2.2.2.2.2.2.2 c t
      exact Or.inr ⟨e, s, fun d => by rw [hM, k, hc]⟩

theorem moves_left_self_of_right_eq_one {Y : Ctx p} {B : Arith Y} (T : Pre0 B) (hE : T.E = ⊤) (O : Place (Qb p) T.KK) (e : T.E)
    (he : (e : ArithSemidirectProduct₂ B).right = 1) (h : ∀ z, z ∈ O.1 ↔ T.act e z ∈ O.1) : T.MapsPlaceTo₃ (e : ArithSemidirectProduct₂ B).left O O := by
  have h1 : e = ⟨SemidirectProduct.inl (e : ArithSemidirectProduct₂ B).left, mem_geometricSubgroup_of_eq_top T hE _⟩ :=
    Subtype.ext (SemidirectProduct.ext rfl he)
  rw [h1] at h
  exact (moves_place_iff_lineAction T hE _ _ _).2 h

def fullTowerRamified {Y : Ctx p} {B : Arith Y} (T : Pre0 B) (hF : T.Full) : Pre B where
  toPre0 := T
  ram := by
    classical
    refine ⟨Finset.univ.image (CoordinateOnTheLine.cuspGroupPlace T hF), fun O e he h1 h => ?_⟩
    have hm := moves_left_self_of_right_eq_one T hF.1 O e he h
    rcases hF.2.2.2 O with k | ⟨c, t, k⟩
    · exact (h1 (Subtype.ext (SemidirectProduct.ext (k _ hm) he))).elim
    · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ c), ⟨SemidirectProduct.inl t, mem_geometricSubgroup_of_eq_top T hF.1 t⟩, rfl,
        (moves_place_iff_lineAction T hF.1 _ _ _).1 (CoordinateOnTheLine.mv_cuspGroupPlace_of_stabilizer_eq_cyc_conj T hF O c t k)⟩
  cusp := fun O => by
    rcases hF.2.2.2 O with k | ⟨c, t, k⟩
    · refine ⟨⟨0, Y.hyp.2.1.1⟩, 1, fun e he h => ?_⟩
      rw [k _ (moves_left_self_of_right_eq_one T hF.1 O e he h)]
      exact one_mem _
    · exact ⟨c, t, fun e he h => (k _).1 (moves_left_self_of_right_eq_one T hF.1 O e he h)⟩

theorem restriction_full_tower_full (h : In p) (hZ : Zen_Cut p) : Res_Cut p := fun _ _ _ _ _ T hS hF =>
  ⟨fullTowerRamified _ (restrictedTower_full h hZ hS T.toPre0 hF), AlgEquiv.refl, restrictedTower_full h hZ hS T.toPre0 hF,
    restrictedTower_action h.w.w.gal hS T.toPre0 hF.1⟩

end
end AbsoluteGrothendieck.ProPCurveIsomorphisms.TowerRestriction₂
