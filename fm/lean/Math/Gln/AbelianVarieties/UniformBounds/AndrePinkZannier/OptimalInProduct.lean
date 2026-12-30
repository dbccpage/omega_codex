import Gln.AbelianVarieties.UniformBounds.AndrePinkZannier.SliceClosedSets

set_option autoImplicit false

open SiegelZilberPink SiegelEffective SiegelEffective.U AndrePinkZannierTheory AndrePinkZannierTheory.P.Ord in
theorem AndrePinkZannierTheory.P.opt (lst : AndrePinkZannierTheory.LeastSpecialSubvariety) (ord : AndrePinkZannierTheory.SliceOrderCorrespondence) (gnr : AndrePinkZannierTheory.GenericPointSpecialClosure) (exo : AndrePinkZannierTheory.ExistsOptimalSubvariety) (f : SiegelEffective.SiegelBackgroundResults) : AndrePinkZannierTheory.OptimalityTransfer := by
  intro g h N l1 l2 s hs V W hV hW
  obtain ⟨s1, s2⟩ := lst g h N l1 l2 s hs
  obtain ⟨o1, o2, o3⟩ := ord g h N l1 l2 s hs
  have gn := gnr g h N l1 l2 s hs
  have x1 := exo _ (siegel g) (thForms N) (SpecialAt (stab g N) s) (f.fKR _ _ _ _ _ (f.firstAuxiliaryFact _ _ _ l1.1)).1
    ⟨s1, fun W a => (gn W a).elim fun _ b => ⟨_, b.2.1⟩⟩
  have x2 := exo _ (siegel (g + h)) (thForms N) (Special (stab (g + h) N)) (f.fKR _ _ _ _ _ (f.firstAuxiliaryFact _ _ _ l2.1)).1
    (f.fP3 _ _ _ _ _ _ _ _ _ (f.firstAuxiliaryFact _ _ _ l2.1) (f.fTS _ _ _ l2.1 l2.2)).1
  have key : ∀ U : Set (Pt g), Sub N U → df N (io N s U) = F.defect (siegel g) (thForms N) (SpecialAt (stab g N) s) U + sd s := fun U a => by
    obtain ⟨p, hp, b, c⟩ := gn U a
    have m : blk p s ∈ io N s U := ⟨1, one_mem _, _, ⟨p, hp, rfl⟩, by
      rw [(f.fL2 _).1]
      exact (((f.fL2 _).2.2.1 _).1.symm.trans (congrArg (rationalSiegelAction · _) (Matrix.map_one _ Int.cast_zero Int.cast_one).symm))⟩
    have d1 : F.defect (siegel g) (thForms N) (SpecialAt (stab g N) s) U = (dm N (specialSubvarietyAt N s p) : ℤ) - dm N U := (x1 U a).1 _ b
    have d2 : df N (io N s U) = (dm N (spA N (blk p s)) : ℤ) - dm N (io N s U) := (x2 _ (o1 U a).1).1 _ c
    have d3 : dm N (spA N (blk p s)) = sd (blk p s) := ((f.secondAuxiliaryFact _ _ _ l2.1).2.2 _ (subset_siegel_of_isThetaClosed (o1 U a).1.1 m)).2.1
    have d4 := (s2 p (subset_siegel_of_isThetaClosed a.1 hp)).2
    have d5 := (o1 U a).2
    omega
  have w : Sub N W := hW.1
  refine ⟨(o1 W w).1, sliceImage_mono hW.2.1, fun W' a b c => ?_⟩
  obtain ⟨U, u, rfl⟩ := o2 W' a (c.trans (sliceImage_mono (subset_siegel_of_isThetaClosed hV)))
  have := hW.2.2 U u ⟨(o3 _ _ w.1 u.1).1 b.1, fun k => b.2 (sliceImage_mono k)⟩ ((o3 _ _ u.1 hV).1 c)
  have k1 := key W w
  have k2 := key U u
  change df N _ < df N _
  omega
