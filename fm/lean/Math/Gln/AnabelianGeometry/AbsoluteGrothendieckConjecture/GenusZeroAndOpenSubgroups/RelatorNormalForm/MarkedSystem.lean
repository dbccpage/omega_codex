import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.RelatorNormalForm.Free
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.EquivariantQuotient.MarkedSystems

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem a3_mark {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] {g m : ℕ}
    (a b : Fin g → V) (z : Fin (m + 1) → V)
    (hx : a3_Free p (Sum.elim a (Sum.elim b fun e : Fin m => z e.castSucc)))
    (hr : rel a b z = 1) (h2 : 2 ≤ g + g + m) : MarkSys p a b z := by
  refine ⟨by omega, by omega, hr, ?_⟩
  intro P _ _ hP α β ξ hrel
  obtain ⟨t, ⟨ht0, ht1⟩, htu⟩ := hx P hP (Sum.elim α (Sum.elim β fun e => ξ e.castSucc))
  have hta : ∀ i, t (a i) = α i := fun i => ht1 (Sum.inl i)
  have htb : ∀ i, t (b i) = β i := fun i => ht1 (Sum.inr (Sum.inl i))
  have htz : ∀ e : Fin m, t (z e.castSucc) = ξ e.castSucc := fun e => ht1 (Sum.inr (Sum.inr e))
  have hlast : t (z (Fin.last m)) = ξ (Fin.last m) := by
    have h1 : rel (fun i => t (a i)) (fun i => t (b i)) (fun c => t (z c)) = 1 := by
      rw [← AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.quo_rel_map, hr, map_one]
    rw [rel, AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.quo_prod_last] at h1 hrel
    simp only [hta, htb, htz] at h1
    exact mul_left_cancel (mul_left_cancel (h1.trans hrel.symm))
  refine ⟨t, ⟨ht0, hta, htb, Fin.lastCases hlast htz⟩, ?_⟩
  rintro t1 ⟨h0, h1, h2, h3⟩
  exact htu t1 ⟨h0, by
    rintro (i | i | e)
    exacts [h1 i, h2 i, h3 _]⟩

end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm
