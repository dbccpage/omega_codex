import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.RelatorNormalForm.Free

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem a3_basis (hB : AdaptedBasisExists p) {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V]
    [T2Space V] [TotallyDisconnectedSpace V] (hP : ProP p V) {R : ℕ} (v : Fin R → (⊤ : Subgroup V))
    (hv : FreeSys p ⊤ R v) {ι : Type} [Fintype ι] (hc : Fintype.card ι = R) (x : ι → V)
    (hgen : ∀ l ∈ locallyConstantHomsZMod p V, (∀ i, l (x i) = 0) → l = 0) : a3_Free p x := by
  let e : ι ≃ Fin R := (Fintype.equivFin ι).trans (finCongr hc)
  have h1 := (hB V hP R v hv).1 (fun j => ⟨x (e.symm j), Subgroup.mem_top _⟩)
    (fun l hl h0 => hgen l hl (fun i => by
      have := h0 (e i)
      simpa only [Equiv.symm_apply_apply] using this))
  have h3 := a3_free_reindex p e _ (a3_free_of_sys p _ h1)
  simpa only [Equiv.symm_apply_apply] using h3

end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm
