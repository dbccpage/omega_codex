import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspCover.MarkedGroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.JetStatements

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.OneCuspCover
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.DepthThreeHigherOrderDivision AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.PowerAutomorphism AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble AbsoluteGrothendieck.InertiaProjectiveLifting
  AbsoluteGrothendieck.InertiaProjectiveLifting.Lift Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_one_cusp_marked_group_atEveryPrime : AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.CapEx_Cut_atEveryPrime p := by
  intro B
  obtain ⟨⟨hp2, hH0, hPF, -, hact, -⟩, hS, hchi⟩ := B.hyp
  obtain ⟨Ph, i1, i2, i3, i4, i5, i6, gen, pr, e, hPP, hfree, hprc, hprs, hker, hec, he1, hpa, hpb⟩ :=
    exists_surface_group_presentation p hPF B.g B.α B.β hS
  have honto := exists_lift_relator_pow_cyclotomic p (liftChangeFillsCommutator_holds p) B.ρ gen pr e B.α B.β hS hpa hpb hPP hfree hprc hprs hker hact hec he1 hchi
  have hpre : SurfaceFreeCoverData p B.ρ gen pr e := ⟨hPP, hfree, hprc, hprs, hker, hact, hec, he1, honto⟩
  obtain ⟨ρt, h1, h2, h3⟩ := exists_lifted_action_cyclotomic p B.ρ gen pr e hpre hH0 hPF
  have hat : AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p ρt (w21_x gen)⁻¹ :=
    ⟨e.comp invMonoidHom, hec.comp continuous_inv, by simp [he1], fun σ => by simp [h3 σ]⟩
  have hRad : AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0.Rad (fun _ : Fin 1 => (w21_x gen)⁻¹) = surfaceRelatorClosure gen := by
    rw [AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0.Rad, surfaceRelatorClosure, Set.range_const]
    congr 1
    refine le_antisymm (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 ?_))
      (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 ?_))
    · exact Subgroup.inv_mem _ (Subgroup.subset_normalClosure (Set.mem_singleton _))
    · exact (Subgroup.inv_mem_iff _).1 (Subgroup.subset_normalClosure (Set.mem_singleton _))
  refine ⟨{ F := Ph, ρ := ρt, g := B.g, n := 1, α := fun i => gen (i, 0), β := fun i => gen (i, 1),
            x := fun _ => (w21_x gen)⁻¹,
            hyp := ⟨⟨hp2, hH0, hPP, ⟨_, _, hfree⟩, h1, hS.1⟩, markSys_one_cusp_of_free p hS.1 gen hfree, fun _ => ?_⟩,
            pr := pr, pr_cont := hprc, pr_surjective₅ := hprs, pr_ker := fun y => by rw [hRad]; exact hker y,
            pr_eq := h2 }, rfl, fun _ => hat⟩
  obtain ⟨e', a1, a2, a3⟩ := hat
  exact ⟨e', a1, a2, fun σ => ⟨1, by rw [a3 σ]; simp⟩⟩

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.OneCuspCover
