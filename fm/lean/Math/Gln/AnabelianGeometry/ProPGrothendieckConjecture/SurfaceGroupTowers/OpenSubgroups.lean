import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Defs

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
variable (p : ℕ) [Fact p.Prime]

theorem openSubgroupsFiniteConstants_holds : openSubgroupsFiniteConstants p := by
  refine ⟨fun c => ⟨⨅ x ∈ c, MulAction.stabilizer (padicAbsGaloisGroup p) x, ?_, fun σ => ?_⟩, fun G hG => ?_⟩
  · simp only [Subgroup.coe_iInf]
    exact isOpen_biInter_finset fun x _ => stabilizer_isOpen_of_isIntegral x
  · simp only [Subgroup.mem_iInf, MulAction.mem_stabilizer_iff]
    rfl
  · classical
    obtain ⟨E, hE, hle⟩ := (krullTopology_mem_nhds_one_iff ℚ_[p] (Qb p) (G : Set (padicAbsGaloisGroup p))).1
      (hG.mem_nhds G.one_mem)
    let b := Module.finBasis ℚ_[p] E
    refine ⟨Finset.univ.image fun i => (b i : Qb p), fun σ hσ => hle ?_⟩
    have e : (σ.toLinearMap.comp E.val.toLinearMap) = E.val.toLinearMap :=
      b.ext fun i => hσ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    intro x
    exact LinearMap.congr_fun e x

end ProPGrothendieck
