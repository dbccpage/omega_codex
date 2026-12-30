import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.NormsAndFiniteness.FiniteFunctionDescent
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferences.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.CuspidalHomomorphisms.ClosedGroupHomomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspCover.MarkedGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ModuleJets.GaloisStability

namespace AbsoluteGrothendieck.InnerNilpotentPart.HasTateGaussNormLe
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.FirstOrderJetsCompleteCurves
noncomputable section

theorem closedGroupPolynomialsFinite_holds (p : ℕ) [Fact p.Prime] : ClosedGroupPolynomialsFinite p := by
  intro B V hV j f hf
  obtain ⟨c, -, -⟩ := ClosedSurfaceGroupGalois.OneCuspCover.exists_one_cusp_marked_group (p := p) B
  have hC := DepthThreeHypothesesOverSubgroup.cappedGroupContext_holds p B c
  obtain ⟨T, hT⟩ := SenOperatorExistence.ext_main p hC.1.1 c.F (ac p c.ρ)
  let U : Subgroup c.F := V.comap c.pr
  have hU : IsOpen (U : Set c.F) := hV.preimage c.pr_cont
  have : Finite (c.F ⧸ U) := U.quotient_finite_of_isOpen hU
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hUo : IsOpen (U.normalCore : Set c.F) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ (U.normalCore_isClosed (U.isClosed_of_isOpen hU))
  refine finiteFunction_of_comp_surjective (ac p B.ρ) (ac p c.ρ) c.pr c.pr_surjective₅ (fun σ y => ?_)
    ((FirstOrderJetsCompleteCurves.U.poly_difference_finite_dim p B.H0 c.F c.ρ hC T hT U.normalCore U.normalCore_normal hUo j).1 _
      ⟨hf.1.comp c.pr_cont, fun l hl hlen y => ?_⟩).1
  · unfold ac
    split_ifs
    exacts [c.pr_eq _ _, rfl]
  · have h1 := ClosedSurfaceGroupGalois.ModuleJets.dif_comp_map c.pr l fun z => f (z * c.pr y)
    simp only [← map_mul] at h1
    refine h1.trans (hf.2 _ (fun v hv => ?_) (by simpa using hlen) _)
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    exact U.normalCore_le (hl u hu)
end
end AbsoluteGrothendieck.InnerNilpotentPart.HasTateGaussNormLe
