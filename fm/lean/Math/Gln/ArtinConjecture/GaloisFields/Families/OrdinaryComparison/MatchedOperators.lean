import Gln.ArtinConjecture.GaloisFields.Families.OrdinaryComparison.ScalarModuloBoundaries
import Gln.ArtinConjecture.GaloisFields.Families.Counting.OperatorsCount
import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.ProductLevel
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyComparison.BracketOperators
import Gln.ArtinConjecture.GaloisFields.Families.HeckeOperators.MuZero
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ComparisonOperatorOnCycles
open ArtinGalois.Fam
open DworkFamily.St (Ql)

theorem of_comparisonWithLeviOperators (hQ : ComparisonWithLeviOperators) : ArtinGalois.Fam.CmpOpL := by
  unfold ArtinGalois.Fam.CmpOpL
  intro B D c W0 C hN hS hSp n χ f φ hfin hF hE
  have hm := ArtinGalois.Fam.muZero_holds B D χ hfin
  obtain ⟨πU, hπ, c0, hc⟩ := hQ B D c W0 C hN hS hSp n χ f hfin hm hF.2.1 hE.1
  obtain ⟨c1, hP⟩ := ArtinGalois.Fam.productLevelAtPoint_holds B D c W0 n χ f ⟨hN, hS, hfin, hm, hF.2.1, hE.1⟩
  refine ⟨πU, hπ, max c0 (max c1 1), fun cc hcc => ?_⟩
  simp only [max_le_iff] at hcc
  obtain ⟨U', Uw, -, -, -, -, H⟩ := hP cc hcc.2.1
  obtain ⟨o⟩ := ArtinGaloisProofs.CommutingOperatorsNebentypus.exOps W0 f cc πU hπ (fun w hw => ArtinGaloisProofs.PadicCoefficientOperators.exists_bracketOperator_atPoint H hcc.2.2 w hw)
  obtain ⟨g, hker, hrange, hint, hLp, hLm⟩ := hc cc hcc.1 o D.β
  have hmap := ArtinGaloisProofs.cmpin.map_g_eq C o D.β g hker hrange hint
  refine ⟨o, fun w j s => ⟨fun hj hs x hx => ?_, fun hj hs x hx => ?_⟩⟩
  · exact scalar_mod C o g hker hmap (fun k => C.opL k w.1 true j D.β)
      (fun x hx => opL_mulVec_mem_baseChangedCycles C w.1 true j D.β hx) _ (hLp w j hj) s hs x hx
  · exact scalar_mod C o g hker hmap (fun k => C.opL k w.1 false j D.β)
      (fun x hx => opL_mulVec_mem_baseChangedCycles C w.1 false j D.β hx) _ (hLm w j hj) s hs x hx
end ArtinGaloisProofs.ComparisonOperatorOnCycles
