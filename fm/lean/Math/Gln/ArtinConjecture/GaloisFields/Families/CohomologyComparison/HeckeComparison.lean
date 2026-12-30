import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.HeckeOperators
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyComparison.BracketOperators
import Gln.ArtinConjecture.GaloisFields.Families.FibreComparison.RankEquality
import Gln.ArtinConjecture.GaloisFields.Families.Counting.OperatorsCount
import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.ProductLevel
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)
open ArtinGaloisProofs.cmpin

theorem cmpHInN_holds : CmpHInN := by
  unfold CmpHInN
  intro hQ _ B D c W0 C hN hS hSp n χ f φ hfin hm hlev _ _ hE
  obtain ⟨πU, hπ, c0, hc⟩ := hQ B D c W0 C hN hS hSp n χ f hfin hm hlev hE.1
  obtain ⟨c1, hP⟩ := ArtinGalois.Fam.productLevelAtPoint_holds B D c W0 n χ f ⟨hN, hS, hfin, hm, hlev, hE.1⟩
  refine ⟨πU, hπ, max c0 (max c1 1), fun cc hcc => ?_⟩
  simp only [max_le_iff] at hcc
  obtain ⟨U', Uw, -, -, -, -, H⟩ := hP cc hcc.2.1
  obtain ⟨o⟩ := ArtinGaloisProofs.CommutingOperatorsNebentypus.exOps W0 f cc πU hπ (fun w hw => ArtinGaloisProofs.PadicCoefficientOperators.exists_bracketOperator_atPoint H hcc.2.2 w hw)
  choose ψ hψ using ArtinGaloisProofs.PadicCoefficientOperators.exists_isTwistedHeckeOperator H
  obtain ⟨g, hker, hrange, hint, hH⟩ := hc cc hcc.1 o D.β
  have hmap := map_g_eq C o D.β g hker hrange hint
  have hcyc : ∀ {v}, v ∈ ArtinGaloisProofs.cmpin.GeneralisedEigenCycles C f D.β → v ∈ baseChangeCycles C n (chS f) D.β := fun {v} hv => by
    obtain ⟨h, -⟩ := (mem_generalisedCycles_iff_eigenspace C f D.β).1 hv; exact h
  refine ⟨o, ψ, hψ, g.comp (evE f fun m => C.rk m D.β).toLinearMap, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [← hmap]
    exact ⟨_, (mem_eigencyclesAtPoint_iff_reindex C f D.β x).1 hx, rfl⟩
  · intro z hz
    rw [← hmap] at hz
    obtain ⟨v, hv, rfl⟩ := hz
    refine ⟨(evE f fun m => C.rk m D.β).symm v, (mem_eigencyclesAtPoint_iff_reindex C f D.β _).2 ?_, ?_⟩
    · rw [LinearEquiv.apply_symm_apply]; exact hv
    · show g (evE f (fun m => C.rk m D.β) _) = g v
      rw [LinearEquiv.apply_symm_apply]
  · intro x hx z hz
    show g (evE f (fun m => C.rk m D.β) x) = g (evE f (fun m => C.rk m D.β) z) ↔ x - z ∈ BoundariesAtPoint₂ _ C.rk C.d D.β
    have hxc := hcyc ((mem_eigencyclesAtPoint_iff_reindex C f D.β x).1 hx)
    have hzc := hcyc ((mem_eigencyclesAtPoint_iff_reindex C f D.β z).1 hz)
    rw [By_iff, map_sub]
    have h3 := hker _ (Submodule.sub_mem _ hxc hzc)
    rw [map_sub, sub_eq_zero] at h3
    exact h3
  · intro h x hx
    show g (evE f (fun m => C.rk m D.β) (matrixFamilyAtPoint _ (fun m => C.opH m h D.β) *ᵥ x)) = _
    rw [matrixAtPoint_eq_submatrix, reindexEquiv_submatrix_mulVec f (rk := fun m => C.rk m D.β) (rk' := fun m => C.rk m D.β)]
    exact hH h (ψ h) (hψ h) _ (hcyc ((mem_eigencyclesAtPoint_iff_reindex C f D.β x).1 hx))

end ArtinGalois.Fam
