import Gln.ArtinConjecture.GaloisFields.TraceFormula.SliceIntegrand.IntegrabilityReduction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Slices.DeterminantBound
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceSum.ProductFormulaCover
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceKernelIntegral
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW ArtinGalois.AutomorphicHeckeAnalysis.SD

theorem finprod_localAbsDet {k : Fld} [NumberField k] [IsCMField k] {r : ℕ} (t : ValuationSlice k) (a : RamanujanSelberg.G k r) (hc : cnd t a) :
    ∏ᶠ w : RamanujanSelberg.Pl k, localAbsDet a w = t.Q⁻¹ := by
  have hD : IsUnit (a.val.det) := Matrix.isUnits_det_units a
  have hfin : (Function.mulSupport fun w => localAbsDet a w).Finite := by
    refine (ArtinGaloisProofs.SliceSumConvergence.unit_fin hD).subset fun w hw => ?_
    simpa [ArtinGaloisProofs.SliceSumConvergence.localAbsDet_eq_norm_det] using hw
  set T0 : Finset (RamanujanSelberg.Pl k) := hfin.toFinset ∪ t.support.image (fun v => v.1) with hT0
  set T : Finset (RamanujanSelberg.Pl k) := T0 ∪ T0.image conjOf with hTdef
  have hT : ∀ w ∈ T, conjOf w ∈ T := by
    intro w hw
    rw [hTdef, Finset.mem_union, Finset.mem_image] at hw ⊢
    rcases hw with h | ⟨w', h, rfl⟩
    · exact Or.inr ⟨w, h, rfl⟩
    · left; rwa [ArtinGaloisProofs.g1true.conjOf_conjOf]
  have hsub : Function.mulSupport (fun w => localAbsDet a w) ⊆ (T : Set (RamanujanSelberg.Pl k)) := by
    intro w hw
    rw [Finset.mem_coe, hTdef, Finset.mem_union]; left
    rw [hT0, Finset.mem_union]; left
    exact hfin.mem_toFinset.mpr hw
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub]
  obtain ⟨VT, hVT⟩ : ∃ VT : Finset (places k).V, VT = T.subtype Chosen := ⟨_, rfl⟩
  have h3 : ∏ w ∈ T, localAbsDet a w = ∏ v ∈ VT, avF a v := by
    rw [ArtinGaloisProofs.SliceMinorEstimates.prod_group T hT, hVT]
    refine Finset.prod_congr rfl fun v _ => ?_
    unfold avF
    by_cases h : conjOf v.1 ≠ v.1
    · rw [if_pos h, if_pos (show (places k).split v from h)]
    · rw [if_neg h, if_neg (show ¬ (places k).split v from h)]
  have hsub2 : t.support ⊆ VT := by
    rw [hVT]
    intro v hv
    refine Finset.mem_subtype.mpr ?_
    rw [hTdef, Finset.mem_union]; left
    rw [hT0, Finset.mem_union]; right
    exact Finset.mem_image_of_mem _ hv
  rw [h3, Finset.prod_congr rfl (fun v _ => hc v), ← Finset.prod_subset hsub2, ArtinGaloisProofs.SliceMinorEstimates.Q_eq,
    ← Finset.prod_inv_distrib]
  · exact Finset.prod_congr rfl fun v _ => zpow_neg _ _
  · intro v _ hv
    rw [Finsupp.notMem_support_iff.mp hv, neg_zero, zpow_zero]

theorem abs_on_slice_eq_inv_mul_absInf : ArtinGalois.AutomorphicHeckeAnalysis.SliceIntegrability.SliceAbsoluteValueFormula := by
  intro k _ _ r t a hc
  unfold ab ArtinGalois.AutomorphicHeckeAnalysis.SliceIntegrability.abI
  rw [finprod_localAbsDet t a hc]

end ArtinGaloisProofs.SliceKernelIntegral
