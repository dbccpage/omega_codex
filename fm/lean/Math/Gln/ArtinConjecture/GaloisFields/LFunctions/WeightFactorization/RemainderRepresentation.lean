import Gln.ArtinConjecture.GaloisFields.LFunctions.WeightFactorization.RemainderAtPoint
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.WeightFactorizationAssembly
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

theorem restRep_holds : WeightExpansionGrouping.RestRepN := by
  intro hT
  have hM : MeanValueSeriesProperties.Mono := hT.1.1
  have hPoly : MeanValueSeriesProperties.Poly := hT.1.2.2.1
  unfold WeightExpansionGrouping.RestRep A9.Order
  intro B c Y p _ hY _
  refine ⟨0, fun e₂ _ => ⟨0, fun e₃ _ => ⟨0, fun e₄ he₄ => ⟨0, ⌈4 * e₄ + 1⌉₊, fun W hN hW => ?_⟩⟩⟩⟩
  obtain ⟨Kd, hφ, hdt⟩ := ArtinGaloisProofs.WeightFamilyTotal.exists_bound_phi_and_off_dt hW hY hM
  have hx : ∀ i p g, ‖W.x i p g‖ ≤ W.N + 1 := fun i p g => (((hPoly B c W hW.pl hW.a3).2 i).2.2.1 p g).2
  have hN' : 4 * e₄ + 1 ≤ (W.N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  refine ⟨4 * ((aa B : ℝ) + 1) + 2 * e₄, RemainderCoefficientConstant B p.natDegree (max Kd 0) W.N,
    Real.exp (4 * (hh B p.natDegree : ℝ) ^ 2 + 4), zero_lt_Kfin _ _ _ _, fun i hTi vdm ψ η j hAdm z => ?_⟩
  exact point hM hW hY he₄ hN' (le_max_right _ _) (fun p => (hφ p).trans (le_max_left _ _))
    (fun o ho p => (hdt o ho p).trans (le_max_left _ _)) hx i hTi vdm ψ η j hAdm z

end ArtinGaloisProofs.WeightFactorizationAssembly
