import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.PartialFourier.ShearContinuity

open Matrix MeasureTheory
open scoped Classical SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.PartialFourierTriangularIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet

theorem main : ArchimedeanRankinSelberg.St_lin → UnipotentCoordinatesHaarInvariant → UnipotentFoldingHaar := by
  intro _ hnh 𝕜 _ _ _ μ hμ m Ψ x
  have := hμ
  obtain ⟨hU, -, -, -, -⟩ := hnh 𝕜 μ hμ (m + 1)
  set J : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 := of fun a b : Fin (m + 1) => if b.val + 1 = a.val then (1 : 𝕜) else 0 with hJ
  set H : (Tri (m + 1) → 𝕜) → ℂ := fun c => Ψ (of.symm ((tri c + J) * x.val)) * ek (∑ i, c (dgT i)) with hH
  set Fn : (StrictIndexPair (m + 1) → 𝕜) × (Fin (m + 1) → 𝕜) → ℂ := fun p =>
    ek (sup 0 (nN p.1 : GL (Fin (m + 1)) 𝕜)) * (Ψ (Fin.cons (p.2 ᵥ* x.val) fun i : Fin m => (nN p.1 * x).val i.castSucc) * ek (p.2 0)) with hFn
  have hHF : ∀ p, H (TriangularEntriesEquiv p) = Fn p := by
    rintro ⟨u, c⟩
    simp only [hH, hFn]
    rw [mat (nN u) x u (hU u).1 (hU u).2 c, chr (nN u) u (hU u).2 c, addChar_add₃]
    ring
  have hHi : Integrable H (Measure.pi fun _ => μ) := by
    have h0 := integ μ Ψ x J
    refine h0.norm.mono' (h0.1.mul ?_) (Filter.Eventually.of_forall fun c => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      exact PartialFourierDecay.continuous_addChar₃.comp (continuous_finset_sum _ fun i _ => continuous_apply _)
    · simp only [hH, norm_mul, PartialFourierDecay.norm_addChar₄, mul_one]; exact le_rfl
  have hFi : Integrable Fn ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) := by
    have := ((measurePreserving_EE μ).integrable_comp_emb TriangularEntriesEquiv.measurableEmbedding).mpr hHi
    exact this.congr (Filter.Eventually.of_forall fun p => hHF p)
  have e1 : f3 μ Ψ x = ∫ p, Fn p ∂((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) := by
    have : f3 μ Ψ x = ∫ c, H c ∂(Measure.pi fun _ => μ) := rfl
    rw [this, ← (measurePreserving_EE μ).integral_comp' H]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p => hHF p)
  rw [e1, integral_prod _ hFi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [hFn]
  rw [integral_const_mul]
  congr 1
  set G : (Fin (m + 1) → 𝕜) → ℂ := fun c => Ψ (Fin.cons (c ᵥ* x.val) fun i : Fin m => (nN u * x).val i.castSucc) * ek (c 0) with hG
  have hGc : Continuous G := (Ψ.continuous.comp (cons_cont x _)).mul (PartialFourierDecay.continuous_addChar₃.comp (continuous_apply 0))
  have hS := shear μ hμ (nN u) (hU u).1
  have e2 : f2 μ Ψ (nN u * x) = ∫ c, G (c ᵥ* (nN u : GL (Fin (m + 1)) 𝕜).val) ∂(Measure.pi fun _ => μ) := by
    unfold f2
    refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
    simp only [hG]
    rw [vecMul_unipotent_apply_zero _ (hU u).1, Matrix.vecMul_vecMul, Units.val_mul]
  rw [e2, ← integral_map hS.measurable.aemeasurable hGc.aestronglyMeasurable, hS.map_eq]

end GeneralLinearForms.Proofs₂.PartialFourierTriangularIntegral
