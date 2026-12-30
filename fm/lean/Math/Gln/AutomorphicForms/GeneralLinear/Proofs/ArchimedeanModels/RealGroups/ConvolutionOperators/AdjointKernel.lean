import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.KernelAdjoints
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliEigenvalues.KernelExchange
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.PartialDerivativeInduction

open NumberField Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConvolutionKernelAdjoint₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.Proofs₂.MatrixDerivatives GeneralLinearForms.Proofs₂.GeneralLinearSmoothnessCriterion

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem inv_matrixEntries (g : GL (Fin n) 𝕜) : inv (vl g) = vl g⁻¹ := by
  show ((g.val)⁻¹ : Matrix (Fin n) (Fin n) 𝕜) = (g⁻¹).val
  exact (Matrix.coe_units_inv g).symm

theorem e1 (F : GL (Fin n) 𝕜 → ℂ) {x : Mx n 𝕜} (hx : x ∈ U n 𝕜) :
    ex0 (fun y => conj (F y⁻¹)) x = conj (ex0 F (inv x)) := by
  obtain ⟨g, rfl⟩ := exists_toMatrix_eq_of_mem hx
  rw [extendZero_apply_toMatrix, inv_matrixEntries, extendZero_apply_toMatrix]

theorem e2 (F : GL (Fin n) 𝕜 → ℂ) {x : Mx n 𝕜} (hx : x ∉ U n 𝕜) : ex0 F x = 0 := by
  rw [ex0, dif_neg]
  intro h
  exact hx ((Matrix.isUnit_iff_isUnit_det _).1 h).ne_zero

theorem unit_U {x : Mx n 𝕜} (h : IsUnit (Matrix.of x)) : x ∈ U n 𝕜 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 h).ne_zero

theorem adj {N : ℕ} {F : GL (Fin n) 𝕜 → ℂ} (h : Cpt (ex0 F)) (hd : ContDiff ℝ N (ex0 F)) :
    Cpt (ex0 fun y => conj (F y⁻¹)) ∧ ContDiff ℝ N (ex0 fun y => conj (F y⁻¹)) := by
  have hU : tsupport (ex0 F) ⊆ U n 𝕜 := fun x hx => unit_U (h.2.2 hx)
  have hK : IsCompact (inv '' tsupport (ex0 F)) := h.2.1.isCompact.image_of_continuousOn (contDiffOn_matrix_inv.continuousOn.mono hU)
  have hKU : inv '' tsupport (ex0 F) ⊆ U n 𝕜 := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨g, rfl⟩ := exists_toMatrix_eq_of_mem (hU hx)
    rw [inv_matrixEntries]; exact mem_U _
  have hs : tsupport (ex0 fun y => conj (F y⁻¹)) ⊆ inv '' tsupport (ex0 F) := by
    refine closure_minimal (fun x hx => ?_) hK.isClosed
    have hxU : x ∈ U n 𝕜 := by
      by_contra hn; exact hx (e2 _ hn)
    have h1 : ex0 F (inv x) ≠ 0 := by
      intro h0; apply hx; rw [e1 F hxU, h0, map_zero]
    refine ⟨inv x, subset_tsupport _ h1, ?_⟩
    obtain ⟨g, rfl⟩ := exists_toMatrix_eq_of_mem hxU
    rw [inv_matrixEntries, inv_matrixEntries, inv_inv]
  have hc : ContDiff ℝ N (ex0 fun y => conj (F y⁻¹)) := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ U n 𝕜
    · have hn : U n 𝕜 ∈ 𝓝 x := U_open.mem_nhds hx
      have h1 : ContDiffAt ℝ N (inv : Mx n 𝕜 → Mx n 𝕜) x := ((contDiffOn_matrix_inv (n := n) (𝕜 := 𝕜)).of_le (by exact_mod_cast le_top)).contDiffAt hn
      have h2 : ContDiffAt ℝ N (fun y => conj (ex0 F (inv y))) x :=
        (Complex.conjCLE.contDiff.contDiffAt).comp x ((hd.contDiffAt).comp x h1)
      exact h2.congr_of_eventuallyEq (Filter.eventually_of_mem hn fun y hy => e1 F hy)
    · have : x ∉ tsupport (ex0 fun y => conj (F y⁻¹)) := fun hh => hx (hKU (hs hh))
      exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 this)
  refine ⟨⟨hc.continuous, hK.of_isClosed_subset (isClosed_tsupport _) hs, fun x hx => ?_⟩, hc⟩
  exact (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (hKU (hs hx)))

theorem main : GroupIntegralInversionInvariant → AdjointOfDifferentiableKernel := by
  intro _ 𝕜 _ _ _ μ n N ρ F hμ h
  have := hμ
  obtain ⟨a, b⟩ := adj h.1 h.2.1
  refine ⟨⟨a, b, fun x hx => ?_⟩, ?_⟩
  · have h1 : F x⁻¹ ≠ 0 := fun h0 => hx (by simp [h0])
    have h2 := h.2.2 _ h1
    exact fun i j => ⟨(h2 i j).2, (h2 i j).1⟩
  · have := GeneralLinearForms.Proofs₂.RealCapelliEigenvalues.admissibleKernel_of_compactSupport_matrix (μ := μ) h.1
    have e : (fun x : GL (Fin n) 𝕜 => ex0 F x.val) = F := funext fun x => extendZero_apply_toMatrix F x
    rwa [e] at this

end GeneralLinearForms.Proofs₂.ConvolutionKernelAdjoint₂
