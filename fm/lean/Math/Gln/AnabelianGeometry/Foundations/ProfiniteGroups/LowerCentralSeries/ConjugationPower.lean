import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.GradedAction

noncomputable section

open scoped commutatorElement

namespace PadicSections
namespace G
namespace NrLE

theorem conjugatorClassUnderConjugation_holds : ConjugatorClassUnderConjugation := by
  intro G _ _ _ _ ι x i0 hG be Q g hbe j hj de f h
  haveI hN := closedLowerCentralSeries_normal (G := G) (j + 1)
  have hu : ∀ t, de t * (f i0 * t * (f i0)⁻¹)⁻¹ ∈ ClosedLowerCentralTerm G (j + 1) := congr_conj_base_conjugator_mod_lowerCentral_succ hG hj h
  let c : ι → G := fun i => de (g i) * f i * (g i)⁻¹
  have hd : ∀ i, (c i * (c i0)⁻¹) * (f i * (f i0)⁻¹)⁻¹ ∈ ClosedLowerCentralTerm G (j + 1) := by
    intro i
    have hb : (f i0)⁻¹ * f i ∈ ClosedLowerCentralTerm G j := by
      have := (closedLowerCentralSeries_normal (G := G) j).conj_mem _ (h.2 i) (f i0)⁻¹
      convert this using 1; group
    have hgb : ⁅g i, (f i0)⁻¹ * f i⁆ ∈ ClosedLowerCentralTerm G (j + 1) := by
      have := (ClosedLowerCentralTerm G (j + 1)).inv_mem (commutator_mem_closedLowerCentralSeries_succ hj hb (g i))
      rwa [commutatorElement_inv] at this
    have e : (c i * (c i0)⁻¹) * (f i * (f i0)⁻¹)⁻¹ =
        (de (g i) * (f i0 * g i * (f i0)⁻¹)⁻¹) *
        ((f i0 * (g i * ((f i0)⁻¹ * f i) * (g i)⁻¹) * (f i0)⁻¹) *
          (de (g i0) * (f i0 * g i0 * (f i0)⁻¹)⁻¹)⁻¹ *
          (f i0 * (g i * ((f i0)⁻¹ * f i) * (g i)⁻¹) * (f i0)⁻¹)⁻¹) *
        (f i0 * ⁅g i, (f i0)⁻¹ * f i⁆ * (f i0)⁻¹) := by
      simp only [c, commutatorElement_def]; group
    rw [e]
    exact (ClosedLowerCentralTerm G (j + 1)).mul_mem ((ClosedLowerCentralTerm G (j + 1)).mul_mem (hu (g i))
      (hN.conj_mem _ ((ClosedLowerCentralTerm G (j + 1)).inv_mem (hu (g i0))) _)) (hN.conj_mem _ hgb _)
  have hdj : ∀ i, c i * (c i0)⁻¹ ∈ ClosedLowerCentralTerm G j := by
    intro i
    have := (ClosedLowerCentralTerm G j).mul_mem (closedLowerCentralSeries_antitone (by omega) (hd i)) (h.2 i)
    convert this using 1; group
  have hsym : ∀ i, be.symm (c i) * (be.symm (c i0))⁻¹ = be.symm (c i * (c i0)⁻¹) := by
    intro i; rw [map_mul be.symm (c i) (c i0)⁻¹, map_inv be.symm (c i0)]
  refine ⟨fun i => be.symm (c i), ⟨fun i => ?_, fun i => ?_⟩, fun i => ?_⟩
  · apply be.injective
    show be (be.symm (de (be (x i)))) = be (be.symm (c i) * x i * (be.symm (c i))⁻¹)
    rw [ContinuousMulEquiv.apply_symm_apply, map_mul, map_mul, map_inv,
      ContinuousMulEquiv.apply_symm_apply, hbe i, map_mul, map_mul, map_inv, map_pow, h.1 i,
      conj_pow]
    simp only [c]; group
  · show be.symm (c i) * (be.symm (c i0))⁻¹ ∈ ClosedLowerCentralTerm G j
    rw [hsym i]
    exact map_mem_closedLowerCentralSeries be.symm.toMulEquiv.toMonoidHom (continuous_toMonoidHom_continuousMulEquiv be.symm) j (hdj i)
  · show ((be.symm (c i) * (be.symm (c i0))⁻¹) ^ (Q ^ j))⁻¹ * (f i * (f i0)⁻¹) ∈ ClosedLowerCentralTerm G (j + 1)
    rw [hsym i]
    have he := apply_mul_pow_inv_mem_lowerCentral_succ hG be Q g hbe j hj (be.symm (c i * (c i0)⁻¹))
      (map_mem_closedLowerCentralSeries be.symm.toMulEquiv.toMonoidHom (continuous_toMonoidHom_continuousMulEquiv be.symm) j (hdj i))
    rw [ContinuousMulEquiv.apply_symm_apply] at he
    have h1 := hN.mem_comm_iff.mp he
    have h2 := (ClosedLowerCentralTerm G (j + 1)).inv_mem (hd i)
    rw [mul_inv_rev, inv_inv] at h2
    have h2' := hN.mem_comm_iff.mp h2
    have := (ClosedLowerCentralTerm G (j + 1)).mul_mem h1 h2'
    convert this using 1; group

end NrLE
end G
end PadicSections
