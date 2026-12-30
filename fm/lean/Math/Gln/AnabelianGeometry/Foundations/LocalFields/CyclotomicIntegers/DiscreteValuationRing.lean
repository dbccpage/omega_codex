import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.LocalFields.CyclotomicIntegers.Uniformizer

noncomputable section

namespace PadicSections
namespace G

open VirtualEigenvalueFunctions₂ CyclotomicIntegersNorm CyclotomicIntegersUnits CyclotomicIntegersLocal CyclotomicIntegersFinite CyclotomicUniformizerCandidate CyclotomicIntegersUniformizer

theorem cyclotomicIntegersDVR_holds : PadicSections.G.CyclotomicIntegersDVR.Stmt := by
  intro l _ N hN
  refine ⟨inferInstance, ?_, ⟨cyclotomicIntegersAlgebra l N, fun a => rfl, finite l hN⟩⟩
  letI := isLocalRing l hN
  have hNoeth : IsNoetherianRing (PadicCyclotomicIntegers l N) := by
    let _ := cyclotomicIntegersAlgebra l N
    have := finite l hN
    exact isNoetherian_of_tower ℤ_[l] (isNoetherian_of_isNoetherianRing_of_finite ℤ_[l] (PadicCyclotomicIntegers l N))
  obtain ⟨p, hp, hp0, hplt, hdiv⟩ := exists_unif l hN
  set p' : PadicCyclotomicIntegers l N := ⟨p, hp⟩
  have hmax : IsLocalRing.maximalIdeal (PadicCyclotomicIntegers l N) = Ideal.span {p'} := by
    ext x
    rw [mem_maximalIdeal l hN, Ideal.mem_span_singleton']
    constructor
    · intro hx
      obtain ⟨y, hy, e⟩ := hdiv x x.2 hx
      exact ⟨⟨y, hy⟩, Subtype.ext (by simp [p', e, mul_comm])⟩
    · rintro ⟨c, rfl⟩
      show ‖(c : PadicAlgCl l) * p‖ < 1
      rw [norm_mul]
      calc ‖(c : PadicAlgCl l)‖ * ‖p‖ ≤ 1 * ‖p‖ :=
            mul_le_mul_of_nonneg_right (norm_le_one l hN c.2) (norm_nonneg _)
        _ < 1 := by rwa [one_mul]
  have hnf : ¬ IsField (PadicCyclotomicIntegers l N) := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, hmax, Ideal.span_singleton_eq_bot]
    intro h; exact hp0 (congrArg Subtype.val h)
  have hP : (IsLocalRing.maximalIdeal (PadicCyclotomicIntegers l N)).IsPrincipal := ⟨⟨p', hmax⟩⟩
  exact ((IsDiscreteValuationRing.TFAE (PadicCyclotomicIntegers l N) hnf).out 1 5).2 hP

end G
end PadicSections
