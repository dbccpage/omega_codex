import Mathlib
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section

namespace PadicSections
namespace G

open Polynomial

set_option synthInstance.maxSize 640 in
theorem root_separable_mem_separableClosure {AA : Type} [Field AA] [IsAlgClosed AA] (K0 : Subfield AA) (p : K0[X])
    (hp : p.Separable) {z : AA} (hz : Polynomial.aeval z p = 0) :
    ∃ w : separableClosure K0 (algebraicClosure K0 AA),
      algebraMap (algebraicClosure K0 AA) AA (algebraMap _ (algebraicClosure K0 AA) w) = z := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hint : IsIntegral K0 z := by
    refine ⟨p * C (p.leadingCoeff)⁻¹, ?_, ?_⟩
    · exact Polynomial.monic_mul_leadingCoeff_inv hp0
    · rw [← Polynomial.aeval_def, map_mul, hz, zero_mul]
  have hE : z ∈ algebraicClosure K0 AA := (mem_algebraicClosure_iff).2 hint.isAlgebraic
  set zE : algebraicClosure K0 AA := ⟨z, hE⟩
  have hsz : IsSeparable K0 z := by
    unfold IsSeparable
    exact hp.of_dvd (minpoly.dvd K0 z hz)
  have hszE : IsSeparable K0 zE := by
    have : (algebraicClosure K0 AA).val zE = z := rfl
    rw [← this] at hsz
    exact hsz.of_algHom 
  exact ⟨⟨zE, (mem_separableClosure_iff).2 hszE⟩, rfl⟩

end G
end PadicSections
