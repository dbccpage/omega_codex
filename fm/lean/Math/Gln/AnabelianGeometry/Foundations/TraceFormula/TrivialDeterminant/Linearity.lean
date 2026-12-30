import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.TrivialDeterminant.Statements

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem frobeniusOperatorLinear_holds : FrobeniusOperatorLinear := by
  intro k F _ _ _ _ p a s C hS H
  obtain ⟨hp, hch, _, _, hs, _⟩ := hS
  have : Fact p.Prime := ⟨hp⟩
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  refine ⟨fun f g => ?_, fun c f => ?_⟩
  · unfold grdFr
    rw [map_add, add_pow_char_pow, mul_add]
  · unfold grdFr
    obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq c (pow_pos hp.pos a)
    have h1 : s.σ.symm (algebraMap k F c) = algebraMap k F c' := by
      rw [RingEquiv.symm_apply_eq, hs, hc']
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, h1, mul_pow, ← map_pow, hc']
    ring

end G
end PadicSections
