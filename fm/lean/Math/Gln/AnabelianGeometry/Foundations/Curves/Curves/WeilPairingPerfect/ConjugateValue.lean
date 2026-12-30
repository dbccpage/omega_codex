import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.Defs

namespace PadicSections
namespace K

open B V

theorem coverPlace_valuation_const_eq_one {k F' : Type} [Field k] [Field F'] [Algebra k F'] (Q : HPlace k F')
    (z : k) (hz : z ≠ 0) : Q.1.valuation (algebraMap k F' z) = 1 := by
  have h1 := (Q.1.valuation_le_one_iff _).2 (Q.2.1 z)
  have h2 := (Q.1.valuation_le_one_iff _).2 (Q.2.1 z⁻¹)
  have h3 : Q.1.valuation (algebraMap k F' z) * Q.1.valuation (algebraMap k F' z⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hz, map_one, map_one]
  have h4 : Q.1.valuation (algebraMap k F' z) * Q.1.valuation (algebraMap k F' z⁻¹) ≤
      Q.1.valuation (algebraMap k F' z) * 1 := by gcongr
  rw [h3, mul_one] at h4
  exact le_antisymm h1 h4

theorem kummerRootValueAtConjugatePlace_holds : KummerRootValueAtConjugatePlace := by
  intro k F F' _ _ _ _ _ _ _ _ l f D c hstd Q a ha
  obtain ⟨-, -, hl, -, -, -⟩ := hstd
  have hζ0 : c.ζ ≠ 0 := c.hζ.ne_zero hl.ne_zero
  have h1 : c.y = algebraMap k F' c.ζ * c.si.symm c.y := by
    conv_lhs => rw [← c.si.symm_apply_apply c.y]
    rw [c.hsi, map_mul, ClPerf_keep (k := k)]
  have hsy : c.si.symm c.y = algebraMap k F' c.ζ⁻¹ * c.y := by
    calc c.si.symm c.y = algebraMap k F' c.ζ⁻¹ * (algebraMap k F' c.ζ * c.si.symm c.y) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hζ0, map_one, one_mul]
      _ = _ := by rw [← h1]
  unfold IsValueAtPlace at ha ⊢
  have key : (HPlace.push (ConstantPreservingAut₄ (k := k) c.si) Q).1.valuation (c.y - algebraMap k F' (c.ζ⁻¹ * a)) <
      (HPlace.push (ConstantPreservingAut₄ (k := k) c.si) Q).1.valuation 1 := by
    rw [HPlace.push_lt_iff]
    have e1 : (ConstantPreservingAut₄ (k := k) c.si).σ.symm (c.y - algebraMap k F' (c.ζ⁻¹ * a)) =
        algebraMap k F' c.ζ⁻¹ * (c.y - algebraMap k F' a) := by
      show c.si.symm (c.y - algebraMap k F' (c.ζ⁻¹ * a)) = _
      rw [map_sub, hsy, ClPerf_keep (k := k), map_mul, mul_sub]
    rw [e1, map_one, map_one, map_mul, coverPlace_valuation_const_eq_one Q _ (inv_ne_zero hζ0), one_mul]
    exact ha
  simpa using key

end K
end PadicSections
