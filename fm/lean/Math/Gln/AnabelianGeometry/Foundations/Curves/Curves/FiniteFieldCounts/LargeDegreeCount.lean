import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.EffectiveDivisorCountStatement
import Gln.AnabelianGeometry.Foundations.Curves.Curves.LevelVectors.LargeDegreeDimension
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

namespace PadicSections
namespace K

open AbsoluteGrothendieck.ClassGroupPTorsion PadicSections.B

private theorem dg_eq_divisor_deg {k F : Type} [Field k] [Field F] [Algebra k F]
    (hdeg : ∀ V : HPlace k F, V.deg = 1) (E : HDiv k F) : dg E = HDiv.deg E := by
  unfold dg HDiv.deg
  refine Finsupp.sum_congr fun V _ => ?_
  rw [hdeg V]
  simp

theorem invariantEffectiveCountLargeDegree_of_lines (hL : InvariantEffectiveDivisorsAsLines) : PadicSections.K.InvariantEffectiveCountLargeDegree := by
  intro p k F _ _ _ _ hp hc hbar hF g hg m r hr E hE hdE
  obtain ⟨-, -, -, -, -, hdeg, -⟩ := PadicSections.V.CBaseT_base k F hF
  have hdd : dg E = HDiv.deg E := dg_eq_divisor_deg hdeg E
  have hfin : FiniteDimensional k (LSp E) := (hg.1 E).1
  have hdim := finrank_LSp_of_large_degree PadicSections.V.CBaseT_base PadicSections.K.riemannRoch_algClosed hF hg E (by rw [← hdd]; exact hdE)
  have hn : Module.finrank k (LSp E) = (dg E + 1 - g).toNat := by
    rw [hdd]; omega
  have h := hL p k F hp hc hbar hF m r hr E hE hfin
  rw [hn] at h
  rw [Nat.cast_pow (p ^ m.s) r, ← pow_mul]
  exact h

end K
end PadicSections
