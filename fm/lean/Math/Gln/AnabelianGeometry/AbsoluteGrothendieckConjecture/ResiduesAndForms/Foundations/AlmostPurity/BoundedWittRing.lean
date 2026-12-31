import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.AlmostPurity.Submultiplicativity

open scoped NNReal ENNReal
open Filter Topology

namespace AbsoluteGrothendieck.ResiduesAndForms.C.AlmostPurity

theorem wAbs_teich_thm {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [CharP L p] [PerfectRing L p]
    (v : Valuation L ℝ≥0) (n k : ℕ) (a : L) :
    wAbs v n (WittVector.teichmuller p a * (p : WittVector p L) ^ k) =
      ((((p : ℝ≥0) ^ k)⁻¹ * v a ^ ((p : ℝ) ^ (-((n : ℝ) + 2))) : ℝ≥0) : ℝ≥0∞) :=
  wAbs_teichmuller_mul_p_pow v n k a

theorem wAbs_mul_le_thm {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [CharP L p] [PerfectRing L p]
    (v : Valuation L ℝ≥0) (n : ℕ) (x y : WittVector p L) :
    wAbs v n (x * y) ≤ wAbs v n x * wAbs v n y :=
  wAbs_mul_le_mul v n x y

theorem boundedWitt_mul_mem {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [CharP L p] [PerfectRing L p]
    (v : Valuation L ℝ≥0) {x y : WittVector p L} (hx : x ∈ AA v) (hy : y ∈ AA v) :
    x * y ∈ AA v :=
  mul_mem_boundedWitt v hx hy

end AbsoluteGrothendieck.ResiduesAndForms.C.AlmostPurity
