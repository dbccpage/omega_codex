import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.AlmostPurity.UltrametricBound

open scoped NNReal ENNReal
open Filter Topology

namespace AbsoluteGrothendieck.ResiduesAndForms.C.AlmostPurity

theorem wAbs_add_le_thm {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] (v : Valuation L ℝ≥0)
    (n : ℕ) (x y : WittVector p L) : wAbs v n (x + y) ≤ max (wAbs v n x) (wAbs v n y) :=
  wAbs_add_le_max v n x y

theorem wAbs_neg_le_thm {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] (v : Valuation L ℝ≥0)
    (n : ℕ) (x : WittVector p L) : wAbs v n (-x) ≤ wAbs v n x :=
  wAbs_neg_le_wAbs v n x

theorem boundedWitt_zero_mem {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] (v : Valuation L ℝ≥0) :
    (0 : WittVector p L) ∈ AA v :=
  zero_mem_boundedWitt v

theorem boundedWitt_one_mem {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] (v : Valuation L ℝ≥0) :
    (1 : WittVector p L) ∈ AA v :=
  one_mem_boundedWitt v

theorem boundedWitt_add_mem {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] (v : Valuation L ℝ≥0)
    {x y : WittVector p L} (hx : x ∈ AA v) (hy : y ∈ AA v) : x + y ∈ AA v :=
  add_mem_boundedWitt v hx hy

theorem boundedWitt_neg_mem {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] (v : Valuation L ℝ≥0)
    {x : WittVector p L} (hx : x ∈ AA v) : -x ∈ AA v :=
  neg_mem_boundedWitt v hx

end AbsoluteGrothendieck.ResiduesAndForms.C.AlmostPurity
