import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.AlmostPurity.Statement

open scoped NNReal ENNReal
open Filter Topology

namespace AbsoluteGrothendieck.ResiduesAndForms.C.AlmostPurity

noncomputable def wittCoeffValuationTerm {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] (v : Valuation L ℝ≥0)
    (x : WittVector p L) (k : ℕ) : ℝ≥0 :=
  ((p : ℝ≥0) ^ k)⁻¹ * v (x.coeff k) ^ ((p : ℝ) ^ (-((k : ℝ) + 2)))

def AA {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] (v : Valuation L ℝ≥0) :
    Set (WittVector p L) :=
  {x | Tendsto (wittCoeffValuationTerm v x) atTop (𝓝 0)}

def wAbs_add_le : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] (v : Valuation L ℝ≥0) (n : ℕ) (x y : WittVector p L),
    wAbs v n (x + y) ≤ max (wAbs v n x) (wAbs v n y)

def wAbs_neg_le : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] (v : Valuation L ℝ≥0) (n : ℕ) (x : WittVector p L),
    wAbs v n (-x) ≤ wAbs v n x

def ZeroMemBoundedWitt : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] (v : Valuation L ℝ≥0),
    (0 : WittVector p L) ∈ AA v

def OneMemBoundedWitt : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] (v : Valuation L ℝ≥0),
    (1 : WittVector p L) ∈ AA v

def AddMemBoundedWitt : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] (v : Valuation L ℝ≥0) {x y : WittVector p L} (hx : x ∈ AA v) (hy : y ∈ AA v),
    x + y ∈ AA v

def NegMemBoundedWitt : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] (v : Valuation L ℝ≥0) {x : WittVector p L} (hx : x ∈ AA v),
    -x ∈ AA v

end AbsoluteGrothendieck.ResiduesAndForms.C.AlmostPurity
