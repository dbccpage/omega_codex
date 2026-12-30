import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.ConvexSupremum

noncomputable section
namespace FormsAsCovers.Boundary
open Grand Grand.Entry Grand.Limit
variable {n : ℕ} {P : Type}

def fibre (c : Chain n) (N : ℕ) : ℝ := c.z + c.zp N

def Tiny (c : P → Chain n) (u : P → ℝ) : Prop := ∃ N ≠ 0, ∃ C, ∀ p, |u p| ≤ C * fibre (c p) N

export Infinity.Patch (HasUnits)

def stopTime (c : Chain n) (w : ℝ) : ℝ := (Classical.arbitrary (Atoms c (.int 1))).stop w

structure IsCut (w : ℝ) (T : Chain n → ℝ) : Prop where
  stop_le : ∃ C, ∀ c, stopTime c w - C * c.z ≤ T c
  le_stop : ∃ r > 0, ∀ c, T c ≤ stopTime c r
  concave {P : Type} [Divisors P] {c : P → Chain n} : HasUnits c → ∃ v, IsConvex v ∧ Tiny c fun p => T (c p) + v p

def cutTime (c : Chain n) (w : ℝ) : ℝ := Classical.epsilon (IsCut w) c

def radiusAt (c : Chain n) (τ : ℝ) : ℝ := sSup {s | c.Atomic s ∧ c.time 1 s < τ}

def cutRadius (c : Chain n) (w : ℝ) : ℝ := radiusAt c (cutTime c w)

def half (c : Chain n) (w : ℝ) : Test (Fin n) ℝ →ₗ[ℝ] ℝ := c.upto (cutRadius c w)

end FormsAsCovers.Boundary
