import Std

/-! Row-ratio multisets supported on the sixth roots of unity.
Let z = exp(i*pi/3). A pair (a,b) is the coefficient vector of a + b*z,
with z² = z - 1. Cubing a sixth root gives +1 or -1 according to parity.
The two zero moments are inputs, as they are for distinct rows of a
Hadamard matrix whose entrywise square is also Hadamard. -/
namespace MUB.CubeFibers

structure Counts where
  n0 : Nat
  n1 : Nat
  n2 : Nat
  n3 : Nat
  n4 : Nat
  n5 : Nat
  deriving DecidableEq

def Counts.size (c : Counts) := c.n0 + c.n1 + c.n2 + c.n3 + c.n4 + c.n5

def evenSum (c : Counts) : Int × Int :=
  ((c.n0 : Int) - c.n2, (c.n2 : Int) - c.n4)

def oddSum (c : Counts) : Int × Int :=
  ((c.n5 : Int) - c.n3, (c.n1 : Int) - c.n5)

def firstMoment (c : Counts) : Int × Int :=
  ((evenSum c).1 + (oddSum c).1, (evenSum c).2 + (oddSum c).2)

def secondMoment (c : Counts) : Int × Int :=
  ((c.n0 : Int) + c.n3 - c.n1 - c.n4, (c.n1 : Int) + c.n4 - c.n2 - c.n5)

theorem zero_moments_iff (c : Counts) :
    (firstMoment c = (0, 0) ∧ secondMoment c = (0, 0)) ↔
      (c.n0 = c.n2 ∧ c.n2 = c.n4 ∧ c.n1 = c.n3 ∧ c.n3 = c.n5) := by
  simp only [firstMoment, evenSum, oddSum, secondMoment, Prod.mk.injEq]
  omega

theorem cube_fibers_cancel (c : Counts) (h₁ : firstMoment c = (0, 0))
    (h₂ : secondMoment c = (0, 0)) : evenSum c = (0, 0) ∧ oddSum c = (0, 0) := by
  obtain ⟨h0, h2, h1, h3⟩ := (zero_moments_iff c).mp ⟨h₁, h₂⟩
  simp [evenSum, oddSum, h0, h2, h1, h3]

theorem six_entry_histograms (c : Counts) (n : c.size = 6) :
    (firstMoment c = (0, 0) ∧ secondMoment c = (0, 0)) ↔
      (c = ⟨2,0,2,0,2,0⟩ ∨ c = ⟨1,1,1,1,1,1⟩ ∨ c = ⟨0,2,0,2,0,2⟩) := by
  rw [zero_moments_iff]
  cases c
  simp only [Counts.size] at n
  simp only [Counts.mk.injEq]
  omega

/-- Three copies of 1 and three of -1 have zero first moment only. -/
theorem first_moment_alone :
    let c : Counts := ⟨3,0,0,3,0,0⟩
    firstMoment c = (0,0) ∧ secondMoment c = (6,0) ∧ evenSum c = (3,0) := by decide

end MUB.CubeFibers
