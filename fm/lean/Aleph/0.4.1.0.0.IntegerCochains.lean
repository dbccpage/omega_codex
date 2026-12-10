import Aleph.«0.4.0.0.0.CyclePeriod»

/-!
Three integer edge values with two vertex potentials. The induced coboundary is nilpotent and orthogonal to every cochain satisfying the two harmonic equations.
-/

namespace MSSN.Level17

/-- The three integer edge values of the restricted cycle. -/
structure Cochain1 where
  e1 : Int
  e2 : Int
  e3 : Int
  deriving DecidableEq, Repr

def zeroCochain1 : Cochain1 := ⟨0, 0, 0⟩

def addCochain1 (a b : Cochain1) : Cochain1 :=
  ⟨a.e1 + b.e1, a.e2 + b.e2, a.e3 + b.e3⟩

def dotProduct1 (a b : Cochain1) : Int :=
  a.e1 * b.e1 + a.e2 * b.e2 + a.e3 * b.e3

/-- Coboundary operator d₀ mapping 0-cochains (node potentials v1, v2)
    to 1-cochains along 3 oriented edges:
    e1 = v2 - v1, e2 = v1 - v2, e3 = 0. -/
def d0 (v1 v2 : Int) : Cochain1 :=
  ⟨v2 - v1, v1 - v2, 0⟩

/-- Cocycle operator d₁ mapping 1-cochains to 2-cochain face curl:
    curl = e1 + e2 + e3. -/
def d1 (c : Cochain1) : Int :=
  c.e1 + c.e2 + c.e3

/-- Theorem: Coboundary nilpotence d₁ ∘ d₀ = 0. -/
theorem coboundary_nilpotent (v1 v2 : Int) :
    d1 (d0 v1 v2) = 0 := by
  unfold d1 d0
  simp
  omega

/-- Adjoint operator d₀* (divergence) mapping 1-cochains to 0-cochain:
    div = e1 - e2. -/
def d0_star (c : Cochain1) : Int :=
  c.e1 - c.e2

/-- Harmonic 1-cochains are simultaneously curl-free and divergence-free:
    d₁(c) = 0 and d₀*(c) = 0. -/
def isHarmonic (c : Cochain1) : Prop :=
  d1 c = 0 ∧ d0_star c = 0

/-- Orthogonality of Exact cochains and Harmonic cochains:
    For any exact cochain im(d₀) and harmonic cochain h ∈ H¹,
    their discrete inner product vanishes identically: ⟨d₀ v, h⟩ = 0. -/
theorem exact_harmonic_orthogonal (v1 v2 : Int) (h : Cochain1) (hh : isHarmonic h) :
    dotProduct1 (d0 v1 v2) h = 0 := by
  rcases hh with ⟨_hCurl, hDiv⟩
  unfold dotProduct1 d0
  unfold d0_star at hDiv
  simp
  have he : h.e1 = h.e2 := by omega
  rw [he]
  have hDistrib : (v2 - v1) * h.e2 + (v1 - v2) * h.e2 = ((v2 - v1) + (v1 - v2)) * h.e2 := by
    rw [Int.add_mul]
  rw [hDistrib]
  have hZero : (v2 - v1) + (v1 - v2) = 0 := by omega
  rw [hZero]
  exact Int.zero_mul _

/-- Exact and Harmonic Disjointness:
    If a cochain is simultaneously exact and harmonic, its first two edge flows vanish. -/
theorem exact_harmonic_flow_vanishes (v1 v2 : Int) (hHarm : isHarmonic (d0 v1 v2)) :
    (d0 v1 v2).e1 = 0 ∧ (d0 v1 v2).e2 = 0 := by
  rcases hHarm with ⟨_, hDiv⟩
  unfold d0 d0_star at *
  simp at *
  omega

#print axioms coboundary_nilpotent
#print axioms exact_harmonic_orthogonal
#print axioms exact_harmonic_flow_vanishes

end MSSN.Level17

namespace Aleph.CyclePeriod

/-- Coordinates in cycle edge order 0→1, 1→2, 2→0. -/
def threeValues (x y z : Int) : Fin 3 → Int
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => y
  | ⟨2, _⟩ => z

def fromCochain (c : MSSN.Level17.Cochain1) : C1 := threeValues c.e1 c.e2 c.e3

theorem period_fromCochain (c : MSSN.Level17.Cochain1) : period (fromCochain c) = MSSN.Level17.d1 c :=
  rfl

/-- The restricted two-potential model identifies vertices 0 and 2 of the cycle. -/
theorem from_restricted_d0 (x y : Int) :
    fromCochain (MSSN.Level17.d0 x y) = d0 (threeValues x y x) := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => simp [fromCochain, MSSN.Level17.d0, d0, threeValues, tgt, src]

#print axioms from_restricted_d0

end Aleph.CyclePeriod
