import Mathlib

/-!
RW001: exact local Ponzano–Regge 2↔3 benchmark.
Boundary labels are doubled SU(2) spins. W and equilateral take ordinary spins; no floating point in the finite identities.
The common boundary square root is factored out before comparing amplitudes.
This is a Lean candidate, not a kernel-verified artifact.
-/

namespace RW001

def tri (a b c : ℕ) : Bool :=
  decide ((a+b+c)%2 = 0 ∧ a ≤ b+c ∧ b ≤ a+c ∧ c ≤ a+b)

def fact (n : ℕ) : ℚ := n.factorial

def delta2 (a b c : ℕ) : ℚ :=
  if tri a b c then
    fact ((a+b-c)/2) * fact ((a+c-b)/2) * fact ((b+c-a)/2) /
      fact ((a+b+c)/2+1)
  else 0

def racah (a b c d e f : ℕ) : ℚ :=
  if tri a b c && tri a e f && tri d b f && tri d e c then
    let q1 := (a+b+c)/2
    let q2 := (a+e+f)/2
    let q3 := (d+b+f)/2
    let q4 := (d+e+c)/2
    let p1 := (a+b+d+e)/2
    let p2 := (a+c+d+f)/2
    let p3 := (b+c+e+f)/2
    let lo := max (max q1 q2) (max q3 q4)
    let hi := min p1 (min p2 p3)
    (Finset.Icc lo hi).sum fun z =>
      (-1 : ℚ)^z * fact (z+1) /
      (fact (z-q1) * fact (z-q2) * fact (z-q3) * fact (z-q4) *
       fact (p1-z) * fact (p2-z) * fact (p3-z))
  else 0

-- The rational family {j j x; j j j}, for ordinary integer j,x.
def W (j x : ℕ) : ℚ :=
  delta2 (2*j) (2*j) (2*j) * delta2 (2*j) (2*j) (2*x) *
    racah (2*j) (2*j) (2*x) (2*j) (2*j) (2*j)

structure Boundary where
  ab : ℕ
  bc : ℕ
  ac : ℕ
  ad : ℕ
  bd : ℕ
  cd : ℕ
  ae : ℕ
  be : ℕ
  ce : ℕ

def Boundary.valid (b : Boundary) : Bool :=
  tri b.ab b.ad b.bd && tri b.bc b.bd b.cd && tri b.ac b.ad b.cd &&
  tri b.ab b.ae b.be && tri b.bc b.be b.ce && tri b.ac b.ae b.ce

def Boundary.total (b : Boundary) : ℕ :=
  b.ab+b.bc+b.ac+b.ad+b.bd+b.cd+b.ae+b.be+b.ce

def left (b : Boundary) : ℚ :=
  delta2 b.ab b.bc b.ac *
    racah b.ab b.bc b.ac b.cd b.ad b.bd *
    racah b.ab b.bc b.ac b.ce b.ae b.be

def right (b : Boundary) : ℚ :=
  (Finset.range (min (b.ad+b.ae) (min (b.bd+b.be) (b.cd+b.ce))+1)).sum
    fun x =>
      (-1 : ℚ)^((b.total+x)/2) * ((x : ℚ)+1) *
      delta2 b.ad b.ae x * delta2 b.bd b.be x * delta2 b.cd b.ce x *
      racah b.ab b.bd b.ad x b.ae b.be *
      racah b.bc b.cd b.bd x b.be b.ce *
      racah b.ac b.cd b.ad x b.ae b.ce

-- Universal theorem target (not proved by finite evaluation).
def PachnerSpec : Prop :=
  ∀ b : Boundary, b.valid = true → left b = right b

def equilateral (j : ℕ) : Boundary :=
  ⟨2*j,2*j,2*j,2*j,2*j,2*j,2*j,2*j,2*j⟩

def equalSpinRhs (j : ℕ) : ℚ :=
  (Finset.range (2*j+1)).sum fun x =>
    (-1 : ℚ)^(3*j+x) * (2*(x : ℚ)+1) * W j x ^ 3

-- Bounded candidates. native_decide trusts compiled evaluation (Lean.ofReduceBool).
example : W 1 1 = 1/6 ∧ W 2 2 = -3/70 ∧ W 3 3 = -1/14 := by
  native_decide

example : ∀ j : Fin 13, W j.val j.val ^ 2 = equalSpinRhs j.val := by
  native_decide

example : ∀ j : Fin 13, left (equilateral j.val) = right (equilateral j.val) := by
  native_decide

def mixed1 : Boundary := ⟨4,4,6,4,4,6,3,1,5⟩
def mixed2 : Boundary := ⟨6,2,4,5,3,1,4,4,6⟩
def mixed3 : Boundary := ⟨1,4,3,2,1,5,3,4,6⟩
def mixed4 : Boundary := ⟨5,3,2,5,4,3,0,5,2⟩
def mixed5 : Boundary := ⟨5,0,1,3,4,4,2,3,3⟩

example : mixed1.valid = true ∧ left mixed1 = 181440 ∧ right mixed1 = 181440 := by
  native_decide
example : mixed2.valid = true ∧ left mixed2 = 26880 ∧ right mixed2 = 26880 := by
  native_decide
example : mixed3.valid = true ∧ left mixed3 = 6720 ∧ right mixed3 = 6720 := by
  native_decide
example : mixed4.valid = true ∧ left mixed4 = 5040 ∧ right mixed4 = 5040 := by
  native_decide
example : mixed5.valid = true ∧ left mixed5 = 0 ∧ right mixed5 = 0 := by
  native_decide

-- Leading semiclassical formula; the actual limit proof is a separate task.
noncomputable def edge (j : ℕ) : ℝ := (j : ℝ) + 1/2
noncomputable def volume (j : ℕ) : ℝ := edge j ^ 3 / (6*Real.sqrt 2)
noncomputable def scale (j : ℕ) : ℝ := Real.sqrt (12*Real.pi*volume j)
noncomputable def phase (j : ℕ) : ℝ := 6*edge j*Real.arccos (-1/3) + Real.pi/4
noncomputable def leading (j : ℕ) : ℝ := Real.cos (phase j) / scale j

def SemiclassicalSpec : Prop :=
  Filter.Tendsto
    (fun j : ℕ => scale j * ((W j j : ℝ) - leading j))
    Filter.atTop (nhds 0)

end RW001
