

namespace DualWitness

structure DiscreteWitness where
  w0 : Int
  w1 : Int
  h_bound0 : w0.natAbs ≤ 1
  h_bound1 : w1.natAbs ≤ 1

structure StateDifference where
  diff0 : Int
  diff1 : Int

def trace_norm (d : StateDifference) : Nat :=
  d.diff0.natAbs + d.diff1.natAbs

def dual_pairing (w : DiscreteWitness) (d : StateDifference) : Int :=
  w.w0 * d.diff0 + w.w1 * d.diff1

theorem dual_witness_certifies_trace_distance (w : DiscreteWitness) (d : StateDifference) :
    (dual_pairing w d).natAbs ≤ trace_norm d := by
  dsimp [dual_pairing, trace_norm]
  have h_tri : (w.w0 * d.diff0 + w.w1 * d.diff1).natAbs ≤ (w.w0 * d.diff0).natAbs + (w.w1 * d.diff1).natAbs :=
    Int.natAbs_add_le (w.w0 * d.diff0) (w.w1 * d.diff1)
  rw [Int.natAbs_mul, Int.natAbs_mul] at h_tri
  have h0 : w.w0.natAbs * d.diff0.natAbs ≤ 1 * d.diff0.natAbs :=
    Nat.mul_le_mul_right d.diff0.natAbs w.h_bound0
  have h1 : w.w1.natAbs * d.diff1.natAbs ≤ 1 * d.diff1.natAbs :=
    Nat.mul_le_mul_right d.diff1.natAbs w.h_bound1
  rw [Nat.one_mul] at h0 h1
  have h_sum := Nat.add_le_add h0 h1
  exact Nat.le_trans h_tri h_sum

inductive SignVal
  | Pos : SignVal
  | Neg : SignVal
  deriving DecidableEq, Repr

def mulSign : SignVal → SignVal → SignVal
  | SignVal.Pos, s => s
  | SignVal.Neg, SignVal.Pos => SignVal.Neg
  | SignVal.Neg, SignVal.Neg => SignVal.Pos

structure MagicSquareAssignment where
  m11 : SignVal
  m12 : SignVal
  m13 : SignVal
  m21 : SignVal
  m22 : SignVal
  m23 : SignVal
  m31 : SignVal
  m32 : SignVal
  m33 : SignVal

def row1_prod (s : MagicSquareAssignment) : SignVal := mulSign (mulSign s.m11 s.m12) s.m13
def row2_prod (s : MagicSquareAssignment) : SignVal := mulSign (mulSign s.m21 s.m22) s.m23
def row3_prod (s : MagicSquareAssignment) : SignVal := mulSign (mulSign s.m31 s.m32) s.m33

def col1_prod (s : MagicSquareAssignment) : SignVal := mulSign (mulSign s.m11 s.m21) s.m31
def col2_prod (s : MagicSquareAssignment) : SignVal := mulSign (mulSign s.m12 s.m22) s.m32
def col3_prod (s : MagicSquareAssignment) : SignVal := mulSign (mulSign s.m13 s.m23) s.m33

def total_row_prod (s : MagicSquareAssignment) : SignVal :=
  mulSign (mulSign (row1_prod s) (row2_prod s)) (row3_prod s)

def total_col_prod (s : MagicSquareAssignment) : SignVal :=
  mulSign (mulSign (col1_prod s) (col2_prod s)) (col3_prod s)

theorem total_row_eq_total_col (s : MagicSquareAssignment) :
    total_row_prod s = total_col_prod s := by
  obtain ⟨m11, m12, m13, m21, m22, m23, m31, m32, m33⟩ := s
  cases m11 <;> cases m12 <;> cases m13 <;>
  cases m21 <;> cases m22 <;> cases m23 <;>
  cases m31 <;> cases m32 <;> cases m33 <;>
  rfl

theorem mermin_peres_parity_obstruction (s : MagicSquareAssignment) :
    row1_prod s = SignVal.Pos →
    row2_prod s = SignVal.Pos →
    row3_prod s = SignVal.Pos →
    col1_prod s = SignVal.Pos →
    col2_prod s = SignVal.Pos →
    col3_prod s = SignVal.Neg →
    False := by
  intro hr1 hr2 hr3 hc1 hc2 hc3
  have h_row : total_row_prod s = SignVal.Pos := by
    dsimp [total_row_prod]
    rw [hr1, hr2, hr3]
    rfl
  have h_col : total_col_prod s = SignVal.Neg := by
    dsimp [total_col_prod]
    rw [hc1, hc2, hc3]
    rfl
  have h_eq := total_row_eq_total_col s
  rw [h_row, h_col] at h_eq
  cases h_eq

#print axioms dual_witness_certifies_trace_distance
#print axioms total_row_eq_total_col
#print axioms mermin_peres_parity_obstruction

end DualWitness

private def l5aProvenance : String :=
  "Origin: lean4/DualWitness.lean Claim: dual_witness_certifies_trace_distance AuthorityEffect: None Scope Fence: this file does not claim unproved continuum physics and does not inherit authority beyond its proved statements Level: L5"

namespace DualWitness

-- ============================================================================
-- Stage 09 (`TFQ-0316`, `TFQ-0298`): Arbitrary-Length Sesquilinear Pairing &
-- Gram-Indexed Bra-Ket Section Non-Canonicity
-- ============================================================================

/-- Gaussian integer amplitude `re + im * i` (`Z[i]`) in pure Lean 4 core. -/
structure GaussAmp where
  re : Int
  im : Int
  deriving DecidableEq, Repr

def gaZero : GaussAmp := ⟨0, 0⟩
def gaOne : GaussAmp := ⟨1, 0⟩

def gaAdd (a b : GaussAmp) : GaussAmp :=
  ⟨a.re + b.re, a.im + b.im⟩

def gaConj (a : GaussAmp) : GaussAmp :=
  ⟨a.re, -a.im⟩

def gaMul (a b : GaussAmp) : GaussAmp :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩

def gaScale (w : Int) (a : GaussAmp) : GaussAmp :=
  ⟨w * a.re, w * a.im⟩

def gaNormSq (a : GaussAmp) : Int :=
  a.re * a.re + a.im * a.im

/-- Arbitrary-length Hermitian sesquilinear pairing `⟨us, vs⟩ = ∑_k conj(u_k) v_k` (`TFQ-0316`). -/
def sesqPairList : List GaussAmp → List GaussAmp → GaussAmp
  | [], _ => gaZero
  | _, [] => gaZero
  | u :: us, v :: vs => gaAdd (gaMul (gaConj u) v) (sesqPairList us vs)

/-- Arbitrary-length squared L2 norm `∑_k |u_k|^2` (`TFQ-0316`). -/
def sesqNormSqList : List GaussAmp → Int
  | [] => 0
  | u :: us => gaNormSq u + sesqNormSqList us

theorem gaConj_add (a b : GaussAmp) :
    gaConj (gaAdd a b) = gaAdd (gaConj a) (gaConj b) := by
  cases a; cases b
  simp [gaConj, gaAdd, Int.neg_add]

theorem gaTerm_conj_symm (u v : GaussAmp) :
    gaMul (gaConj u) v = gaConj (gaMul (gaConj v) u) := by
  cases u with
  | mk ur ui =>
    cases v with
    | mk vr vi =>
      simp only [gaMul, gaConj, Int.mul_neg, Int.neg_neg,
        Int.sub_eq_add_neg, Int.neg_add, Int.mul_comm, GaussAmp.mk.injEq]
      exact ⟨trivial, Int.add_comm _ _⟩

/-- Conjugate symmetry of the arbitrary-length sesquilinear pairing (`TFQ-0316`):
`⟨us, vs⟩ = conj(⟨vs, us⟩)`. -/
theorem sesqPairList_conj_symm : ∀ (us vs : List GaussAmp),
    sesqPairList us vs = gaConj (sesqPairList vs us)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | u :: us, v :: vs => by
    simp only [sesqPairList]
    rw [gaConj_add, ← gaTerm_conj_symm u v, ← sesqPairList_conj_symm us vs]

theorem int_sq_nonneg_core (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · rw [← Int.neg_mul_neg]
    exact Int.mul_nonneg (Int.neg_nonneg.mpr h) (Int.neg_nonneg.mpr h)

theorem int_sq_pos_core {a : Int} (h : a ≠ 0) : 0 < a * a := by
  rcases Int.lt_trichotomy a 0 with hneg | hz | hpos
  · rw [← Int.neg_mul_neg]
    have hp : 0 < -a := Int.neg_pos.mpr hneg
    exact Int.mul_pos hp hp
  · exact absurd hz h
  · exact Int.mul_pos hpos hpos

theorem gaNormSq_nonneg (a : GaussAmp) : 0 ≤ gaNormSq a := by
  unfold gaNormSq
  exact Int.add_nonneg (int_sq_nonneg_core a.re) (int_sq_nonneg_core a.im)

theorem gaNormSq_pos_of_ne_zero (u : GaussAmp) (hu : u ≠ gaZero) : 0 < gaNormSq u := by
  have hcase : u.re ≠ 0 ∨ u.im ≠ 0 := by
    by_cases hr : u.re = 0
    · by_cases hi : u.im = 0
      · exfalso
        apply hu
        cases u
        dsimp at hr hi
        subst hr; subst hi
        rfl
      · exact Or.inr hi
    · exact Or.inl hr
  unfold gaNormSq
  have h1 := int_sq_nonneg_core u.re
  have h2 := int_sq_nonneg_core u.im
  rcases hcase with h | h
  · have h3 := int_sq_pos_core h
    omega
  · have h3 := int_sq_pos_core h
    omega

theorem sesqNormSqList_nonneg : ∀ (us : List GaussAmp), 0 ≤ sesqNormSqList us
  | [] => Int.le_refl 0
  | u :: us => Int.add_nonneg (gaNormSq_nonneg u) (sesqNormSqList_nonneg us)

/-- Positive definiteness on arbitrary-length amplitude lists (`TFQ-0316`):
every list with a nonzero head amplitude `u ≠ 0` has strictly positive squared norm
`0 < sesqNormSqList (u :: us)`. -/
theorem sesqNormSqList_pos_of_ne_zero (u : GaussAmp) (us : List GaussAmp) (hu : u ≠ gaZero) :
    0 < sesqNormSqList (u :: us) := by
  dsimp [sesqNormSqList]
  have hhead := gaNormSq_pos_of_ne_zero u hu
  have htail := sesqNormSqList_nonneg us
  omega

/-- Gram-indexed bra section `⟨us|_w (vs) = ∑_k w_k conj(u_k) v_k` (`TFQ-0316`, `TFQ-0298`). -/
def gramBraSection : List Int → List GaussAmp → List GaussAmp → GaussAmp
  | [], _, _ => gaZero
  | _, [], _ => gaZero
  | _, _, [] => gaZero
  | w :: ws, u :: us, v :: vs =>
      gaAdd (gaScale w (gaMul (gaConj u) v)) (gramBraSection ws us vs)

/-- Gram-Indexed Bra-Ket Section Non-Canonicity (`TFQ-0316`, `TFQ-0298`):
The antilinear ket-to-bra map `|u⟩ ↦ ⟨u|_G` depends on the chosen positive-definite Gram weight
list `G = diag(w_0, w_1)`: for the two positive-definite Gram metrics `w_std = [1, 1]` and
`w_weighted = [1, 2]`, whenever `conj(u_1) * v_1 ≠ 0`, the induced bra functionals disagree on
`[v_0, v_1]`. -/
theorem gramBraSection_non_canonical (u0 u1 v0 v1 : GaussAmp)
    (hne : gaMul (gaConj u1) v1 ≠ gaZero) :
    gramBraSection [1, 1] [u0, u1] [v0, v1] ≠
      gramBraSection [1, 2] [u0, u1] [v0, v1] := by
  intro heq
  have hre := congrArg GaussAmp.re heq
  have him := congrArg GaussAmp.im heq
  dsimp [gramBraSection, gaAdd, gaScale, gaZero] at hre him
  have hre0 : (gaMul (gaConj u1) v1).re = 0 := by omega
  have him0 : (gaMul (gaConj u1) v1).im = 0 := by omega
  apply hne
  cases h : gaMul (gaConj u1) v1 with
  | mk r i =>
    rw [h] at hre0 him0
    dsimp at hre0 him0
    subst hre0; subst him0
    rfl

#print axioms sesqPairList_conj_symm
#print axioms sesqNormSqList_pos_of_ne_zero
#print axioms gramBraSection_non_canonical

end DualWitness

