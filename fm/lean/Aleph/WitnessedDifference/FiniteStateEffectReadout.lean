import Aleph.«1.1.0.0.28.FiniteHermitianization»

/-!
# Certified finite states, effects and a trace readout

This module starts from the exact Gaussian-rational carrier constructed by
`FiniteHermitianization`.  In dimension two, a nonzero factor `B` presents the
normalized positive state `B†B / ‖B‖²_F`.  Two factors `C,D` present a binary
effect exactly when `C†C + D†D = I`.

The accepted probability is computed from the submitted factors as

`‖C B†‖²_F / ‖B‖²_F`.

The file proves exact positivity, normalization and the upper bound.  The
choice of this state/effect certificate language and readout is supplied; it
is not derived from primitive difference, dagger or Hermitianization alone.
Lean core only.
-/

namespace WitnessedDifference.FiniteStateEffectReadout

open WitnessedDifference.FiniteHermitianization

set_option linter.checkUnivs false
set_option linter.unusedSimpArgs false

/-! ## Exact two-by-two Gaussian-rational matrices -/

structure GMatrix2 where
  a00 : GaussianRat
  a01 : GaussianRat
  a10 : GaussianRat
  a11 : GaussianRat
  deriving DecidableEq

theorem matrix_ext {A B : GMatrix2}
    (h00 : A.a00 = B.a00) (h01 : A.a01 = B.a01)
    (h10 : A.a10 = B.a10) (h11 : A.a11 = B.a11) : A = B := by
  cases A
  cases B
  simp only [GMatrix2.mk.injEq] at h00 h01 h10 h11 ⊢
  exact ⟨h00, h01, h10, h11⟩

def mzero : GMatrix2 := ⟨gzero, gzero, gzero, gzero⟩
def midentity : GMatrix2 := ⟨gone, gzero, gzero, gone⟩
def madd (A B : GMatrix2) : GMatrix2 :=
  ⟨gadd A.a00 B.a00, gadd A.a01 B.a01,
    gadd A.a10 B.a10, gadd A.a11 B.a11⟩
def mscale (r : Rat) (A : GMatrix2) : GMatrix2 :=
  ⟨⟨r * A.a00.re, r * A.a00.im⟩,
   ⟨r * A.a01.re, r * A.a01.im⟩,
   ⟨r * A.a10.re, r * A.a10.im⟩,
   ⟨r * A.a11.re, r * A.a11.im⟩⟩
def mdagger (A : GMatrix2) : GMatrix2 :=
  ⟨gconj A.a00, gconj A.a10, gconj A.a01, gconj A.a11⟩
def mmul (A B : GMatrix2) : GMatrix2 :=
  ⟨gadd (gmul A.a00 B.a00) (gmul A.a01 B.a10),
   gadd (gmul A.a00 B.a01) (gmul A.a01 B.a11),
   gadd (gmul A.a10 B.a00) (gmul A.a11 B.a10),
   gadd (gmul A.a10 B.a01) (gmul A.a11 B.a11)⟩
def gram (A : GMatrix2) : GMatrix2 := mmul (mdagger A) A
def mtrace (A : GMatrix2) : GaussianRat := gadd A.a00 A.a11
def frobeniusSquare (A : GMatrix2) : Rat :=
  gnorm A.a00 + gnorm A.a01 + gnorm A.a10 + gnorm A.a11

theorem mmul_identity_right (A : GMatrix2) : mmul A midentity = A := by
  cases A
  apply matrix_ext <;>
    apply gaussian_ext <;>
      simp only [mmul, midentity, gmul, gadd, gone, gzero] <;> rat_ring

theorem gadd_assoc (a b c : GaussianRat) :
    gadd (gadd a b) c = gadd a (gadd b c) := by
  apply gaussian_ext <;> simp only [gadd] <;> exact Q.add_assoc _ _ _

theorem gadd_comm (a b : GaussianRat) : gadd a b = gadd b a := by
  apply gaussian_ext <;> simp only [gadd] <;> exact Q.add_comm _ _

theorem gmul_add (a b c : GaussianRat) :
    gmul a (gadd b c) = gadd (gmul a b) (gmul a c) := by
  apply gaussian_ext <;> simp only [gmul, gadd] <;> rat_ring

theorem gmul_assoc (a b c : GaussianRat) :
    gmul (gmul a b) c = gmul a (gmul b c) := by
  apply gaussian_ext <;> simp only [gmul] <;> rat_ring

theorem gmul_comm (a b : GaussianRat) : gmul a b = gmul b a := by
  apply gaussian_ext <;> simp only [gmul] <;> rat_ring

theorem gmul_conj (a : GaussianRat) : gmul (gconj a) a = ⟨gnorm a, 0⟩ := by
  apply gaussian_ext <;> simp only [gmul, gconj, gnorm] <;> rat_ring

theorem gconj_gadd (a b : GaussianRat) :
    gconj (gadd a b) = gadd (gconj a) (gconj b) := by
  apply gaussian_ext <;> simp only [gconj, gadd] <;> rat_ring

theorem gconj_gmul (a b : GaussianRat) :
    gconj (gmul a b) = gmul (gconj b) (gconj a) := by
  apply gaussian_ext <;> simp only [gconj, gmul] <;> rat_ring

theorem gconj_invol (a : GaussianRat) : gconj (gconj a) = a := by
  apply gaussian_ext <;> simp only [gconj] <;> rat_ring

theorem gadd_mul (a b c : GaussianRat) :
    gmul (gadd a b) c = gadd (gmul a c) (gmul b c) := by
  rw [gmul_comm, gmul_add, gmul_comm c a, gmul_comm c b]

theorem mmul_assoc (A B C : GMatrix2) :
    mmul (mmul A B) C = mmul A (mmul B C) := by
  apply matrix_ext <;>
    simp only [mmul, gmul_add, gadd_mul, gmul_assoc] <;>
    apply gaussian_ext <;>
    simp only [gadd, Q.add_assoc, Q.add_comm, Q.add_left_comm]

theorem trace_mul_add_right (A E F : GMatrix2) :
    mtrace (mmul A (madd E F)) =
      gadd (mtrace (mmul A E)) (mtrace (mmul A F)) := by
  simp only [mtrace, mmul, madd, gmul_add]
  apply gaussian_ext <;> simp only [gadd, Q.add_assoc, Q.add_comm, Q.add_left_comm]

theorem mtrace_mmul_comm (A B : GMatrix2) :
    mtrace (mmul A B) = mtrace (mmul B A) := by
  simp only [mtrace, mmul, gmul_comm]
  apply gaussian_ext <;> simp only [gadd, Q.add_assoc, Q.add_comm, Q.add_left_comm]

theorem mdagger_invol_local (A : GMatrix2) : mdagger (mdagger A) = A := by
  apply matrix_ext <;> exact gconj_invol _

theorem mdagger_mmul_local (A B : GMatrix2) :
    mdagger (mmul A B) = mmul (mdagger B) (mdagger A) := by
  apply matrix_ext <;>
    simp only [mdagger, mmul, gconj_gadd, gconj_gmul]

theorem trace_gram (A : GMatrix2) :
    mtrace (gram A) = ⟨frobeniusSquare A, 0⟩ := by
  cases A
  apply gaussian_ext <;>
    simp only [mtrace, gram, mmul, mdagger, frobeniusSquare, gadd, gmul,
      gconj, gnorm] <;> rat_ring

theorem frobenius_nonnegative (A : GMatrix2) : 0 ≤ frobeniusSquare A := by
  unfold frobeniusSquare
  exact Q.add_nonneg
    (Q.add_nonneg
      (Q.add_nonneg (gnorm_nonnegative A.a00) (gnorm_nonnegative A.a01))
      (gnorm_nonnegative A.a10))
    (gnorm_nonnegative A.a11)

/-- The trace numerator for two Gram factors is an exact sum of squares. -/
theorem born_numerator_identity (B C : GMatrix2) :
    mtrace (mmul (gram B) (gram C)) =
      ⟨frobeniusSquare (mmul C (mdagger B)), 0⟩ := by
  have h : mtrace (mmul (gram B) (gram C)) = mtrace (gram (mmul C (mdagger B))) := by
    unfold gram
    rw [mdagger_mmul_local, mdagger_invol_local]
    calc
      mtrace (mmul (mmul (mdagger B) B) (mmul (mdagger C) C))
        = mtrace (mmul (mdagger B) (mmul B (mmul (mdagger C) C))) := by rw [mmul_assoc]
      _ = mtrace (mmul (mmul B (mmul (mdagger C) C)) (mdagger B)) := mtrace_mmul_comm _ _
      _ = mtrace (mmul (mmul (mmul B (mdagger C)) C) (mdagger B)) := by rw [← mmul_assoc B (mdagger C) C]
      _ = mtrace (mmul (mmul B (mdagger C)) (mmul C (mdagger B))) := by rw [mmul_assoc (mmul B (mdagger C)) C (mdagger B)]
  exact h.trans (trace_gram (mmul C (mdagger B)))

/-- A complete binary factor pair partitions every state's Frobenius mass. -/
theorem frame_partition (B C D : GMatrix2)
    (complete : madd (gram C) (gram D) = midentity) :
    frobeniusSquare (mmul C (mdagger B)) +
      frobeniusSquare (mmul D (mdagger B)) = frobeniusSquare B := by
  have hc := born_numerator_identity B C
  have hd := born_numerator_identity B D
  have hadd := trace_mul_add_right (gram B) (gram C) (gram D)
  have hid := mmul_identity_right (gram B)
  have hg := trace_gram B
  have chain :
      gadd
          ⟨frobeniusSquare (mmul C (mdagger B)), 0⟩
          ⟨frobeniusSquare (mmul D (mdagger B)), 0⟩ =
        ⟨frobeniusSquare B, 0⟩ := by
    calc
      gadd
          ⟨frobeniusSquare (mmul C (mdagger B)), 0⟩
          ⟨frobeniusSquare (mmul D (mdagger B)), 0⟩ =
        gadd (mtrace (mmul (gram B) (gram C)))
          (mtrace (mmul (gram B) (gram D))) := by rw [hc, hd]
      _ = mtrace (mmul (gram B) (madd (gram C) (gram D))) := hadd.symm
      _ = mtrace (mmul (gram B) midentity) := by rw [complete]
      _ = mtrace (gram B) := by rw [hid]
      _ = ⟨frobeniusSquare B, 0⟩ := hg
  exact congrArg GaussianRat.re chain

/-! ## Certified states, effects and probabilities -/

structure StateFactor where
  factor : GMatrix2
  positiveTrace : 0 < frobeniusSquare factor

structure BinaryEffectFactor where
  accept : GMatrix2
  reject : GMatrix2
  complete : madd (gram accept) (gram reject) = midentity

def probability (state : StateFactor) (effect : BinaryEffectFactor) : Rat :=
  frobeniusSquare (mmul effect.accept (mdagger state.factor)) /
    frobeniusSquare state.factor

def complementProbability (state : StateFactor) (effect : BinaryEffectFactor) : Rat :=
  frobeniusSquare (mmul effect.reject (mdagger state.factor)) /
    frobeniusSquare state.factor

theorem divide_nonnegative (a t : Rat) (ha : 0 ≤ a) (ht : 0 < t) :
    0 ≤ a / t := by
  apply Q.le_of_mul_le_mul_right (c := t)
  · rw [Q.div_mul_cancel (Q.ne_of_gt ht), Q.zero_mul]
    exact ha
  · exact ht

theorem divide_sum_one (a b t : Rat) (sum : a + b = t) (ht : 0 < t) :
    a / t + b / t = 1 := by
  have hn : t ≠ 0 := Q.ne_of_gt ht
  rw [Q.add_div, sum, Q.div_self hn]

theorem probability_nonnegative (state : StateFactor) (effect : BinaryEffectFactor) :
    0 ≤ probability state effect :=
  divide_nonnegative _ _ (frobenius_nonnegative _) state.positiveTrace

theorem complement_probability_nonnegative
    (state : StateFactor) (effect : BinaryEffectFactor) :
    0 ≤ complementProbability state effect :=
  divide_nonnegative _ _ (frobenius_nonnegative _) state.positiveTrace

theorem probability_normalized (state : StateFactor) (effect : BinaryEffectFactor) :
    probability state effect + complementProbability state effect = 1 := by
  apply divide_sum_one
  · exact frame_partition state.factor effect.accept effect.reject effect.complete
  · exact state.positiveTrace

theorem probability_at_most_one (state : StateFactor) (effect : BinaryEffectFactor) :
    probability state effect ≤ 1 := by
  have hn := complement_probability_nonnegative state effect
  have hs := probability_normalized state effect
  rw [Q.le_iff_sub_nonneg]
  have heq : (1 : Rat) - probability state effect = complementProbability state effect := by
    rw [← hs]; rat_ring
  rw [heq]
  exact hn

theorem probability_interval (state : StateFactor) (effect : BinaryEffectFactor) :
    0 ≤ probability state effect ∧ probability state effect ≤ 1 :=
  ⟨probability_nonnegative state effect, probability_at_most_one state effect⟩

/-! ## A concrete sharp qubit fixture -/

def basisStateFactor : GMatrix2 :=
  ⟨gone, gzero, gzero, gzero⟩

def acceptZeroFactor : GMatrix2 :=
  ⟨gone, gzero, gzero, gzero⟩

def rejectZeroFactor : GMatrix2 :=
  ⟨gzero, gzero, gzero, gone⟩

theorem basis_state_positive : 0 < frobeniusSquare basisStateFactor := by
  simp only [frobeniusSquare, basisStateFactor, gnorm, gone, gzero]
  rat_ring
  decide

theorem basis_effect_complete :
    madd (gram acceptZeroFactor) (gram rejectZeroFactor) = midentity := by
  apply matrix_ext <;>
    apply gaussian_ext <;>
      simp only [madd, gram, mmul, mdagger, acceptZeroFactor,
        rejectZeroFactor, midentity, gadd, gmul, gconj, gone, gzero] <;> rat_ring

def basisState : StateFactor := ⟨basisStateFactor, basis_state_positive⟩
def basisEffect : BinaryEffectFactor :=
  ⟨acceptZeroFactor, rejectZeroFactor, basis_effect_complete⟩

theorem basis_readout_is_sharp :
    probability basisState basisEffect = 1 ∧
      complementProbability basisState basisEffect = 0 := by
  constructor
  · simp only [probability, basisState, basisEffect,
      frobeniusSquare, mmul, mdagger, basisStateFactor, acceptZeroFactor,
      gadd, gmul, gconj, gnorm, gone, gzero]
    rat_ring
    exact Q.div_self (by decide)
  · simp only [complementProbability, basisState, basisEffect,
      frobeniusSquare, mmul, mdagger, basisStateFactor, rejectZeroFactor,
      gadd, gmul, gconj, gnorm, gone, gzero]
    rat_ring
    exact Q.zero_div 1

end WitnessedDifference.FiniteStateEffectReadout

#print axioms WitnessedDifference.FiniteStateEffectReadout.trace_gram
#print axioms WitnessedDifference.FiniteStateEffectReadout.frobenius_nonnegative
#print axioms WitnessedDifference.FiniteStateEffectReadout.born_numerator_identity
#print axioms WitnessedDifference.FiniteStateEffectReadout.frame_partition
#print axioms WitnessedDifference.FiniteStateEffectReadout.divide_nonnegative
#print axioms WitnessedDifference.FiniteStateEffectReadout.divide_sum_one
#print axioms WitnessedDifference.FiniteStateEffectReadout.probability_nonnegative
#print axioms WitnessedDifference.FiniteStateEffectReadout.complement_probability_nonnegative
#print axioms WitnessedDifference.FiniteStateEffectReadout.probability_normalized
#print axioms WitnessedDifference.FiniteStateEffectReadout.probability_at_most_one
#print axioms WitnessedDifference.FiniteStateEffectReadout.probability_interval
#print axioms WitnessedDifference.FiniteStateEffectReadout.basis_effect_complete
#print axioms WitnessedDifference.FiniteStateEffectReadout.basis_readout_is_sharp
