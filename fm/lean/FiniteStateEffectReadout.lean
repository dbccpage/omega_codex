import WitnessedDifference.FiniteHermitianization

/-!
# Certified finite states, effects and a trace readout

This module starts from the exact Gaussian-rational carrier constructed by
`FiniteHermitianization`. In dimension two, a nonzero factor `B` presents the
positive state `B†B / ‖B‖²_F`. Two factors `C, D` present a binary effect when
`C†C + D†D = I`.

The readout is `‖C B†‖²_F / ‖B‖²_F`. The file proves exact positivity,
normalization and the interval bound `[0, 1]`. Lean core only, zero
Classical.choice.
-/

namespace WitnessedDifference.FiniteStateEffectReadout

open WitnessedDifference.FiniteHermitianization

set_option linter.checkUnivs false
set_option linter.unusedSimpArgs false

/-! ## Exact two-by-two Gaussian matrices -/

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

theorem gadd_comm (a b : GaussianRat) : gadd a b = gadd b a := by
  apply gaussian_ext <;> dsimp [gadd] <;> rat_ring

theorem gadd_assoc (a b c : GaussianRat) : gadd (gadd a b) c = gadd a (gadd b c) := by
  apply gaussian_ext <;> dsimp [gadd] <;> rat_ring

theorem gadd_left_comm (a b c : GaussianRat) : gadd a (gadd b c) = gadd b (gadd a c) := by
  rw [← gadd_assoc, gadd_comm a b, gadd_assoc]

theorem gmul_comm (a b : GaussianRat) : gmul a b = gmul b a := by
  apply gaussian_ext <;> dsimp [gmul] <;> rat_ring

theorem gmul_add (a b c : GaussianRat) : gmul a (gadd b c) = gadd (gmul a b) (gmul a c) := by
  apply gaussian_ext <;> dsimp [gmul, gadd] <;> rat_ring

theorem gadd_mul (a b c : GaussianRat) : gmul (gadd a b) c = gadd (gmul a c) (gmul b c) := by
  apply gaussian_ext <;> dsimp [gmul, gadd] <;> rat_ring

theorem gconj_add (a b : GaussianRat) : gconj (gadd a b) = gadd (gconj a) (gconj b) := by
  apply gaussian_ext <;> dsimp [gconj, gadd] <;> rat_ring

theorem mmul_identity_right (A : GMatrix2) : mmul A midentity = A := by
  cases A
  apply matrix_ext <;>
    apply gaussian_ext <;>
      dsimp [mmul, midentity, gmul, gadd, gone, gzero] <;> rat_ring

theorem trace_mul_add_right (A E F : GMatrix2) :
    mtrace (mmul A (madd E F)) =
      gadd (mtrace (mmul A E)) (mtrace (mmul A F)) := by
  dsimp [mtrace, mmul, madd]
  simp only [gmul_add, gadd_assoc, gadd_comm, gadd_left_comm]

theorem mtrace_comm (A B : GMatrix2) :
    mtrace (mmul A B) = mtrace (mmul B A) := by
  dsimp [mtrace, mmul]
  simp only [gmul_comm, gadd_assoc, gadd_comm, gadd_left_comm]

theorem mdagger_involutive_aux (A : GMatrix2) : mdagger (mdagger A) = A := by
  cases A
  apply matrix_ext <;> simp only [mdagger, gconj_involutive]

theorem mdagger_mmul_aux (A B : GMatrix2) :
    mdagger (mmul A B) = mmul (mdagger B) (mdagger A) := by
  apply matrix_ext <;>
    (dsimp [mdagger, mmul]; simp only [gconj_add, gconj_mul, gmul_comm])

theorem mmul_assoc_aux (A B C : GMatrix2) :
    mmul (mmul A B) C = mmul A (mmul B C) := by
  apply matrix_ext <;>
    (dsimp [mmul]; simp only [gadd_mul, gmul_add, gmul_assoc, gadd_assoc, gadd_comm, gadd_left_comm])

theorem gmul_conj_self (z : GaussianRat) : gmul (gconj z) z = ⟨gnorm z, 0⟩ := by
  apply gaussian_ext <;> dsimp [gmul, gconj, gnorm] <;> rat_ring

theorem trace_gram (A : GMatrix2) :
    mtrace (gram A) = ⟨frobeniusSquare A, 0⟩ := by
  dsimp [mtrace, gram, mmul, mdagger, frobeniusSquare]
  rw [gmul_conj_self, gmul_conj_self, gmul_conj_self, gmul_conj_self]
  apply gaussian_ext <;> dsimp [gadd] <;> rat_ring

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
  calc mtrace (mmul (gram B) (gram C))
    _ = mtrace (mmul (gram C) (gram B)) := mtrace_comm (gram B) (gram C)
    _ = mtrace (mmul (mmul (gram C) (mdagger B)) B) := by
      unfold gram; rw [← mmul_assoc_aux]
    _ = mtrace (mmul B (mmul (gram C) (mdagger B))) :=
      mtrace_comm (mmul (gram C) (mdagger B)) B
    _ = mtrace (mmul (mmul B (mdagger C)) (mmul C (mdagger B))) := by
      unfold gram; rw [mmul_assoc_aux (mdagger C) C (mdagger B), ← mmul_assoc_aux B (mdagger C)]
    _ = mtrace (gram (mmul C (mdagger B))) := by
      unfold gram; rw [mdagger_mmul_aux C (mdagger B), mdagger_involutive_aux B]
    _ = ⟨frobeniusSquare (mmul C (mdagger B)), 0⟩ := trace_gram (mmul C (mdagger B))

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

/-! ## Certified states, effects and rational probabilities -/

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
  have htn : t ≠ 0 := Q.ne_of_gt ht
  apply Q.le_of_mul_le_mul_right (c := t) _ ht
  rw [Q.zero_mul, Q.div_mul_cancel htn]
  exact ha

theorem divide_sum_one (a b t : Rat) (sum : a + b = t) (ht : 0 < t) :
    a / t + b / t = 1 := by
  have htn : t ≠ 0 := Q.ne_of_gt ht
  rw [Q.add_div, sum]
  exact Q.div_self htn

theorem probability_nonnegative (state : StateFactor) (effect : BinaryEffectFactor) :
    0 ≤ probability state effect :=
  divide_nonnegative _ _ (frobenius_nonnegative _) state.positiveTrace

theorem complement_probability_nonnegative
    (state : StateFactor) (effect : BinaryEffectFactor) :
    0 ≤ complementProbability state effect :=
  divide_nonnegative _ _ (frobenius_nonnegative _) state.positiveTrace

theorem probability_normalized (state : StateFactor) (effect : BinaryEffectFactor) :
    probability state effect + complementProbability state effect = 1 := by
  apply divide_sum_one _ _ _ _ state.positiveTrace
  exact frame_partition state.factor effect.accept effect.reject effect.complete

theorem probability_at_most_one (state : StateFactor) (effect : BinaryEffectFactor) :
    probability state effect ≤ 1 := by
  have hn := complement_probability_nonnegative state effect
  have hs := probability_normalized state effect
  apply (Q.le_iff_sub_nonneg _ _).mpr
  have hsub : 1 - probability state effect = complementProbability state effect := by
    rw [← hs]
    rat_ring
  rw [hsub]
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
  decide

theorem basis_effect_complete :
    madd (gram acceptZeroFactor) (gram rejectZeroFactor) = midentity := by
  apply matrix_ext <;> apply gaussian_ext <;> decide

def basisState : StateFactor := ⟨basisStateFactor, basis_state_positive⟩
def basisEffect : BinaryEffectFactor :=
  ⟨acceptZeroFactor, rejectZeroFactor, basis_effect_complete⟩

theorem basis_readout_is_sharp :
    probability basisState basisEffect = 1 ∧
      complementProbability basisState basisEffect = 0 := by
  decide

end WitnessedDifference.FiniteStateEffectReadout
