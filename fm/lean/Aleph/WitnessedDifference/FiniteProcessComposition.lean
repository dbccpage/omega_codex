import WitnessedDifference.FiniteStateEffectReadout

/-!
# Finite process composition on Gram-factor states

A Gaussian operator `K` acts on the density presented by a factor `B` through
the new factor `B K†`. Complete families satisfy `Σ K†K = I`; the binary case
is formalized here. The resulting branch masses sum to the input mass,
sequential branch factors compose in the operator order, and a unitary factor
is reversible. Lean core only, zero Classical.choice.
-/

namespace WitnessedDifference.FiniteProcessComposition

open WitnessedDifference.FiniteHermitianization
open WitnessedDifference.FiniteStateEffectReadout

set_option linter.checkUnivs false
set_option linter.unusedSimpArgs false

theorem mdagger_involutive (A : GMatrix2) : mdagger (mdagger A) = A :=
  mdagger_invol_local A

theorem mdagger_mmul (A B : GMatrix2) :
    mdagger (mmul A B) = mmul (mdagger B) (mdagger A) :=
  mdagger_mmul_local A B

theorem mmul_assoc (A B C : GMatrix2) :
    mmul (mmul A B) C = mmul A (mmul B C) :=
  WitnessedDifference.FiniteStateEffectReadout.mmul_assoc A B C

theorem frobenius_dagger (A : GMatrix2) :
    frobeniusSquare (mdagger A) = frobeniusSquare A := by
  dsimp [frobeniusSquare, mdagger]
  have h00 : gnorm (gconj A.a00) = gnorm A.a00 := by dsimp [gnorm, gconj]; rat_ring
  have h01 : gnorm (gconj A.a01) = gnorm A.a01 := by dsimp [gnorm, gconj]; rat_ring
  have h10 : gnorm (gconj A.a10) = gnorm A.a10 := by dsimp [gnorm, gconj]; rat_ring
  have h11 : gnorm (gconj A.a11) = gnorm A.a11 := by dsimp [gnorm, gconj]; rat_ring
  rw [h00, h01, h10, h11]
  rat_ring

theorem gram_zero : gram mzero = mzero := by
  apply matrix_ext <;> apply gaussian_ext <;> decide

theorem madd_zero_right (A : GMatrix2) : madd A mzero = A := by
  cases A
  apply matrix_ext <;>
    apply gaussian_ext <;>
      dsimp [madd, mzero, gadd, gzero] <;> rat_ring

/-- Applying branch operator `K` to a state factor `B`. -/
def postFactor (B K : GMatrix2) : GMatrix2 := mmul B (mdagger K)

/-- The mass of the output factor is the readout numerator of the branch. -/
theorem post_mass_eq_readout_numerator (B K : GMatrix2) :
    frobeniusSquare (postFactor B K) =
      frobeniusSquare (mmul K (mdagger B)) := by
  calc
    frobeniusSquare (postFactor B K) =
        frobeniusSquare (mdagger (postFactor B K)) :=
      (frobenius_dagger (postFactor B K)).symm
    _ = frobeniusSquare (mmul K (mdagger B)) := by
      rw [postFactor, mdagger_mmul, mdagger_involutive]

/-- A complete binary process preserves total unnormalized state mass. -/
theorem post_mass_partition (B K L : GMatrix2)
    (complete : madd (gram K) (gram L) = midentity) :
    frobeniusSquare (postFactor B K) + frobeniusSquare (postFactor B L) =
      frobeniusSquare B := by
  rw [post_mass_eq_readout_numerator, post_mass_eq_readout_numerator]
  exact frame_partition B K L complete

/-- Sequential branch factors compose in the physical operator order. -/
theorem postFactor_compose (B K L : GMatrix2) :
    postFactor (postFactor B K) L = postFactor B (mmul L K) := by
  unfold postFactor
  rw [mdagger_mmul]
  exact mmul_assoc B (mdagger K) (mdagger L)

structure UnitaryFactor where
  op : GMatrix2
  complete : gram op = midentity

theorem gmul_zero_right (z : GaussianRat) : gmul z gzero = gzero := by
  apply gaussian_ext <;> dsimp [gmul, gzero] <;> rat_ring

theorem gadd_zero_self : gadd gzero gzero = gzero := by
  apply gaussian_ext <;> dsimp [gadd, gzero] <;> rat_ring

theorem postFactor_zero (B : GMatrix2) : postFactor B mzero = mzero := by
  have hz : mdagger mzero = mzero := by apply matrix_ext <;> apply gaussian_ext <;> decide
  unfold postFactor
  rw [hz]
  apply matrix_ext <;> (dsimp [mmul, mzero]; rw [gmul_zero_right, gmul_zero_right, gadd_zero_self])

theorem unitary_mass_preserving (B : GMatrix2) (U : UnitaryFactor) :
    frobeniusSquare (postFactor B U.op) = frobeniusSquare B := by
  have complete : madd (gram U.op) (gram mzero) = midentity := by
    rw [U.complete, gram_zero, madd_zero_right]
  have partition := post_mass_partition B U.op mzero complete
  have zeroMass : frobeniusSquare (postFactor B mzero) = 0 := by
    rw [postFactor_zero]
    decide
  rw [zeroMass, Q.add_zero] at partition
  exact partition

/-- Applying the declared adjoint after a unitary branch recovers the factor. -/
theorem unitary_reversible (B : GMatrix2) (U : UnitaryFactor) :
    postFactor (postFactor B U.op) (mdagger U.op) = B := by
  unfold postFactor
  rw [mdagger_involutive, mmul_assoc]
  change mmul B (gram U.op) = B
  rw [U.complete, mmul_identity_right]

/-! ## Exact bit-flip fixture -/

def xGate : GMatrix2 := ⟨gzero, gone, gone, gzero⟩

theorem x_gate_unitary : gram xGate = midentity := by
  apply matrix_ext <;> apply gaussian_ext <;> decide

def xUnitary : UnitaryFactor := ⟨xGate, x_gate_unitary⟩

def basisOneFactor : GMatrix2 := ⟨gzero, gone, gzero, gzero⟩

theorem x_gate_transports_basis_factor :
    postFactor basisStateFactor xGate = basisOneFactor := by
  apply matrix_ext <;> apply gaussian_ext <;> decide

theorem x_gate_round_trip :
    postFactor (postFactor basisStateFactor xGate) (mdagger xGate) =
      basisStateFactor := unitary_reversible basisStateFactor xUnitary

/-! ## Exact scalar Hadamard obstruction (`GEN-WDP-68`) -/

theorem two_mul_sq (k : Nat) : (2 * k) * (2 * k) = 4 * (k * k) := by
  calc (2 * k) * (2 * k)
    _ = 2 * (k * (2 * k)) := Nat.mul_assoc 2 k (2 * k)
    _ = 2 * (2 * k * k) := by rw [Nat.mul_comm k (2 * k)]
    _ = 2 * (2 * (k * k)) := by rw [Nat.mul_assoc 2 k k]
    _ = (2 * 2) * (k * k) := (Nat.mul_assoc 2 2 (k * k)).symm
    _ = 4 * (k * k) := rfl

theorem two_mul_add_one_sq (k : Nat) :
    (2 * k + 1) * (2 * k + 1) = 4 * (k * k) + 4 * k + 1 := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, two_mul_sq]
  omega

theorem nat_sq_parity_decomp (n : Nat) :
    (n = 2 * (n / 2) ∧ n * n = 4 * ((n / 2) * (n / 2))) ∨
    (n = 2 * (n / 2) + 1 ∧ n * n = 4 * ((n / 2) * (n / 2)) + 4 * (n / 2) + 1) := by
  if h0 : n % 2 = 0 then
    left
    have hn : n = 2 * (n / 2) := by omega
    refine ⟨hn, ?_⟩
    conv => lhs; rw [hn]
    exact two_mul_sq (n / 2)
  else
    right
    have hn : n = 2 * (n / 2) + 1 := by omega
    refine ⟨hn, ?_⟩
    conv => lhs; rw [hn]
    exact two_mul_add_one_sq (n / 2)

/-- 2-adic parity descent (`GEN-WDP-68`): for all `a b : Nat` with `b > 0`, `2 * a^2 ≠ b^2`. -/
theorem nat_two_mul_sq_ne_sq : ∀ (b a : Nat), b > 0 → 2 * (a * a) ≠ b * b
  | b, a, hb, heq => by
    rcases nat_sq_parity_decomp b with ⟨hb_even, hbsq⟩ | ⟨hb_odd, hbsq⟩
    · rcases nat_sq_parity_decomp a with ⟨ha_even, hasq⟩ | ⟨ha_odd, hasq⟩
      · have hdesc : 2 * ((a / 2) * (a / 2)) = (b / 2) * (b / 2) := by omega
        have hb2_pos : b / 2 > 0 := by omega
        have hb2_lt : b / 2 < b := by omega
        exact nat_two_mul_sq_ne_sq (b / 2) (a / 2) hb2_pos hdesc
      · omega
    · omega
termination_by b => b

/-- Integer form of `GEN-WDP-68`: no rational fraction `a / b` (`b ≠ 0`) satisfies `2 * a^2 = b^2`. -/
theorem int_two_mul_sq_ne_sq (a b : Int) (hb : b ≠ 0) : 2 * (a * a) ≠ b * b := by
  intro heq
  have hnat : 2 * (a.natAbs * a.natAbs) = b.natAbs * b.natAbs := by
    have h1 : (2 * (a * a)).natAbs = (b * b).natAbs := congrArg Int.natAbs heq
    rw [Int.natAbs_mul 2 (a * a), Int.natAbs_mul a a, Int.natAbs_mul b b] at h1
    exact h1
  have hb_pos : b.natAbs > 0 := Int.natAbs_pos.mpr hb
  exact nat_two_mul_sq_ne_sq b.natAbs a.natAbs hb_pos hnat

end WitnessedDifference.FiniteProcessComposition
