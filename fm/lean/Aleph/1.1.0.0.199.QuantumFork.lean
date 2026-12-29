import Aleph.«0.0.2.5.0.UnnamedStructure»
import WitnessedDifference.DropOneImports
import Aleph.«1.1.0.0.161.ShadowPhaseBlindDescent»

namespace Aleph.Unpointed.QuantumFork

open scoped WitnessedDifference.DropOneImports
open WitnessedDifference.DropOneImports (scaledSwapG halfStep1 gaussian_half_steps)

/-- The square would act on the very same carrier as the partner map. -/
theorem no_internal_half_exchange (p : Unpointed) :
    ¬ ∃ r : p.H → p.H, ∀ x, r (r x) = p.ends.swap x := by
  rintro ⟨r, square⟩
  obtain ⟨a, cover⟩ := p.ends.oneOrbit
  have h := square a
  rcases cover (r a) with e | e
  · rw [e, e] at h
    exact p.ends.free a h.symm
  · rw [e] at h
    have k := square (p.ends.swap a)
    rw [h, h, p.ends.invol] at k
    exact p.ends.free a k

def fourCycle (x : Bool × Bool) : Bool × Bool := (!x.2, x.1)
def diagonalBit (b : Bool) : Bool × Bool := (b, b)

theorem four_point_half_exchange :
    (∀ x y, diagonalBit x = diagonalBit y → x = y) ∧
    (∀ x, fourCycle (fourCycle (diagonalBit x)) = diagonalBit (!x)) :=
  ⟨fun _ _ h => congrArg Prod.fst h, fun _ => rfl⟩

/-- Cost is the number of carrier elements. Compare injective embeddings
into arbitrary types with a self-map whose square restricts to the exchange. -/
theorem half_exchange_needs_four (p : Unpointed) {Y : Type} (j : p.H → Y)
    (inj : ∀ x y, j x = j y → x = y) (r : Y → Y)
    (square : ∀ x, r (r (j x)) = j (p.ends.swap x)) :
    ∃ a b c d : Y, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  obtain ⟨a, _⟩ := p.ends.oneOrbit
  let x := j a
  let y := j (p.ends.swap a)
  let u := r x
  let v := r y
  have xy : x ≠ y := fun e => p.ends.free a (inj _ _ e.symm)
  have hu : r u = y := square a
  have hv : r v = x := (square (p.ends.swap a)).trans (congrArg j (p.ends.invol a))
  have xu : x ≠ u := fun e => xy (e.trans ((congrArg r e).trans hu))
  have yv : y ≠ v := fun e => xy (e.trans ((congrArg r e).trans hv)).symm
  exact ⟨x, y, u, v, xy, xu, fun e => xu ((congrArg r e).trans hv).symm,
    fun e => yv ((congrArg r e).trans hu).symm, yv, fun e => xy (hv.symm.trans ((congrArg r e).symm.trans hu))⟩

/-- For the symmetric scalar matrix over a commutative ring, the antisymmetric
coordinate of a half-step has eigenvalue with square −1.
The vector-valued dynamics and the line's invariance are separate admissions. -/
theorem antisymmetric_square {K : Type} [Lean.Grind.CommRing K]
    (a b : K) (diagonal : a * a + b * b = 0) (offDiagonal : a * b + b * a = 1) :
    (a - b) * (a - b) = -1 := by
  open Lean.Grind in
  haveI : Std.Associative (α := K) (· + ·) := ⟨AddCommMonoid.add_assoc⟩
  haveI : Std.Commutative (α := K) (· + ·) := ⟨AddCommMonoid.add_comm⟩
  calc
    (a - b) * (a - b) =
        a * a + b * b + (-(a * b) + -(b * a)) := by
      simp only [Ring.sub_eq_add_neg, Semiring.left_distrib, Semiring.right_distrib,
        Ring.mul_neg, Ring.neg_mul, AddCommGroup.neg_add, AddCommGroup.neg_neg]
      ac_rfl
    _ = -1 := by
      rw [← AddCommGroup.neg_add, diagonal, offDiagonal, AddCommMonoid.zero_add]

theorem scalar_half_exchange_requires_root {K : Type} [Lean.Grind.CommRing K] (a b c d : K)
    (h1 : a * a + b * c = 0) (h2 : a * b + b * d = 1)
    (h3 : c * a + d * c = 1) (h4 : c * b + d * d = 0) :
    (a - b) * (a - b) = -1 := by
  open Lean.Grind in
  haveI : Std.Associative (α := K) (· + ·) := ⟨AddCommMonoid.add_assoc⟩
  haveI : Std.Commutative (α := K) (· + ·) := ⟨AddCommMonoid.add_comm⟩
  haveI : Std.Associative (α := K) (· * ·) := ⟨Semiring.mul_assoc⟩
  haveI : Std.Commutative (α := K) (· * ·) := ⟨CommSemiring.mul_comm⟩
  have hb : b * (a + d) = 1 := by
    simpa only [Semiring.left_distrib, CommSemiring.mul_comm b a] using h2
  have hc : c * (a + d) = 1 := by
    simpa only [Semiring.left_distrib, CommSemiring.mul_comm c d] using h3
  have hcb : c = b := by
    calc c = c * (b * (a + d)) := by rw [hb, Semiring.mul_one]
         _ = b * (c * (a + d)) := by ac_rfl
         _ = b := by rw [hc, Semiring.mul_one]
  rw [hcb] at h1 h4
  have hsum : a * a = d * d := by
    have h := h1.trans h4.symm
    rw [AddCommMonoid.add_comm (b * b), AddCommGroup.add_left_inj] at h
    exact h
  have hz : (a - d) * (a + d) = 0 := by
    simp only [Ring.sub_eq_add_neg, Semiring.left_distrib, Semiring.right_distrib,
      Ring.neg_mul, CommSemiring.mul_comm d a, hsum]
    calc d * d + -(a * d) + (a * d + -(d * d)) =
        (-(a * d) + a * d) + (-(d * d) + d * d) := by ac_rfl
      _ = 0 := by rw [Ring.neg_add_cancel, Ring.neg_add_cancel, AddCommMonoid.zero_add]
  have had : a = d := by
    have h : a - d = 0 := by
      calc a - d = (a - d) * (b * (a + d)) := by rw [hb, Semiring.mul_one]
           _ = b * ((a - d) * (a + d)) := by ac_rfl
           _ = 0 := by rw [hz, Semiring.mul_zero]
    calc a = (a - d) + d := by
           rw [Ring.sub_eq_add_neg, AddCommMonoid.add_assoc, Ring.neg_add_cancel, Semiring.add_zero]
         _ = d := by rw [h, AddCommMonoid.zero_add]
  rw [← had] at h2
  exact Aleph.Unpointed.QuantumFork.antisymmetric_square a b h1 h2

theorem scalar_half_exchange_of_root {K : Type} [Lean.Grind.Field K] (twoNe : (1 : K) + 1 ≠ 0)
    (i : K) (hi : i * i = -1) :
    ∃ a b : K, a * a + b * b = 0 ∧ a * b + b * a = 1 := by
  open Lean.Grind in
  haveI : Std.Associative (α := K) (· + ·) := ⟨AddCommMonoid.add_assoc⟩
  haveI : Std.Commutative (α := K) (· + ·) := ⟨AddCommMonoid.add_comm⟩
  haveI : Std.Associative (α := K) (· * ·) := ⟨Semiring.mul_assoc⟩
  haveI : Std.Commutative (α := K) (· * ·) := ⟨CommSemiring.mul_comm⟩
  let t : K := ((1 : K) + 1)⁻¹
  have ht : t + t = 1 := by
    have h : t * (1 + 1) = 1 := Field.inv_mul_cancel twoNe
    simpa only [Semiring.left_distrib, Semiring.mul_one] using h
  let a := (1 + i) * t
  let b := (1 + -i) * t
  have hz : (1 + i) * (1 + i) + (1 + -i) * (1 + -i) = 0 := by
    simp only [Semiring.left_distrib, Semiring.right_distrib, Semiring.one_mul, Semiring.mul_one,
      Ring.mul_neg, Ring.neg_mul, AddCommGroup.neg_add, AddCommGroup.neg_neg, hi]
    calc _ = (-1 + 1) + (-1 + 1) + (-i + i) + (-i + i) := by
           have swap (x y z : K) : x + (y + z) = y + (x + z) := by
             rw [← AddCommMonoid.add_assoc, AddCommMonoid.add_comm x y, AddCommMonoid.add_assoc]
           ac_nf
           rw [swap (-1) (-i)]
         _ = 0 := by simp only [Ring.neg_add_cancel, Semiring.add_zero]
  have ho : (1 + i) * (1 + -i) = 1 + 1 := by
    simp only [Semiring.left_distrib, Semiring.right_distrib, Semiring.one_mul, Semiring.mul_one,
      Ring.mul_neg, AddCommGroup.neg_add, AddCommGroup.neg_neg, hi]
    calc _ = (1 + 1) + (-i + i) := by ac_rfl
         _ = 1 + 1 := by rw [Ring.neg_add_cancel, Semiring.add_zero]
  refine ⟨a, b, ?_, ?_⟩
  · calc
      a * a + b * b = ((1 + i) * (1 + i) + (1 + -i) * (1 + -i)) * (t * t) := by
        change (1 + i) * t * ((1 + i) * t) + (1 + -i) * t * ((1 + -i) * t) = _
        rw [Semiring.right_distrib ((1 + i) * (1 + i))]
        congr 1 <;> ac_rfl
      _ = 0 := by rw [hz, Semiring.zero_mul]
  · have hab : a * b = t := by
      calc
        a * b = (1 + i) * (1 + -i) * (t * t) := by dsimp [a, b]; ac_rfl
        _ = (t + t) * t := by
          rw [ho, ← Semiring.mul_assoc (1 + 1) t t, CommSemiring.mul_comm (1 + 1) t,
            Semiring.left_distrib t 1 1, Semiring.mul_one]
        _ = t := by rw [ht, Semiring.one_mul]
    rw [CommSemiring.mul_comm b a, hab, ht]

/-- In the declared comparison of scalar two-by-two matrices over fields
of characteristic different from two, a half exchange exists exactly
when the field supplies a square root of −1. -/
theorem field_half_exchange_iff {K : Type} [Lean.Grind.Field K]
    (twoNe : (1 : K) + 1 ≠ 0) :
    (∃ a b c d : K,
      a * a + b * c = 0 ∧ a * b + b * d = 1 ∧ c * a + d * c = 1 ∧ c * b + d * d = 0) ↔
    ∃ i : K, i * i = -1 := by
  constructor
  · rintro ⟨a, b, c, d, h1, h2, h3, h4⟩
    exact ⟨a - b, scalar_half_exchange_requires_root a b c d h1 h2 h3 h4⟩
  · rintro ⟨i, hi⟩
    obtain ⟨a, b, hz, ho⟩ := scalar_half_exchange_of_root twoNe i hi
    refine ⟨a, b, b, a, hz, ho, ?_, ?_⟩
    · simpa only [Lean.Grind.CommSemiring.mul_comm b a] using ho
    · exact (Lean.Grind.AddCommMonoid.add_comm _ _).trans hz

theorem gaussian_half_exchange :
    halfStep1 * halfStep1 = scaledSwapG 4 :=
  gaussian_half_steps.1

open WitnessedDifference.ClassicalCorner (GaussInt)

/-- Diagonal masses scaled to total 2 so the opposite imaginary
coherences below are integral. -/
structure MassPair where
  a : Int
  b : Int
  nonnegA : 0 ≤ a
  nonnegB : 0 ≤ b
  total : a + b = 2

/-- A two-by-two Hermitian numerator with trace 2 and nonnegative
diagonal and determinant. The lower off-diagonal is the conjugate. -/
structure HermitianMass where
  diagonal : MassPair
  coherence : GaussInt
  nonnegativeDet : GaussInt.norm coherence ≤ diagonal.a * diagonal.b

def embed (p : MassPair) : HermitianMass :=
  ⟨p, ⟨0, 0⟩, Int.mul_nonneg p.nonnegA p.nonnegB⟩

/-- Keep the diagonal. For this real diagonal family this is the
coordinate shadow of the phase average in DER-263. -/
def dephase (q : HermitianMass) : MassPair := q.diagonal

theorem diagonal_retract : dephase ∘ embed = id := rfl

/-- Read the density numerator in the basis of the two ends. -/
def density (q : HermitianMass) (j k : Fin 2) : GaussInt :=
  if j = k then ⟨if j = 0 then q.diagonal.a else q.diagonal.b, 0⟩
  else if j = 0 then q.coherence else q.coherence.conj

open WitnessedDifference.ShadowPhaseBlindDescent (fnSum mu2 dconj phase_average_dephases)

theorem sign_average_gives_retraction (q : HermitianMass) (j k : Fin 2) :
    fnSum mu2.elems 2 (fun g => (dconj g (density q) j k).re) =
        4 * (density (embed (dephase q)) j k).re ∧
    fnSum mu2.elems 2 (fun g => (dconj g (density q) j k).im) =
        4 * (density (embed (dephase q)) j k).im := by
  obtain ⟨hre, him⟩ := phase_average_dephases mu2 2 (density q) j k
  by_cases h : j = k
  · constructor
    · simpa [mu2, density, h, embed, dephase] using hre
    · simpa [mu2, density, h, embed, dephase] using him
  · constructor
    · simpa [density, h, embed, GaussInt.conj] using hre
    · simpa [density, h, embed, GaussInt.conj] using him

def equalMass : MassPair := ⟨1, 1, by decide, by decide, rfl⟩
def phasePlus : HermitianMass := ⟨equalMass, ⟨0, 1⟩, by decide⟩
def phaseMinus : HermitianMass := ⟨equalMass, ⟨0, -1⟩, by decide⟩

theorem phase_lost :
    dephase phasePlus = dephase phaseMinus ∧ phasePlus ≠ phaseMinus := by
  exact ⟨rfl, fun e => (by decide : (1 : Int) ≠ -1)
    (congrArg (fun p : HermitianMass => p.coherence.im) e)⟩

theorem no_full_recovery_from_retraction (r : HermitianMass → MassPair)
    (ret : ∀ c, r (embed c) = c) :
    ¬ ∃ recover : MassPair → HermitianMass, ∀ q, recover (r q) = q := by
  rintro ⟨recover, inv⟩
  have e : embed (r phasePlus) = phasePlus := by
    rw [← inv (embed (r phasePlus)), ret, inv]
  exact (by decide : (0 : Int) ≠ 1) (congrArg (fun q : HermitianMass => q.coherence.im) e)

end Aleph.Unpointed.QuantumFork

#print axioms Aleph.Unpointed.QuantumFork.no_internal_half_exchange
#print axioms Aleph.Unpointed.QuantumFork.four_point_half_exchange
#print axioms Aleph.Unpointed.QuantumFork.half_exchange_needs_four
#print axioms Aleph.Unpointed.QuantumFork.antisymmetric_square
#print axioms Aleph.Unpointed.QuantumFork.scalar_half_exchange_requires_root
#print axioms Aleph.Unpointed.QuantumFork.scalar_half_exchange_of_root
#print axioms Aleph.Unpointed.QuantumFork.field_half_exchange_iff
#print axioms Aleph.Unpointed.QuantumFork.gaussian_half_exchange
#print axioms Aleph.Unpointed.QuantumFork.diagonal_retract
#print axioms Aleph.Unpointed.QuantumFork.sign_average_gives_retraction
#print axioms Aleph.Unpointed.QuantumFork.phase_lost
#print axioms Aleph.Unpointed.QuantumFork.no_full_recovery_from_retraction
