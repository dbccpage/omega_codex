import WitnessedDifference.ClassicalPackage
import WitnessedDifference.EmpiricalModel

/-!
# Composition: Local recoverability, no-signalling marginals, and composite state tensoring
Constructive Lean 4.33.0 core formalization (zero Mathlib, zero Classical.choice).
-/

namespace WitnessedDifference.Composition

open WitnessedDifference.ClassicalCorner
open WitnessedDifference.ClassicalPackage
open WitnessedDifference.EmpiricalModel

set_option linter.unusedSimpArgs false

macro "int_ring" : tactic =>
  `(tactic| (simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.sub_eq_add_neg,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero,
    Int.add_zero, Int.zero_add]; try omega))

def LocallyRecoverable {α β : Type} (f : α → β) : Prop :=
  ∃ g : β → α, ∀ x : α, g (f x) = x

theorem injective_of_locallyRecoverable {α β : Type} {f : α → β}
    (h : LocallyRecoverable f) : Function.Injective f := by
  rcases h with ⟨g, hg⟩
  intro x y hxy
  calc x = g (f x) := (hg x).symm
    _ = g (f y) := congrArg g hxy
    _ = y := hg y

theorem locallyRecoverable_of_injective (f : Bool → Bool)
    (hf : Function.Injective f) : LocallyRecoverable f := by
  refine ⟨f, fun x => ?_⟩
  cases h0 : f false <;> cases h1 : f true <;> cases x
  · rw [h0]; exact h0
  · have : false = true := hf (h0.trans h1.symm); cases this
  · rw [h0]; exact h0
  · rw [h1]; exact h1
  · rw [h0]; exact h1
  · rw [h1]; exact h0
  · have : false = true := hf (h0.trans h1.symm); cases this
  · rw [h1]; exact h1

theorem locallyRecoverable_iff_injective (f : Bool → Bool) :
    LocallyRecoverable f ↔ Function.Injective f :=
  ⟨injective_of_locallyRecoverable, locallyRecoverable_of_injective f⟩

def dumpRight (p : Bool × Bool) : Bool := p.1

theorem dumpRight_not_recoverable : ¬ LocallyRecoverable dumpRight := by
  intro h
  have hinj := injective_of_locallyRecoverable h
  have heq : (true, false) = (true, true) := hinj rfl
  cases heq

structure JointDist where
  p00 : Int
  p01 : Int
  p10 : Int
  p11 : Int
deriving DecidableEq, Repr

@[ext] theorem JointDist.ext {P Q : JointDist}
    (h00 : P.p00 = Q.p00) (h01 : P.p01 = Q.p01) (h10 : P.p10 = Q.p10) (h11 : P.p11 = Q.p11) : P = Q := by
  cases P; cases Q; congr

def marginalLeft (P : JointDist) : Vec2Q := ⟨P.p00 + P.p01, P.p10 + P.p11⟩
def marginalRight (P : JointDist) : Vec2Q := ⟨P.p00 + P.p10, P.p01 + P.p11⟩

def localRight_mulVec (T : Mat2Q) (P : JointDist) : JointDist :=
  ⟨T.a * P.p00 + T.b * P.p01, T.c * P.p00 + T.d * P.p01,
   T.a * P.p10 + T.b * P.p11, T.c * P.p10 + T.d * P.p11⟩

def localLeft_mulVec (S : Mat2Q) (P : JointDist) : JointDist :=
  ⟨S.a * P.p00 + S.b * P.p10, S.a * P.p01 + S.b * P.p11,
   S.c * P.p00 + S.d * P.p10, S.c * P.p01 + S.d * P.p11⟩

theorem noSignalling_right {T : Mat2Q} (hT : IsKernel T) (P : JointDist) :
    marginalLeft (localRight_mulVec T P) = marginalLeft P := by
  rcases hT with ⟨_, _, _, _, hcol1, hcol2⟩
  ext <;> dsimp [marginalLeft, localRight_mulVec]
  · calc (T.a * P.p00 + T.b * P.p01) + (T.c * P.p00 + T.d * P.p01)
      _ = (T.a + T.c) * P.p00 + (T.b + T.d) * P.p01 := by int_ring
      _ = 1 * P.p00 + 1 * P.p01 := by rw [hcol1, hcol2]
      _ = P.p00 + P.p01 := by omega
  · calc (T.a * P.p10 + T.b * P.p11) + (T.c * P.p10 + T.d * P.p11)
      _ = (T.a + T.c) * P.p10 + (T.b + T.d) * P.p11 := by int_ring
      _ = 1 * P.p10 + 1 * P.p11 := by rw [hcol1, hcol2]
      _ = P.p10 + P.p11 := by omega

theorem noSignalling_left {S : Mat2Q} (hS : IsKernel S) (P : JointDist) :
    marginalRight (localLeft_mulVec S P) = marginalRight P := by
  rcases hS with ⟨_, _, _, _, hcol1, hcol2⟩
  ext <;> dsimp [marginalRight, localLeft_mulVec]
  · calc (S.a * P.p00 + S.b * P.p10) + (S.c * P.p00 + S.d * P.p10)
      _ = (S.a + S.c) * P.p00 + (S.b + S.d) * P.p10 := by int_ring
      _ = 1 * P.p00 + 1 * P.p10 := by rw [hcol1, hcol2]
      _ = P.p00 + P.p10 := by omega
  · calc (S.a * P.p01 + S.b * P.p11) + (S.c * P.p01 + S.d * P.p11)
      _ = (S.a + S.c) * P.p01 + (S.b + S.d) * P.p11 := by int_ring
      _ = 1 * P.p01 + 1 * P.p11 := by rw [hcol1, hcol2]
      _ = P.p01 + P.p11 := by omega

theorem marginal_independent_of_choice {T1 T2 : Mat2Q} (h1 : IsKernel T1) (h2 : IsKernel T2) (P : JointDist) :
    marginalLeft (localRight_mulVec T1 P) = marginalLeft (localRight_mulVec T2 P) := by
  rw [noSignalling_right h1, noSignalling_right h2]

theorem presentation_commutes_with_marginal {S T : Mat2Q} (hT : IsKernel T) (P : JointDist) :
    marginalLeft (localLeft_mulVec S (localRight_mulVec T P)) = mulVec S (marginalLeft P) := by
  rcases hT with ⟨_, _, _, _, hcol1, hcol2⟩
  ext <;> dsimp [marginalLeft, localLeft_mulVec, localRight_mulVec, mulVec]
  · calc (S.a * (T.a * P.p00 + T.b * P.p01) + S.b * (T.a * P.p10 + T.b * P.p11)) +
         (S.a * (T.c * P.p00 + T.d * P.p01) + S.b * (T.c * P.p10 + T.d * P.p11))
      _ = S.a * ((T.a + T.c) * P.p00 + (T.b + T.d) * P.p01) +
          S.b * ((T.a + T.c) * P.p10 + (T.b + T.d) * P.p11) := by int_ring
      _ = S.a * (1 * P.p00 + 1 * P.p01) + S.b * (1 * P.p10 + 1 * P.p11) := by rw [hcol1, hcol2]
      _ = S.a * (P.p00 + P.p01) + S.b * (P.p10 + P.p11) := by int_ring
  · calc (S.c * (T.a * P.p00 + T.b * P.p01) + S.d * (T.a * P.p10 + T.b * P.p11)) +
         (S.c * (T.c * P.p00 + T.d * P.p01) + S.d * (T.c * P.p10 + T.d * P.p11))
      _ = S.c * ((T.a + T.c) * P.p00 + (T.b + T.d) * P.p01) +
          S.d * ((T.a + T.c) * P.p10 + (T.b + T.d) * P.p11) := by int_ring
      _ = S.c * (1 * P.p00 + 1 * P.p01) + S.d * (1 * P.p10 + 1 * P.p11) := by rw [hcol1, hcol2]
      _ = S.c * (P.p00 + P.p01) + S.d * (P.p10 + P.p11) := by int_ring

def ofJoint (P : JointDist) (eL eR : Vec2Q) : Int :=
  P.p00 * eL.x * eR.x + P.p01 * eL.x * eR.y + P.p10 * eL.y * eR.x + P.p11 * eL.y * eR.y

def jointOf (B : Vec2Q → Vec2Q → Int) : JointDist :=
  ⟨B ⟨1, 0⟩ ⟨1, 0⟩, B ⟨1, 0⟩ ⟨0, 1⟩, B ⟨0, 1⟩ ⟨1, 0⟩, B ⟨0, 1⟩ ⟨0, 1⟩⟩

theorem ofJoint_apply (P : JointDist) :
    ofJoint P ⟨1, 0⟩ ⟨1, 0⟩ = P.p00 ∧
    ofJoint P ⟨1, 0⟩ ⟨0, 1⟩ = P.p01 ∧
    ofJoint P ⟨0, 1⟩ ⟨1, 0⟩ = P.p10 ∧
    ofJoint P ⟨0, 1⟩ ⟨0, 1⟩ = P.p11 := by
  refine ⟨by dsimp [ofJoint]; int_ring, by dsimp [ofJoint]; int_ring, by dsimp [ofJoint]; int_ring, by dsimp [ofJoint]; int_ring⟩

theorem jointOf_ofJoint (P : JointDist) : jointOf (ofJoint P) = P := by
  rcases ofJoint_apply P with ⟨h00, h01, h10, h11⟩
  ext <;> dsimp [jointOf] <;> assumption

theorem bil_eq_ofJoint (P : JointDist) (eL eR : Vec2Q) :
    ofJoint (jointOf (ofJoint P)) eL eR = ofJoint P eL eR := by
  rw [jointOf_ofJoint]

def IsEffect (e : Vec2Q) : Prop := 0 ≤ e.x ∧ e.x ≤ 1 ∧ 0 ≤ e.y ∧ e.y ≤ 1

theorem isEffect_single : IsEffect ⟨1, 0⟩ ∧ IsEffect ⟨0, 1⟩ := by
  dsimp [IsEffect]; decide

theorem composite_state_iff_joint_distribution (P Q : JointDist) :
    (∀ eL eR, ofJoint P eL eR = ofJoint Q eL eR) ↔ P = Q := by
  constructor
  · intro h
    have h1 := h ⟨1, 0⟩ ⟨1, 0⟩
    have h2 := h ⟨1, 0⟩ ⟨0, 1⟩
    have h3 := h ⟨0, 1⟩ ⟨1, 0⟩
    have h4 := h ⟨0, 1⟩ ⟨0, 1⟩
    dsimp [ofJoint] at h1 h2 h3 h4
    ext <;> omega
  · intro h _ _; rw [h]

theorem joint_unique (P Q : JointDist) (h : jointOf (ofJoint P) = jointOf (ofJoint Q)) :
    P = Q := by
  rw [jointOf_ofJoint, jointOf_ofJoint] at h
  exact h

theorem no_signalling_does_not_force_the_local_composite :
    chsh 1 1 1 (-1) = 4 ∧ (∀ g, IsBinaryPM1 g → chshInt g ≤ 2) :=
  pr_box_packet_table

end WitnessedDifference.Composition
