import Computation.WitnessedDifferenceErasure
import Computation.PolyTimeClasses
import LGGR.PrimitiveDifference

/-!
Finite tests for the Holographic Retraction Gambit, using Omega Codex PR 526 at 759656e0.
Build Computation.WitnessedDifferenceErasure, Computation.PolyTimeClasses and
LGGR.PrimitiveDifference, then run lake env lean FanoRetractionProbe.lean.

A legal lift stores one pole for the three equal external ports. The candidate
exchange sign uses two occupations measured relative to that pole. The separate
four-wire calculation uses ordinary terminal bits in a declared cyclic order.
-/
namespace FanoRetractionProbe
open OmegaCodex.Computation.WitnessedDifferenceErasure

section FixedTarget
open OmegaCodex.Computation.PolyTimeClasses

def fanoAccept : Word → Prop
  | [a, b, c] => ∃ u v w z : Bool, six a b c u v w z = true
  | _ => False

def encodeDecision (w : Word) : Word :=
  if w = [true] then [false, false, false] else [false, false, true]

theorem encoder_spec (w : Word) :
    (encodeDecision w).length = 3 ∧ (fanoAccept (encodeDecision w) ↔ w = [true]) := by
  by_cases h : w = [true]
  · simp only [encodeDecision, if_pos h]
    exact ⟨rfl, fun _ => h, fun _ => (boundary_iff false false false).mpr ⟨rfl, rfl⟩⟩
  · simp only [encodeDecision, if_neg h]
    refine ⟨rfl, ?_, fun yes => False.elim (h yes)⟩
    intro ok
    exact False.elim (Bool.noConfusion ((boundary_iff false false true).mp ok).2)

def ReducesToFano (M : CostModel) (L : Word → Prop) : Prop :=
  ∃ p : M.Prog, PolyProg M p ∧ (∀ x, (M.out p x).length = 3) ∧
    ∀ x, L x ↔ fanoAccept (M.out p x)

-- The two hypotheses give the abstract machine the fixed three-bit reader
-- and writer. The complexity of the instance-dependent projection is charged.
theorem reduces_iff_inP (M : CostModel) (L : Word → Prop)
    (reader : InP M fanoAccept)
    (writer : ∃ p : M.Prog, PolyProg M p ∧ ∀ w, M.out p w = encodeDecision w) :
    ReducesToFano M L ↔ InP M L := by
  constructor
  · rintro ⟨p, hp, _, spec⟩
    exact inP_congr (fun w => (spec w).symm) (inP_preimage reader hp)
  · rintro ⟨d, hd, decides⟩
    obtain ⟨p, hp, spec⟩ := writer
    refine ⟨M.comp p d, comp_poly hd hp, ?_, ?_⟩
    · intro x
      rw [out_comp, spec]
      exact (encoder_spec _).1
    · intro x
      rw [out_comp, spec]
      exact (decides x).trans (encoder_spec _).2.symm

theorem universality_iff_pequalsnp (M : CostModel) (pair : Word → Word → Word)
    (reader : InP M fanoAccept)
    (writer : ∃ p : M.Prog, PolyProg M p ∧ ∀ w, M.out p w = encodeDecision w) :
    (∀ L, NP M pair L → ReducesToFano M L) ↔ PEqualsNP M pair := by
  constructor
  · intro h L hnp
    exact (reduces_iff_inP M L reader writer).mp (h L hnp)
  · intro h L hnp
    exact (reduces_iff_inP M L reader writer).mpr (h L hnp)
end FixedTarget

section Cover

-- Keep a surviving line (a,u,v) as the interface. The private vertices
-- are now b,c,w,z. A valid visible tuple gives an explicit private lift.
theorem canonical_present_line (a u v : Bool) :
    six a a a u v (!a) (!a) = mixedBit a u v := by
  cases a <;> cases u <;> cases v <;> decide

theorem present_line_iff (a u v : Bool) :
    (∃ b c w z : Bool, six a b c u v w z = true) ↔ mixedBit a u v = true := by
  constructor
  · rintro ⟨b, c, w, z, h⟩
    by_cases hmix : mixedBit a u v = true
    · exact hmix
    · simp [six, hmix] at h
  · intro h
    exact ⟨a, a, !a, !a, (canonical_present_line a u v).trans h⟩

-- A single visible readout is shared. Every report gets its own four
-- private bits, indexed by the report. No interface compatibility is assumed.
theorem all_rows_lift_iff {α : Type} {n : Nat} (r : α → Bool) (rows : Fin n → Report α) :
    (∃ b c w z : Fin n → Bool, ∀ i, six (r (rows i).anchor) (b i) (c i)
      (r (rows i).left) (r (rows i).right) (w i) (z i) = true) ↔
      ∀ i, Mixed r (rows i) := by
  constructor
  · rintro ⟨b, c, w, z, h⟩ i
    exact (mixedBit_iff r (rows i)).mp ((present_line_iff _ _ _).mp
      ⟨b i, c i, w i, z i, h i⟩)
  · intro h
    let pole := fun i => r (rows i).anchor
    refine ⟨pole, pole, (fun i => !(pole i)), (fun i => !(pole i)), ?_⟩
    intro i
    exact (canonical_present_line _ _ _).trans ((mixedBit_iff r (rows i)).mpr (h i))

def sumBoolNat (f : Bool → Nat) : Nat := f false + f true

def presentCount (a u v : Bool) : Nat :=
  sumBoolNat fun b => sumBoolNat fun c => sumBoolNat fun w => sumBoolNat fun z =>
    if six a b c u v w z then 1 else 0

theorem present_line_count (a u v : Bool) :
    presentCount a u v = (if mixedBit a u v then (if u = v then 3 else 1) else 0) := by
  cases a <;> cases u <;> cases v <;> decide

def rotations (a b c : Bool) : Nat := presentCount a b c * presentCount b c a * presentCount c a b

theorem three_rotations (a b c : Bool) :
    rotations a b c = (if mixedBit a b c then 3 else 0) := by
  cases a <;> cases b <;> cases c <;> decide

def visible {α : Type} (r : α → Bool) (p : Report α) :=
  mixedBit (r p.anchor) (r p.left) (r p.right)

def coverWeight {α : Type} (r : α → Bool) (rows : List (Report α)) : Nat :=
  (rows.map fun p => rotations (r p.anchor) (r p.left) (r p.right)).prod

theorem fixed_readout_weight {α : Type} (r : α → Bool) (rows : List (Report α)) :
    coverWeight r rows = if rows.all (visible r) then 3 ^ rows.length else 0 := by
  induction rows with
  | nil => rfl
  | cons p tail ih =>
    change rotations (r p.anchor) (r p.left) (r p.right) * coverWeight r tail = _
    rw [three_rotations, ih]
    change (if visible r p then 3 else 0) * _ = _
    cases hv : visible r p <;> cases ht : tail.all (visible r) <;>
      simp [hv, ht, Nat.pow_succ, Nat.mul_comm]

theorem total_rotated_count {α : Type} (rows : List (Report α)) (readouts : List (α → Bool)) :
    (readouts.map (fun r => coverWeight r rows)).sum =
      3 ^ rows.length * (readouts.filter (fun r => rows.all (visible r))).length := by
  induction readouts with
  | nil => simp
  | cons r rs ih =>
    rw [List.map_cons, List.sum_cons, fixed_readout_weight, ih]
    cases hr : rows.all (visible r) <;> simp [hr, Nat.mul_add, Nat.add_comm]

end Cover

structure Lift where
  pole : Bool
  u : Bool
  v : Bool
  w : Bool
  z : Bool
  valid : six pole pole pole u v w z = true

def liftBoundary (a : Bool) : Lift :=
  ⟨a, !a, !a, !a, !a, six_realizes_agreement a⟩

def negativeExchange (pole u v : Bool) : Bool :=
  (Bool.xor pole u) && (Bool.xor pole v)

theorem exchange_global_flip (a u v : Bool) :
    negativeExchange (!a) (!u) (!v) = negativeExchange a u v := by
  cases a <;> cases u <;> cases v <;> decide

private theorem xor_zero (a b : Bool) : Bool.xor a b = false ↔ a = b := by
  cases a <;> cases b <;> decide

def exchangeBit (x : Lift) := negativeExchange x.pole x.u x.v

-- First residual bit distinguishes external readings. The second records
-- whether the chosen exchange sign differs between the two completions.
def kernel : OmegaCore.PrimitiveDifference Lift (Bool × Bool) where
  δ x y := (Bool.xor x.pole y.pole, Bool.xor (exchangeBit x) (exchangeBit y))
  Zero value := value.1 = false
  zero_refl x := (xor_zero x.pole x.pole).mpr rfl
  zero_symm x y h := (xor_zero y.pole x.pole).mpr ((xor_zero x.pole y.pole).mp h).symm
  zero_trans x y z hxy hyz :=
    (xor_zero x.pole z.pole).mpr (((xor_zero x.pole y.pole).mp hxy).trans
      ((xor_zero y.pole z.pole).mp hyz))

def negativeLift : Lift := ⟨false, true, true, true, true, by decide⟩
def positiveLift : Lift := ⟨false, false, true, true, true, by decide⟩

theorem section_and_failed_sign_descent :
    (∃ s : Bool → Lift, ∀ a, (s a).pole = a) ∧ ¬ kernel.DeltaCongruent := by
  refine ⟨⟨liftBoundary, fun _ => rfl⟩, ?_⟩
  intro h
  have collision := h negativeLift positiveLift negativeLift negativeLift rfl rfl
  have impossible : (false : Bool) = true := congrArg Prod.snd collision
  exact Bool.noConfusion impossible

theorem no_binary_exchange_factor :
    ¬ ∃ f : kernel.ResidualQuotient → kernel.ResidualQuotient → Bool × Bool,
      ∀ x y, f (kernel.classOf x) (kernel.classOf y) = kernel.δ x y :=
  fun h => section_and_failed_sign_descent.2
    ((OmegaCore.PrimitiveDifference.deltaFactor_exists_iff_deltaCongruent kernel).mp h)

def sumBit (f : Bool → Int) : Int := f false + f true

def walshEntry (frequency value : Bool) : Int := if frequency && value then -1 else 1

def walshNAE (i j k : Bool) : Int :=
  sumBit fun a => sumBit fun b => sumBit fun c =>
    (if mixedBit a b c then 1 else 0) * walshEntry i a * walshEntry j b * walshEntry k c

theorem walsh_nae_table (i j k : Bool) :
    walshNAE i j k =
      (if Bool.xor i (Bool.xor j k) then 0 else if i || j || k then -2 else 6) := by
  cases i <;> cases j <;> cases k <;> decide

def equalityWire (a b : Bool) : Int :=
  Int.ofNat (extensionCount a b false + extensionCount a b true)

theorem wire_is_weighted_equality (a b : Bool) :
    equalityWire a b = (if a = b then 5 else 0) := by
  cases a <;> cases b <;> decide

abbrev FourPort := Bool → Bool → Bool → Bool → Int

def ordinary (a b c d : Bool) : Int := equalityWire a c * equalityWire b d
def adjacent (a b c d : Bool) : Int := equalityWire a b * equalityWire c d
def fermionic (a b c d : Bool) : Int := if a && b then -ordinary a b c d else ordinary a b c d
def occupied (a b c d : Bool) : Int := if a && b && c && d then 1 else 0

-- The four external ports appear in the cyclic order a,b,c,d. A planar
-- even matchgate satisfies this Grassmann-Pluecker relation with residual 0.
def fourPortResidual (f : FourPort) : Int :=
  f false false false false * f true true true true -
  f true true false false * f false false true true +
  f true false true false * f false true false true -
  f true false false true * f false true true false

def close (f g : FourPort) : Int :=
  sumBit fun a => sumBit fun b => sumBit fun c => sumBit fun d =>
    f a b c d * g a b c d

theorem crossing_residuals :
    fourPortResidual ordinary = 1250 ∧ fourPortResidual fermionic = 0 ∧
    fourPortResidual occupied = 0 ∧ fourPortResidual adjacent = 0 := by decide

theorem crossing_and_correction (a b c d : Bool) :
    ((ordinary a b c d ≠ 0) ↔ (fermionic a b c d ≠ 0)) ∧
    ordinary a b c d = fermionic a b c d + 50 * occupied a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem closed_cancellation :
    close ordinary adjacent = 1250 ∧ close fermionic adjacent = 0 ∧
      close occupied adjacent = 25 := by decide

theorem odd_fibre_survives_signs (positive negative k : Nat)
    (size : positive + negative = 2 * k + 1) : positive ≠ negative := by omega

#print axioms encoder_spec
#print axioms reduces_iff_inP
#print axioms universality_iff_pequalsnp
#print axioms canonical_present_line
#print axioms present_line_iff
#print axioms all_rows_lift_iff
#print axioms present_line_count
#print axioms three_rotations
#print axioms fixed_readout_weight
#print axioms total_rotated_count
#print axioms exchange_global_flip
#print axioms section_and_failed_sign_descent
#print axioms no_binary_exchange_factor
#print axioms walsh_nae_table
#print axioms wire_is_weighted_equality
#print axioms crossing_residuals
#print axioms crossing_and_correction
#print axioms closed_cancellation
#print axioms odd_fibre_survives_signs
end FanoRetractionProbe
