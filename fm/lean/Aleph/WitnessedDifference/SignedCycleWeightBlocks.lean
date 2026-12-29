import WitnessedDifference.CycleRepairWeightBlocks

namespace WitnessedDifference.SignedCycleWeightBlocks
open FiniteHermitianization
open ConstructiveRationalHost (ofInt_add)
open RationalWeightBlocks (squareMass)
open CycleRepairWeightBlocks (Sector Vertex restrict shifted)
open CycleL1Minimum (hol cobd sumOver_sub cobd_sum_zero)

def block (n : Nat) (positive : 0 < n) (charge : Int) : List Q :=
  let xs := RationalWeightBlocks.block n positive charge.natAbs
  if charge < 0 then xs.map Neg.neg else xs

def moment : List Q → Q
  | [] => 0
  | x :: xs => x + moment xs

private theorem moment_replicate (count : Nat) (x : Q) :
    moment (List.replicate count x) = Q.ofInt count * x := by
  induction count with
  | zero => exact (Q.zero_mul _).symm
  | succ count ih =>
    rw [List.replicate_succ, moment, ih, Int.natCast_succ, ofInt_add, Q.add_mul]
    change _ = _ + (1 : Q) * x
    rw [Q.one_mul, Q.add_comm]

theorem signed_block_recovers_charge (n : Nat) (positive : 0 < n) (charge : Int) :
    moment (block n positive charge) = Q.ofInt charge := by
  by_cases negative : charge < 0
  · have size : (charge.natAbs : Int) = -charge := by omega
    simp only [block, if_pos negative, RationalWeightBlocks.block, List.map_replicate,
      moment_replicate, RationalWeightBlocks.unit, Q.ofInt, RawRat.ofInt, Q.mk_neg, Q.mk_mul]
    apply Quotient.sound
    change (↑(charge.natAbs*n) * (-1) : Int) * 1 = charge * (1*(n : Int))
    rw [Int.natCast_mul, size]
    int_ring
  · have size : (charge.natAbs : Int) = charge := by omega
    simp only [block, if_neg negative, RationalWeightBlocks.block, moment_replicate,
      RationalWeightBlocks.unit, Q.ofInt, RawRat.ofInt, Q.mk_mul]
    apply Quotient.sound
    change (↑(charge.natAbs*n) * 1 : Int) * 1 = charge * (1*(n : Int))
    rw [Int.natCast_mul, size, Int.mul_one, Int.mul_one, Int.one_mul]

private theorem square_neg (xs : List Q) : squareMass (xs.map Neg.neg) = squareMass xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, squareMass, ih]
    rat_ring

private theorem same_block_squared_mass (n : Nat) (positive : 0 < n) (charge : Int) :
    squareMass (block n positive charge) =
      squareMass (RationalWeightBlocks.block n positive charge.natAbs) := by
  unfold block
  split
  · apply square_neg
  · rfl

theorem signed_block_mass (n : Nat) (positive : 0 < n) (charge : Int) :
    squareMass (block n positive charge) = Q.mk ⟨charge.natAbs, n, by omega⟩ := by
  rw [same_block_squared_mass, RationalWeightBlocks.block_mass]

theorem reverse_charge_negates_block (n : Nat) (positive : 0 < n) (charge : Int) :
    block n positive (-charge) = (block n positive charge).map Neg.neg := by
  rcases Int.lt_trichotomy charge 0 with negative | zero | above
  · have opposite : ¬ -charge < 0 := by omega
    simp only [block, Int.natAbs_neg, if_pos negative, if_neg opposite, List.map_map]
    simp [Function.comp_def, Q.neg_neg]
  · subst charge
    simp [block, RationalWeightBlocks.block]
  · have nonnegative : ¬ charge < 0 := by omega
    have opposite : -charge < 0 := by omega
    simp only [block, Int.natAbs_neg, if_neg nonnegative, if_pos opposite]

def total (charges : List Int) : Nat := (charges.map Int.natAbs).sum

def lift (charges : List Int) (positive : 0 < total charges) : List (List Q) :=
  charges.map (block (total charges) positive)

theorem lift_recovers_charges (charges : List Int) (positive : 0 < total charges) :
    (lift charges positive).map moment = charges.map Q.ofInt := by
  simp only [lift, List.map_map, Function.comp_def, signed_block_recovers_charge]

private theorem square_append (xs ys : List Q) :
    squareMass (xs ++ ys) = squareMass xs + squareMass ys := by
  induction xs with
  | nil => exact (Q.zero_add _).symm
  | cons _ _ ih => simp only [List.cons_append, squareMass, ih, Q.add_assoc]

private theorem same_flatten (charges : List Int) (n : Nat) (positive : 0 < n) :
    let signed := (charges.map (block n positive)).flatten
    let unsigned := (charges.map (fun c => RationalWeightBlocks.block n positive c.natAbs)).flatten
    squareMass signed = squareMass unsigned ∧ signed.length = unsigned.length := by
  induction charges with
  | nil => exact ⟨rfl, rfl⟩
  | cons ch tail ih =>
    dsimp only at ih ⊢
    simp only [List.map_cons, List.flatten_cons, square_append, List.length_append,
      same_block_squared_mass, ih.1, ih.2]
    unfold block
    split <;> simp

theorem lift_normalized (charges : List Int) (positive : 0 < total charges) :
    squareMass (lift charges positive).flatten = 1 ∧
      (lift charges positive).flatten.length = total charges * total charges := by
  have same := same_flatten charges (total charges) positive
  have form : (charges.map (fun c => RationalWeightBlocks.block (total charges) positive c.natAbs)) =
      RationalWeightBlocks.lift (charges.map Int.natAbs) positive := by
    change _ = (charges.map Int.natAbs).map (RationalWeightBlocks.block (total charges) positive)
    rw [List.map_map]
    rfl
  dsimp only at same
  rw [form] at same
  exact ⟨same.1.trans (RationalWeightBlocks.normalized _ positive),
    same.2.trans (RationalWeightBlocks.coordinate_count _ positive)⟩

private theorem embed_int_inj {x y : Int} (eq : Q.ofInt x = Q.ofInt y) : x = y := by
  have values := Quotient.exact eq
  change x*1 = y*1 at values
  omega

theorem lift_equality_iff_charges (xs ys : List Int) (hx : 0 < total xs) (hy : 0 < total ys) :
    lift xs hx = lift ys hy ↔ xs = ys := by
  constructor
  · intro same
    have values := congrArg (List.map moment) same
    rw [lift_recovers_charges, lift_recovers_charges] at values
    exact (List.map_inj_right (fun _ _ eq => embed_int_inj eq)).mp values
  · rintro rfl
    rfl

def cycleCharge (s : Sector) : Int := (s.price s.light.val : Int) * hol s.size s.claims

def cycleCharges {n : Nat} (sectors : Fin n → Sector) : List Int := List.ofFn (cycleCharge ∘ sectors)

theorem magnitude_recovers_cycle_weights {n : Nat} (sectors : Fin n → Sector) :
    (cycleCharges sectors).map Int.natAbs = CycleRepairWeightBlocks.weights sectors := by
  simp only [cycleCharges, CycleRepairWeightBlocks.weights, List.map_ofFn, Function.comp_def,
    cycleCharge, CycleRepairWeightBlocks.weight, Int.natAbs_mul, Int.natAbs_natCast]
  congr 1
  funext i
  have absolute : (Obstruction.qabs (hol (sectors i).size (sectors i).claims)).toNat =
      (hol (sectors i).size (sectors i).claims).natAbs := by
    unfold Obstruction.qabs
    split <;> omega
  rw [absolute]

theorem cycle_charges_gauge_invariant {n : Nat} (sectors : Fin n → Sector) (u : Vertex n → Int) :
    cycleCharges (fun i => shifted (sectors i) (restrict u i)) = cycleCharges sectors := by
  unfold cycleCharges
  congr 1
  funext i
  simp only [Function.comp_apply, cycleCharge, shifted, hol, sumOver_sub, cobd_sum_zero, Int.sub_zero]

private def a : Q := Q.mk ⟨3, 5, by decide⟩
private def b : Q := Q.mk ⟨4, 5, by decide⟩

def mix (row : Q × Q) : Q × Q := (a*row.1 + b*row.2, -b*row.1 + a*row.2)

theorem mix_preserves_pair_mass (row : Q × Q) :
    (mix row).1*(mix row).1 + (mix row).2*(mix row).2 = row.1*row.1 + row.2*row.2 := by
  have unit : a*a + b*b = 1 := by decide +kernel
  calc
    _ = (a*a + b*b) * (row.1*row.1 + row.2*row.2) := by simp only [mix]; rat_ring
    _ = _ := by rw [unit, Q.one_mul]

private def unitCycle (q : Int) : Sector where
  size := 2
  claims i := if i = 0 then q else 0
  price _ := 1
  light := ⟨0, by decide⟩
  lightest _ := by decide

private def fixture (q : Int) : List (List Q) :=
  let charges := cycleCharges (fun i : Fin 2 => unitCycle (if i = 0 then 1 else q))
  lift charges (by
    have form : charges = [1,q] := by
      simp [charges, cycleCharges, List.ofFn_succ, cycleCharge, unitCycle, hol,
        show List.range 2 = [0,1] by decide]
    rw [form]
    simp [total]
    omega)

private def report (blocks : List (List Q)) : Q × Q :=
  let aligned := (blocks.headD []).zip ((blocks[1]?).getD [])
  let outputs := aligned.map mix
  (squareMass (outputs.map Prod.fst), squareMass (outputs.map Prod.snd))

theorem fixed_mixing_sees_cycle_sign :
    (fixture 1).map squareMass = (fixture (-1)).map squareMass ∧
    report (fixture 1) = (Q.mk ⟨49, 50, by decide⟩, Q.mk ⟨1, 50, by decide⟩) ∧
    report (fixture (-1)) = (Q.mk ⟨1, 50, by decide⟩, Q.mk ⟨49, 50, by decide⟩) := by
  decide +kernel

#print axioms signed_block_recovers_charge
#print axioms signed_block_mass
#print axioms reverse_charge_negates_block
#print axioms lift_recovers_charges
#print axioms lift_normalized
#print axioms lift_equality_iff_charges
#print axioms magnitude_recovers_cycle_weights
#print axioms cycle_charges_gauge_invariant
#print axioms mix_preserves_pair_mass
#print axioms fixed_mixing_sees_cycle_sign
end WitnessedDifference.SignedCycleWeightBlocks
