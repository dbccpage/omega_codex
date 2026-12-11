import WitnessedDifference.FiberMinimaxAcceptor

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/Batch01/Reports.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
Batch 01 report, defect, sample, and descent adapters.

Collision and verdict-ceiling rows cite `FiberMinimaxAcceptor`. The Boolean
defect rows are the ledger statements. `LGGR-PVIII-C-11` is not closed here:
the Boolean identity `eg = e1 && e2` is one conjunct, not the G1–G4 package.
-/

namespace WitnessedDifference.LggrRecovery.Batch01.Reports

open WitnessedDifference.ComponentReports
open WitnessedDifference.FiberMinimaxAcceptor

def bint (b : Bool) : Int :=
  if b then 1 else 0

def delta (eg loc : Bool) : Int :=
  bint eg - bint loc

def delta2 (e1 e2 eg : Bool) : Int :=
  bint eg - bint e1 * bint e2

/-- `LGGR-PVII-C-01`: a collision refutes every decoder `D ∘ p`. -/
theorem collision_refutes_decoder {X A B : Type} (p : X → A) (q : X → B) (D : A → B)
    (h : Collision p q) : ¬ ∀ x, D (p x) = q x :=
  no_exact_evaluator_of_collision p q (fun z => D (p z)) (fun _ _ hxy => congrArg D hxy) h

/-- `LGGR-PVII-C-02`: postprocessing preserves a collision. -/
theorem postprocessing_preserves_collision {X A A' B : Type}
    (p : X → A) (q : X → B) (f : A → A') (h : Collision p q) :
    Collision (fun z => f (p z)) q := by
  obtain ⟨x, y, hp, hq⟩ := h
  exact ⟨x, y, congrArg f hp, hq⟩

/-- `LGGR-PVII-C-03`. -/
theorem report_only_misses_one {X A B : Type} [DecidableEq B] (p : X → A) (q : X → B) (E : A → B)
    (x y : X) (hxy : p x = p y) (hne : q x ≠ q y) :
    E (p x) ≠ q x ∨ E (p y) ≠ q y :=
  @verdict_ceiling_comp X A B _ p q E x y hxy hne

def HasCollision {X A B : Type} (p : X → A) (q : X → B) (T : List X) : Prop :=
  ∃ x, x ∈ T ∧ ∃ y, y ∈ T ∧ p x = p y ∧ q x ≠ q y

/-- `LGGR-PVIII-C-01`. -/
theorem collision_monotonicity {X A B : Type} (p : X → A) (q : X → B)
    (T T' : List X) (h : HasCollision p q T) (hsub : ∀ z, z ∈ T → z ∈ T') :
    HasCollision p q T' := by
  obtain ⟨x, hx, y, hy, hp, hq⟩ := h
  exact ⟨x, hsub x hx, y, hsub y hy, hp, hq⟩

/-- `LGGR-PVIII-C-02`. -/
theorem postprocessing_preserves_trace_collision {X A A' B : Type}
    (p : X → A) (q : X → B) (f : A → A') (T : List X) (h : HasCollision p q T) :
    HasCollision (fun z => f (p z)) q T := by
  obtain ⟨x, hx, y, hy, hp, hq⟩ := h
  exact ⟨x, hx, y, hy, congrArg f hp, hq⟩

/-- `LGGR-PVIII-C-03`. -/
theorem streaming_verdict_ceiling {X A B : Type} [DecidableEq B]
    (p : X → A) (q : X → B) (E : A → B) (T : List X) (h : HasCollision p q T) :
    ∃ x, x ∈ T ∧ E (p x) ≠ q x := by
  obtain ⟨x, hx, y, hy, hp, hq⟩ := h
  cases @verdict_ceiling_comp X A B _ p q E x y hp hq with
  | inl h1 => exact ⟨x, hx, h1⟩
  | inr h2 => exact ⟨y, hy, h2⟩

/-- `LGGR-PVII-C-04`. -/
theorem product_defect_trichotomy (e1 e2 eg : Bool) :
    (delta2 e1 e2 eg = -1 ∨ delta2 e1 e2 eg = 0 ∨ delta2 e1 e2 eg = 1) ∧
    (delta2 e1 e2 eg = -1 ↔ (e1 = true ∧ e2 = true ∧ eg = false)) := by
  cases e1 <;> cases e2 <;> cases eg <;> decide

/-- `LGGR-PII-M1` and `LGGR-PIII-LGGR3-C02`, for a Boolean local product. -/
theorem local_defect_trichotomy (eg loc : Bool) :
    delta eg loc = -1 ∨ delta eg loc = 0 ∨ delta eg loc = 1 := by
  cases eg <;> cases loc <;> decide

/-- `LGGR-PII-M2`. -/
theorem local_defect_neg_one_iff (eg loc : Bool) :
    delta eg loc = -1 ↔ (eg = false ∧ loc = true) := by
  cases eg <;> cases loc <;> decide

/-- `LGGR-PIII-LGGR3-C03`. -/
theorem one_one_zero_witness : delta2 true true false = -1 := by
  decide

/-- `LGGR-PII-M5`. -/
theorem three_defects_can_leave_the_trichotomy :
    delta false true + delta false true + delta false true = -3 := by
  decide

/-- `LGGR-PII-M6`. -/
theorem zero_defect_not_both_pass : delta false false = 0 ∧ ¬ (false = true ∧ false = true) := by
  decide

/-- `LGGR-PII-M7`. -/
theorem product_equal_global_forces_zero (eg : Bool) : delta2 eg true eg = 0 := by
  cases eg <;> decide

theorem copied_validator_failing_peer : delta2 true false true = 1 := by
  decide

/-- `LGGR-PII-M8` and `LGGR-PIII-LGGR3-C09`. -/
theorem disagreement_blocks_factor {X A B : Type} (p : X → A) (E : X → B) (x y : X)
    (hp : p x = p y) (hne : E x ≠ E y) :
    ¬ ∃ D : A → B, ∀ z, D (p z) = E z := by
  intro ⟨D, hD⟩
  apply hne
  rw [← hD x, ← hD y, hp]

/-- `LGGR-PII-M9`, with the local verdict constant on the carrier. -/
theorem carrier_local_disagreement_forces_ngd {X A : Type}
    (p : X → A) (loc : A → Bool) (global : X → Bool) (x y : X)
    (hp : p x = p y) (hg : global x ≠ global y) (hl : loc (p x) = true) :
    delta (global x) (loc (p x)) = -1 ∨ delta (global y) (loc (p y)) = -1 := by
  have hy : loc (p y) = true := by rw [← hp]; exact hl
  cases hx : global x <;> cases hyg : global y
  · exact absurd (hx.trans hyg.symm) hg
  · left
    simp [delta, bint, hl]
  · right
    simp [delta, bint, hy]
  · exact absurd (hx.trans hyg.symm) hg

def sumInt : List Int → Int
  | [] => 0
  | a :: as => a + sumInt as

theorem sumInt_map_sub (rows : List (Int × Int)) :
    sumInt (rows.map Prod.fst) - sumInt (rows.map Prod.snd) =
      sumInt (rows.map fun p => p.1 - p.2) := by
  induction rows with
  | nil => rfl
  | cons hd tl ih =>
    simp [sumInt, List.map_cons]
    omega

/-- `LGGR-PIII-LGGR3-C04`. -/
theorem sample_global_minus_local (rows : List (Int × Int)) :
    sumInt (rows.map Prod.fst) - sumInt (rows.map Prod.snd) =
      sumInt (rows.map fun p => p.1 - p.2) :=
  sumInt_map_sub rows

/-- `LGGR-PIII-LGGR3-C05`. -/
theorem zero_aggregate_not_pointwise :
    ((1 : Int) + (-1) = 0) ∧ ¬ ((1 : Int) = 0 ∧ (-1 : Int) = 0) := by
  decide

def phoneSamples : List (Int × Int × Int) :=
  [(1, 1, 1), (1, 1, 0), (1, 1, 0), (0, 1, 0), (0, 0, 0)]

def phoneGlobal (samples : List (Int × Int × Int)) : Int :=
  sumInt (samples.map fun t => t.2.2)

def phoneLocal (samples : List (Int × Int × Int)) : Int :=
  sumInt (samples.map fun t => t.1 * t.2.1)

def phoneDefect (samples : List (Int × Int × Int)) : Int :=
  sumInt (samples.map fun t => t.2.2 - t.1 * t.2.1)

/-- `LGGR-PIII-LGGR3-C06`, the five archived triples. -/
theorem phone_totals :
    phoneGlobal phoneSamples = 1 ∧ phoneLocal phoneSamples = 3 ∧ phoneDefect phoneSamples = -2 := by
  decide

/-- `LGGR-PIII-LGGR3-C08`: a map through the observation quotient is constant on fibres.
The converse, with a section of the realized image, is the existing decoder criterion. -/
theorem factors_constant_on_fibres {X A B : Type} (p : X → A) (q : X → B)
    (sec : Image p → X) (hsec : ∀ a : Image p, p (sec a) = a.1) :
    (∃ D, IsDecoder p q D) ↔ FiberConstant p q :=
  decoder_exists_iff_fiber_constant p q sec hsec

/-- `LGGR-PIII-LGGR3-C11`. -/
theorem weight_changes_nonzero_score (w1 w2 R : Int) (hR : R ≠ 0) (hw : w1 ≠ w2) :
    w1 * R ≠ w2 * R := by
  intro h
  if hpos : 0 < R then
    if hlt : w1 < w2 then
      exact Int.ne_of_lt (Int.mul_lt_mul_of_pos_right hlt hpos) h
    else if hgt : w2 < w1 then
      exact Int.ne_of_lt (Int.mul_lt_mul_of_pos_right hgt hpos) h.symm
    else
      exact hw (by omega)
  else if hneg : R < 0 then
    if hlt : w1 < w2 then
      have hm : w2 * R < w1 * R := by
        have hm' := Int.mul_lt_mul_of_neg_left hlt hneg
        rw [Int.mul_comm R w2, Int.mul_comm R w1] at hm'
        exact hm'
      exact Int.ne_of_lt hm h.symm
    else if hgt : w2 < w1 then
      have hm : w1 * R < w2 * R := by
        have hm' := Int.mul_lt_mul_of_neg_left hgt hneg
        rw [Int.mul_comm R w1, Int.mul_comm R w2] at hm'
        exact hm'
      exact Int.ne_of_lt hm h
    else
      exact hw (by omega)
  else
    exact hR (by omega)

/-- `LGGR-PIII-LGGR3-C12`. -/
theorem preserved_triple_preserves_defect (e1 e2 eg e1' e2' eg' : Int)
    (h : e1' = e1 ∧ e2' = e2 ∧ eg' = eg) :
    eg' - e1' * e2' = eg - e1 * e2 := by
  rcases h with ⟨h1, h2, h3⟩
  simp [h1, h2, h3]

/-- `LGGR-PIII-LGGR3-C14`: constant rejection fails on a passing trace. -/
theorem constant_rejection_is_not_adequate :
    (fun (_ : Unit) => false) () ≠ true := by
  decide

/-- `LGGR-PVI-LGGRVI-C01`. -/
theorem postprocessor_preserves_equal_observations {X A A' : Type}
    (p : X → A) (f : A → A') (x y : X) (h : p x = p y) :
    f (p x) = f (p y) :=
  congrArg f h

/-- `LGGR-PVI-LGGRVI-C02`. -/
theorem zero_preserving_accepts_zero_fibre {X A : Type}
    (p : X → A) (f : A → Bool) (zero : A) (hf : f zero = true) (x : X) (h : p x = zero) :
    f (p x) = true := by
  rw [h, hf]

theorem sumInt_append (xs ys : List Int) : sumInt (xs ++ ys) = sumInt xs + sumInt ys := by
  induction xs with
  | nil => simp [sumInt]
  | cons a as ih =>
    simp [sumInt, ih]
    omega

theorem sumInt_map_mul (a : Int) (right : List Int) :
    sumInt (right.map fun b => a * b) = a * sumInt right := by
  induction right with
  | nil => simp [sumInt]
  | cons b bs ih =>
    simp only [List.map_cons, sumInt]
    rw [ih, Int.mul_add]

def pairwiseSum (left right : List Int) : Int :=
  sumInt (left.flatMap fun a => right.map fun b => a * b)

def boundarySum (groups : List (List Int × List Int)) : Int :=
  sumInt (groups.map fun g => sumInt g.1 * sumInt g.2)

theorem flatMap_mul_sum (left right : List Int) :
    pairwiseSum left right = sumInt left * sumInt right := by
  unfold pairwiseSum
  induction left with
  | nil => simp [sumInt]
  | cons a as ih =>
    rw [List.flatMap_cons, sumInt_append, sumInt_map_mul, ih, sumInt, Int.add_mul]

/-- `LGGR-PIII-LGGR3-C07`: flattened boundary products sum to the product of the side sums. -/
theorem boundary_product_sum (groups : List (List Int × List Int)) :
    sumInt (groups.flatMap fun g => g.1.flatMap fun a => g.2.map fun b => a * b) =
      boundarySum groups := by
  induction groups with
  | nil => simp [sumInt, boundarySum]
  | cons g gs ih =>
    rw [List.flatMap_cons, sumInt_append, ih]
    have hhead : sumInt (g.1.flatMap fun a => g.2.map fun b => a * b) =
        sumInt g.1 * sumInt g.2 := by
      simpa [pairwiseSum] using flatMap_mul_sum g.1 g.2
    rw [hhead]
    simp [boundarySum, sumInt]

end WitnessedDifference.LggrRecovery.Batch01.Reports
