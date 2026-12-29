import Aleph.«0.1.5.0.0.ReportCapacity»

/-!
# Report descent, tests, and minimum finite widths

AuthorityEffect: None.

Report descent on quotients and supplied sections (using
`Aleph.Obstruction.FiberConstant`/`RealizedReportFiber` directly without any
forward import), observation budgets, and minimum report widths (2 for one
edge, 3 for the five-cycle).
-/
set_option autoImplicit false

namespace Anomalon.Reports
universe u v w

def FibreConstant {X : Type u} {P : Type v} {Y : Type w}
    (rep : X → P) (need : X → Y) : Prop :=
  Aleph.Obstruction.FiberConstant rep need

def Decodes {X : Type u} {P : Type v} {Y : Type w}
    (rep : X → P) (need : X → Y) (decode : P → Y) : Prop :=
  ∀ x, decode (rep x) = need x

def Factors {X : Type u} {P : Type v} {Y : Type w}
    (rep : X → P) (need : X → Y) : Prop := Aleph.Obstruction.Factors rep need

abbrev Task (X P Y : Type) := Aleph.ReportCapacity.ReportTask X P Y
abbrev Obstruction {X P Y : Type} (T : Task X P Y) := Aleph.ReportCapacity.Obstruction T

theorem decodes_fibreConstant {X : Type u} {P : Type v} {Y : Type w}
    {rep : X → P} {need : X → Y} {decode : P → Y}
    (h : Decodes rep need decode) : FibreConstant rep need := by
  intro x y eq; rw [← h x, ← h y, eq]

theorem collision_blocks_decoder {X : Type u} {P : Type v} {Y : Type w}
    (rep : X → P) (need : X → Y) {x y : X}
    (same : rep x = rep y) (different : need x ≠ need y) : ¬ Factors rep need :=
  Aleph.Obstruction.O_blocks_factors rep need ⟨same, different⟩

theorem obstruction_blocks_decoder {X P Y : Type} {T : Task X P Y}
    (obs : Obstruction T) : ¬ Factors T.rep T.need :=
  collision_blocks_decoder T.rep T.need obs.sameRep obs.diffNeed

def FibreRel {X : Type u} {P : Type v} (rep : X → P) (x y : X) : Prop :=
  rep x = rep y
abbrev FibreQuot {X : Type u} {P : Type v} (rep : X → P) := Quot (FibreRel rep)
def fibreMk {X : Type u} {P : Type v} (rep : X → P) (x : X) : FibreQuot rep :=
  Quot.mk (FibreRel rep) x

theorem quotient_decoder_iff {X : Type u} {P : Type v} {Y : Type w}
    (rep : X → P) (need : X → Y) :
    FibreConstant rep need ↔ Factors (fibreMk rep) need := by
  constructor
  · intro h
    exact ⟨Quot.lift need h, fun _ => rfl⟩
  · rintro ⟨d, hd⟩ x y hxy
    exact (hd x).symm.trans ((congrArg d (Quot.sound hxy)).trans (hd y))

-- A supplied section yields a total decoder on raw reports, without choice.
theorem decoder_iff_of_section {X : Type u} {P : Type v} {Y : Type w}
    (rep : X → P) (need : X → Y) (select : P → X)
    (rightInverse : ∀ p, rep (select p) = p) :
    FibreConstant rep need ↔ Factors rep need := by
  constructor
  · intro h; exact ⟨fun p => need (select p), fun x => h _ x (rightInverse _)⟩
  · rintro ⟨decode, h⟩; exact decodes_fibreConstant h

theorem changed_result_requires_changed_support
    {X : Type u} {P : Type v} {Y : Type w} {rep : X → P} {need : X → Y}
    (h : Factors rep need) {x y : X} (changed : need x ≠ need y) : rep x ≠ rep y := by
  intro same; exact collision_blocks_decoder rep need same changed h

-- Authorization controls: the receipt must carry the declared validity bit.
theorem constant_receipt_fails : ¬ Factors (fun _ : Bool => ()) id :=
  collision_blocks_decoder _ _ (x := false) (y := true) rfl Bool.noConfusion

theorem complete_receipt_succeeds : Decodes (id : Bool → Bool) id id := fun _ => rfl

end Anomalon.Reports

namespace Anomalon.Observations

def Collapsed {X Test : Type} (read : X → Test → Bool) (x y : X) : Prop :=
  ∀ test, read x test = read y test
def Obstructed {X Test : Type} (read : X → Test → Bool)
    (demand : X → X → Prop) (x y : X) : Prop := demand x y ∧ Collapsed read x y
def Quiescent {X Test : Type} (read : X → Test → Bool)
    (demand : X → X → Prop) : Prop := ∀ x y, ¬ Obstructed read demand x y

theorem collapsed_of_no_tests {X Test : Type} (read : X → Test → Bool)
    (noTests : ∀ _test : Test, False) (x y : X) : Collapsed read x y := by
  intro test; exact (noTests test).elim

theorem obstruction_iff_demand {X Test : Type} (read : X → Test → Bool)
    (demand : X → X → Prop) (x y : X) (h : Collapsed read x y) :
    Obstructed read demand x y ↔ demand x y := ⟨And.left, fun required => ⟨required, h⟩⟩

theorem no_demand_quiescent {X Test : Type} (read : X → Test → Bool) :
    Quiescent read (fun _ _ => False) := fun _ _ h => h.1

def emptyRead (_x : Bool) : Empty → Bool := Empty.elim
def markedRead (x : Bool) (_test : Unit) : Bool := x

theorem empty_observations_control :
    Quiescent emptyRead (fun _ _ => False) ∧
    Obstructed emptyRead (fun x y => x ≠ y) false true :=
  ⟨no_demand_quiescent emptyRead, Bool.noConfusion,
    collapsed_of_no_tests emptyRead (fun t => nomatch t) false true⟩

theorem one_observation_separates : ¬ Collapsed markedRead false true := by
  intro h; exact Bool.noConfusion (h ())

theorem strict_decrease_budget (remaining : Nat → Nat) :
    ∀ k, (∀ t, t < k → remaining (t + 1) < remaining t) →
      k + remaining k ≤ remaining 0 := by
  intro k
  induction k with
  | zero => intro _; omega
  | succ k ih =>
    intro decreases
    have previous := ih (fun t ht => decreases t (Nat.lt_trans ht (Nat.lt_succ_self k)))
    have last := decreases k (Nat.lt_succ_self k)
    omega

-- B may be N*(N-1)/2 only when that initial bound has separately been supplied.
theorem rounds_le_budget (remaining : Nat → Nat) (k B : Nat)
    (decreases : ∀ t, t < k → remaining (t + 1) < remaining t)
    (initial : remaining 0 ≤ B) : k ≤ B := by
  have h := strict_decrease_budget remaining k decreases; omega

end Anomalon.Observations

namespace Anomalon.FiniteReports

universe u v

def Proper {X : Type u} {R : Type v} (edge : X → X → Prop) (report : X → R) : Prop :=
  ∀ a b, edge a b → report a ≠ report b

-- The demanded edge selects its decoder; no single global Boolean decoder is asserted.
def Faithful {X : Type u} {R : Type v} (edge : X → X → Prop) (report : X → R) : Prop :=
  ∀ a b, edge a b → ∃ decode : R → Bool,
    decode (report a) = true ∧ decode (report b) = false

theorem faithful_iff_proper {X : Type u} {R : Type v} [DecidableEq R]
    (edge : X → X → Prop) (report : X → R) :
    Faithful edge report ↔ Proper edge report := by
  constructor
  · intro faithful a b hab equal
    obtain ⟨decode, ha, hb⟩ := faithful a b hab
    have impossible := congrArg decode equal
    rw [ha, hb] at impossible
    cases impossible
  · intro proper a b hab
    refine ⟨fun r => if r = report a then true else false, ?_, ?_⟩
    · simp
    · simp [Ne.symm (proper a b hab)]

-- This counts distinct available report labels, not alphabet glyphs or word lengths.
def MinimumReportWidth {X : Type u} (edge : X → X → Prop) (width : Nat) : Prop :=
  (∃ report : X → Fin width, Faithful edge report) ∧
    ∀ k (report : X → Fin k), Faithful edge report → width ≤ k

inductive Adj : Nat → Nat → Prop where
  | e01 : Adj 0 1 | e10 : Adj 1 0
  | e12 : Adj 1 2 | e21 : Adj 2 1
  | e23 : Adj 2 3 | e32 : Adj 3 2
  | e34 : Adj 3 4 | e43 : Adj 4 3
  | e40 : Adj 4 0 | e04 : Adj 0 4

def C5Edge (a b : Fin 5) : Prop := Adj a.val b.val

theorem C5Edge_symm {a b : Fin 5} (h : C5Edge a b) : C5Edge b a := by
  have symmetric : ∀ {i j}, Adj i j → Adj j i := by
    intro i j h
    cases h <;> constructor
  exact symmetric h

theorem C5Edge_irrefl (a : Fin 5) : ¬ C5Edge a a := by
  have irreflexive : ∀ i, ¬ Adj i i := by intro i h; cases h
  exact irreflexive a.val

private def colorNat : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | _ => 2

private theorem colorNat_bound (n : Nat) : colorNat n < 3 := by
  unfold colorNat
  split <;> decide

private theorem adjacent_color_ne {i j : Nat} (h : Adj i j) : colorNat i ≠ colorNat j := by
  cases h <;> decide

def color3 (a : Fin 5) : Fin 3 := ⟨colorNat a.val, colorNat_bound a.val⟩

theorem color3_explicit :
    (color3 0).val = 0 ∧ (color3 1).val = 1 ∧ (color3 2).val = 0 ∧
      (color3 3).val = 1 ∧ (color3 4).val = 2 := by decide

theorem color3_proper : Proper C5Edge color3 := by
  intro a b hab equal
  exact adjacent_color_ne hab (congrArg Fin.val equal)

theorem c5_width_lower_bound {k : Nat} (report : Fin 5 → Fin k)
    (proper : Proper C5Edge report) : 3 ≤ k := by
  have h01 := Fin.val_ne_of_ne (proper 0 1 Adj.e01)
  have h12 := Fin.val_ne_of_ne (proper 1 2 Adj.e12)
  have h23 := Fin.val_ne_of_ne (proper 2 3 Adj.e23)
  have h34 := Fin.val_ne_of_ne (proper 3 4 Adj.e34)
  have h40 := Fin.val_ne_of_ne (proper 4 0 Adj.e40)
  have b0 := (report 0).isLt
  have b1 := (report 1).isLt
  have b2 := (report 2).isLt
  have b3 := (report 3).isLt
  have b4 := (report 4).isLt
  omega

theorem c5_minimum_three : MinimumReportWidth C5Edge 3 := by
  refine ⟨⟨color3, (faithful_iff_proper C5Edge color3).2 color3_proper⟩, ?_⟩
  intro k report faithful
  exact c5_width_lower_bound report ((faithful_iff_proper C5Edge report).1 faithful)

def OneEdge {X : Type u} (a b x y : X) : Prop :=
  (x = a ∧ y = b) ∨ (x = b ∧ y = a)

def colorOne {X : Type u} [DecidableEq X] (a x : X) : Fin 2 :=
  if x = a then 0 else 1

theorem colorOne_proper {X : Type u} [DecidableEq X] (a b : X) (distinct : a ≠ b) :
    Proper (OneEdge a b) (colorOne a) := by
  rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
    simp [colorOne, Ne.symm distinct]

theorem single_edge_width_lower_bound {X : Type u} (a b : X) {k : Nat}
    (report : X → Fin k) (proper : Proper (OneEdge a b) report) : 2 ≤ k := by
  have different := Fin.val_ne_of_ne (proper a b (Or.inl ⟨rfl, rfl⟩))
  have ba := (report a).isLt
  have bb := (report b).isLt
  omega

theorem single_edge_minimum_two {X : Type u} [DecidableEq X]
    (a b : X) (distinct : a ≠ b) : MinimumReportWidth (OneEdge a b) 2 := by
  refine ⟨⟨colorOne a, (faithful_iff_proper _ _).2 (colorOne_proper a b distinct)⟩, ?_⟩
  intro k report faithful
  exact single_edge_width_lower_bound a b report ((faithful_iff_proper _ _).1 faithful)

-- New grammar control: one glyph, arbitrary finite lengths, and an admitted empty word.
-- The syntax and its length operation are supplied; no glyph-accounting law is inferred.
def unaryCode (n : Nat) : List Unit := List.replicate n ()

theorem unaryCode_injective {m n : Nat} (h : unaryCode m = unaryCode n) : m = n := by
  have lengths := congrArg List.length h
  simpa [unaryCode] using lengths

def unaryC5Report (a : Fin 5) : List Unit := unaryCode (color3 a).val

theorem c5_faithful_unary_words : Faithful C5Edge unaryC5Report := by
  apply (faithful_iff_proper _ _).2
  intro a b edge sameWord
  exact color3_proper a b edge (Fin.eq_of_val_eq (unaryCode_injective sameWord))

end Anomalon.FiniteReports

/-! ## Public theorem axiom census -/

#print axioms Anomalon.FiniteReports.C5Edge_irrefl
#print axioms Anomalon.FiniteReports.C5Edge_symm
#print axioms Anomalon.FiniteReports.c5_faithful_unary_words
#print axioms Anomalon.FiniteReports.c5_minimum_three
#print axioms Anomalon.FiniteReports.c5_width_lower_bound
#print axioms Anomalon.FiniteReports.color3_explicit
#print axioms Anomalon.FiniteReports.color3_proper
#print axioms Anomalon.FiniteReports.colorOne_proper
#print axioms Anomalon.FiniteReports.faithful_iff_proper
#print axioms Anomalon.FiniteReports.single_edge_minimum_two
#print axioms Anomalon.FiniteReports.single_edge_width_lower_bound
#print axioms Anomalon.FiniteReports.unaryCode_injective
#print axioms Anomalon.Observations.collapsed_of_no_tests
#print axioms Anomalon.Observations.empty_observations_control
#print axioms Anomalon.Observations.no_demand_quiescent
#print axioms Anomalon.Observations.obstruction_iff_demand
#print axioms Anomalon.Observations.one_observation_separates
#print axioms Anomalon.Observations.rounds_le_budget
#print axioms Anomalon.Observations.strict_decrease_budget
#print axioms Anomalon.Reports.changed_result_requires_changed_support
#print axioms Anomalon.Reports.collision_blocks_decoder
#print axioms Anomalon.Reports.complete_receipt_succeeds
#print axioms Anomalon.Reports.constant_receipt_fails
#print axioms Anomalon.Reports.decoder_iff_of_section
#print axioms Anomalon.Reports.decodes_fibreConstant
#print axioms Anomalon.Reports.obstruction_blocks_decoder
#print axioms Anomalon.Reports.quotient_decoder_iff
