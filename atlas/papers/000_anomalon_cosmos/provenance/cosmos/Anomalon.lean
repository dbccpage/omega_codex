/-
Anomalon: consolidated mathematical core. Lean 4.33.0; Init only.
Order: difference → report factorization → demanded distinctions → report minima
→ stage contracts → scoped S(n) → finite controls → quadratic/modular readouts
→ adaptive interaction → exact finite-exhaustion criterion.

Domain laws are hypotheses or structure fields; no custom axioms are postulated.
Later models supply additional structure; they are not all derived from Difference.
Sources: cosmos.lean; GenesisExamples.lean and GenesisExamples(1).lean (equivalent);
AuthorizationCore.lean; QuotientReport.lean; ReportMinimum.lean; GlyphCapacity.lean;
OmegaCodexSheet.lean; OpenTerms(1).lean. GENESIS_MATH.md/cosmos.md supply context.
Duplicates, audit commands, prompt history, and isolated numerical bookkeeping
are omitted. New generalizations are local proofs; no historical import is needed.
Scope: the schedule laws admit multiple S(n). No derivation of genesis, global
MSS-N index, or physical assumptions implying BitClause is included here.
-/
import Init
set_option autoImplicit false

/- 1. ANA-000: supplied difference, zero test, and local separation laws. -/
namespace Anomalon.Ground
universe u v w

abbrev Difference (X : Type u) (R : Type v) := X → X → R
abbrev ZeroRelation (R : Type v) := R → Prop
def Sameness {X : Type u} {R : Type v}
    (D : Difference X R) (Z : ZeroRelation R) (x y : X) : Prop := Z (D x y)
def NoSameness {X : Type u} {R : Type v}
    (D : Difference X R) (Z : ZeroRelation R) (x y : X) : Prop := ¬ Sameness D Z x y
def DiagonalZero {X : Type u} {R : Type v}
    (D : Difference X R) (Z : ZeroRelation R) : Prop := ∀ x, Sameness D Z x x

-- Laws are hypotheses; no domain-specific axiom is postulated.
theorem ne_of_noSameness {X : Type u} {R : Type v}
    {D : Difference X R} {Z : ZeroRelation R} {x y : X}
    (diag : Sameness D Z x x) (off : NoSameness D Z x y) : x ≠ y := by
  intro h; subst y; exact off diag

theorem diagonal_law_is_needed :
    let D : Difference Unit Unit := fun _ _ => ()
    let Z : ZeroRelation Unit := fun _ => False
    NoSameness D Z () () ∧ (() : Unit) = () := ⟨id, rfl⟩

theorem ne_of_local_refusal {X : Type u} {r : X → X → Prop} {a b : X}
    (edge : r a b) (refuse : ¬ r a a) : a ≠ b := by
  intro h; subst b; exact refuse edge

theorem bare_relation_and_host_inequality_are_distinct :
    (∃ r : Unit → Unit → Prop, r () ()) ∧
    (∃ r : Bool → Bool → Prop, false ≠ true ∧ ¬ r false true) :=
  ⟨⟨fun _ _ => True, trivial⟩, ⟨fun _ _ => False, Bool.noConfusion, id⟩⟩

theorem transport_separates {X : Type u} {Y : Type v} {r : X → X → Prop}
    (f : X → Y) (s : Y → Y → Prop) (refuse : ∀ y, ¬ s y y)
    (preserve : ∀ x y, r x y → s (f x) (f y)) {a b : X} (edge : r a b) :
    f a ≠ f b := ne_of_local_refusal (preserve a b edge) (refuse (f a))

theorem no_common_match {X : Type u} {r : X → X → Prop}
    (symm : ∀ {a b}, r a b → r b a)
    (trans : ∀ {a b c}, r a b → r b c → r a c)
    {a b : X} (apart : ¬ r a b) : ¬ ∃ x, r x a ∧ r x b := by
  rintro ⟨x, ha, hb⟩; exact apart (trans (symm ha) hb)

theorem no_exact_labels_of_nontransitive {X : Type u} {L : Type v}
    (r : X → X → Prop) {a b c : X}
    (ab : r a b) (bc : r b c) (ac : ¬ r a c) :
    ¬ ∃ q : X → L, ∀ x y, q x = q y ↔ r x y := by
  rintro ⟨q, exactLabels⟩
  exact ac ((exactLabels a c).mp
    (((exactLabels a b).mpr ab).trans ((exactLabels b c).mpr bc)))

def path (x y : Fin 3) : Prop := x.val ≤ y.val + 1 ∧ y.val ≤ x.val + 1

theorem path_refl_symm :
    (∀ x : Fin 3, path x x) ∧ (∀ x y : Fin 3, path x y → path y x) :=
  ⟨fun _ => ⟨Nat.le_succ _, Nat.le_succ _⟩, fun _ _ h => h.symm⟩

theorem path_has_no_exact_labels (L : Type u) :
    ¬ ∃ q : Fin 3 → L, ∀ x y, q x = q y ↔ path x y :=
  no_exact_labels_of_nontransitive path (a := 0) (b := 1) (c := 2)
    (by unfold path; decide) (by unfold path; decide) (by unfold path; decide)

end Anomalon.Ground

/- 2. One report factorization shared by authorization, stages, and readouts. -/
namespace Anomalon.Reports
universe u v w

def FibreConstant {X : Type u} {P : Type v} {Y : Type w}
    (rep : X → P) (need : X → Y) : Prop :=
  ∀ x y, rep x = rep y → need x = need y

def Decodes {X : Type u} {P : Type v} {Y : Type w}
    (rep : X → P) (need : X → Y) (decode : P → Y) : Prop :=
  ∀ x, decode (rep x) = need x

def Factors {X : Type u} {P : Type v} {Y : Type w}
    (rep : X → P) (need : X → Y) : Prop := ∃ decode, Decodes rep need decode

structure Task (X P Y : Type) where
  rep : X → P
  need : X → Y

structure Obstruction {X P Y : Type} (T : Task X P Y) where
  x : X
  y : X
  sameRep : T.rep x = T.rep y
  diffNeed : T.need x ≠ T.need y

theorem decodes_fibreConstant {X : Type u} {P : Type v} {Y : Type w}
    {rep : X → P} {need : X → Y} {decode : P → Y}
    (h : Decodes rep need decode) : FibreConstant rep need := by
  intro x y eq; rw [← h x, ← h y, eq]

theorem collision_blocks_decoder {X : Type u} {P : Type v} {Y : Type w}
    (rep : X → P) (need : X → Y) {x y : X}
    (same : rep x = rep y) (different : need x ≠ need y) : ¬ Factors rep need := by
  rintro ⟨decode, h⟩; exact different (decodes_fibreConstant h x y same)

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
    exact ⟨Quot.lift need (fun x y eq => h x y eq), fun _ => rfl⟩
  · rintro ⟨decode, h⟩ x y eq
    exact (h x).symm.trans ((congrArg decode (Quot.sound eq)).trans (h y))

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

/- 3. Observational collapse, demanded distinctions, and supplied progress budgets. -/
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

/- 4. Exact finite report minima and a supplied unary-word encoding. -/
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

/- 5. ANA-001: stage extensions, obstruction resolution, and least costs. -/
namespace Anomalon.Stages

-- These are declared host-model contracts; they do not generate stages from <>.
structure Stage (X : Type) where
  glyphCount : Nat
  Expr : Type
  rep : X → Expr

structure LawfulLift {X : Type} (S S' : Stage X) where
  addedGlyphs : Nat
  countLaw : S'.glyphCount = S.glyphCount + addedGlyphs
  glyphEmbed : Fin S.glyphCount → Fin S'.glyphCount
  glyphEmbed_inj : ∀ x y, glyphEmbed x = glyphEmbed y → x = y
  embed : S.Expr → S'.Expr
  retract : S'.Expr → Option S.Expr
  retract_iff : ∀ e' e, retract e' = some e ↔ embed e = e'
  zeroCost_surj : addedGlyphs = 0 → ∀ e', ∃ e, embed e = e'
  forget : S'.Expr → S.Expr
  forget_rep : ∀ x, forget (S'.rep x) = S.rep x

theorem LawfulLift.sectionLaw {X : Type} {S S' : Stage X}
    (l : LawfulLift S S') (e : S.Expr) : l.retract (l.embed e) = some e :=
  (l.retract_iff (l.embed e) e).mpr rfl

theorem LawfulLift.embed_inj {X : Type} {S S' : Stage X}
    (l : LawfulLift S S') {a b : S.Expr} (h : l.embed a = l.embed b) : a = b := by
  have ha := l.sectionLaw a
  have hb := l.sectionLaw b
  rw [h, hb] at ha
  exact (Option.some.inj ha).symm

theorem LawfulLift.retract_off_image_none {X : Type} {S S' : Stage X}
    (l : LawfulLift S S') (e' : S'.Expr) (hOut : ∀ e, l.embed e ≠ e') :
    l.retract e' = none := by
  cases h : l.retract e' with
  | none => rfl
  | some e => exact absurd ((l.retract_iff e' e).mp h) (hOut e)

theorem LawfulLift.preservesPrior {X : Type} {S S' : Stage X}
    (l : LawfulLift S S') (x y : X) (hSep : S.rep x ≠ S.rep y) :
    S'.rep x ≠ S'.rep y := by
  intro hEq
  apply hSep
  rw [← l.forget_rep x, ← l.forget_rep y, hEq]

theorem LawfulLift.zeroCost_subsingleton {X : Type} {S S' : Stage X}
    (l : LawfulLift S S') (hz : l.addedGlyphs = 0)
    (h : ∀ a b : S.Expr, a = b) (a b : S'.Expr) : a = b := by
  obtain ⟨x, rfl⟩ := l.zeroCost_surj hz a
  obtain ⟨y, rfl⟩ := l.zeroCost_surj hz b
  exact congrArg l.embed (h x y)

theorem no_zeroCost_lift_unit_to_bool {X : Type} (S S' : Stage X)
    (hS : S.Expr = Unit) (hS' : S'.Expr = Bool) :
    ¬ ∃ l : LawfulLift S S', l.addedGlyphs = 0 := by
  rintro ⟨l, hz⟩
  have hSub : ∀ a b : S.Expr, a = b := by
    rw [hS]
    exact fun a b => Subsingleton.elim a b
  have hEq := l.zeroCost_subsingleton hz hSub
  rw [hS'] at hEq
  exact Bool.noConfusion (hEq true false)

theorem sum_inl_not_surjective {E Y : Type} (e : E) (y : Y) :
    ¬ ∀ z : E ⊕ (E × Y), ∃ a : E, Sum.inl a = z := by
  intro h
  obtain ⟨_, he⟩ := h (Sum.inr (e, y))
  cases he

def Resolves {X Y : Type} (need : X → Y) (S : Stage X) : Prop :=
  Reports.FibreConstant S.rep need

-- Zero added glyphs need not mean zero new report information.
theorem zeroCost_can_gain_report_information :
    let S : Stage Bool := { glyphCount := 2, Expr := Bool, rep := fun _ => false }
    let S' : Stage Bool := { glyphCount := 2, Expr := Bool, rep := id }
    ∃ l : LawfulLift S S', l.addedGlyphs = 0 ∧ Resolves id S' ∧ ¬ Resolves id S := by
  refine ⟨{
    addedGlyphs := 0, countLaw := rfl, glyphEmbed := id
    glyphEmbed_inj := fun _ _ h => h, embed := id, retract := some
    retract_iff := fun _ _ => by
      constructor
      · intro h; exact (Option.some.inj h).symm
      · intro h; exact congrArg some h.symm
    zeroCost_surj := fun _ b => ⟨b, rfl⟩
    forget := fun _ => false, forget_rep := fun _ => rfl
  }, rfl, fun _ _ h => h, ?_⟩
  intro h
  exact Bool.noConfusion (h false true rfl)

theorem repCompat_blocks_obstruction_resolution {X Y : Type}
    {S S' : Stage X} {need : X → Y} (l : LawfulLift S S')
    (hCompat : ∀ x, S'.rep x = l.embed (S.rep x))
    (obs : Reports.Obstruction (⟨S.rep, need⟩ : Reports.Task X S.Expr Y)) :
    ¬ Resolves need S' := by
  intro hRes
  apply obs.diffNeed
  apply hRes obs.x obs.y
  rw [hCompat obs.x, hCompat obs.y]
  exact congrArg l.embed obs.sameRep

structure ExtensionClass (X Y : Type) (S : Stage X) (_need : X → Y) where
  Admissible : (S' : Stage X) → LawfulLift S S' → Prop

def ExtensionClass.CostLowerBound {X Y : Type} {S : Stage X} {need : X → Y}
    (C : ExtensionClass X Y S need) (k : Nat) : Prop :=
  ∀ (T : Stage X) (l : LawfulLift S T),
    C.Admissible T l → Resolves need T → k ≤ l.addedGlyphs

-- Constructors require their evidence; no existence or selection procedure is asserted.
inductive EvolutionStep {X Y : Type} (S : Stage X) (need : X → Y)
    (C : ExtensionClass X Y S need) where
  | eliminate (T : Stage X) (lift : LawfulLift S T)
      (zeroCost : lift.addedGlyphs = 0) (admitted : C.Admissible T lift)
      (resolved : Resolves need T)
  | minimalLift (k : Nat) (kPos : 0 < k) (T : Stage X) (lift : LawfulLift S T)
      (exactCost : lift.addedGlyphs = k) (admitted : C.Admissible T lift)
      (resolved : Resolves need T) (minimal : C.CostLowerBound k)
  | stuck (noRes : ∀ (T : Stage X) (lift : LawfulLift S T),
      C.Admissible T lift → ¬ Resolves need T)

theorem positive_lower_bound_excludes_zero {X Y : Type}
    {S : Stage X} {need : X → Y} {C : ExtensionClass X Y S need}
    {k : Nat} (hk : 0 < k) (hmin : C.CostLowerBound k)
    (T : Stage X) (l : LawfulLift S T) (ha : C.Admissible T l)
    (hr : Resolves need T) : l.addedGlyphs ≠ 0 := by
  intro hz
  exact Nat.not_le_of_gt hk (hz ▸ hmin T l ha hr)

theorem minimum_cost_unique {X Y : Type}
    {S : Stage X} {need : X → Y} {C : ExtensionClass X Y S need} {k₁ k₂ : Nat}
    {T₁ T₂ : Stage X} {l₁ : LawfulLift S T₁} {l₂ : LawfulLift S T₂}
    (hc₁ : l₁.addedGlyphs = k₁) (ha₁ : C.Admissible T₁ l₁) (hr₁ : Resolves need T₁)
    (hm₁ : C.CostLowerBound k₁)
    (hc₂ : l₂.addedGlyphs = k₂) (ha₂ : C.Admissible T₂ l₂) (hr₂ : Resolves need T₂)
    (hm₂ : C.CostLowerBound k₂) : k₁ = k₂ := by
  exact Nat.le_antisymm (hc₂ ▸ hm₁ T₂ l₂ ha₂ hr₂) (hc₁ ▸ hm₂ T₁ l₁ ha₁ hr₁)

-- Capacity constrains all expressions, not just the image of rep.
def HasCapacity {X : Type} (cap : Nat → Nat) (S : Stage X) : Prop :=
  ∃ code : S.Expr → Fin (cap S.glyphCount), ∀ a b, code a = code b → a = b

theorem capacity_one_forces_subsingleton {X : Type} (S : Stage X)
    (hCount : S.glyphCount = 1) (hCap : HasCapacity id S)
    (a b : S.Expr) : a = b := by
  obtain ⟨code, hInj⟩ := hCap
  apply hInj a b
  apply Fin.ext
  have ha : (code a).val < S.glyphCount := (code a).isLt
  have hb : (code b).val < S.glyphCount := (code b).isLt
  have ha₁ : (code a).val < 1 := hCount ▸ ha
  have hb₁ : (code b).val < 1 := hCount ▸ hb
  have ha₀ := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ha₁)
  have hb₀ := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hb₁)
  exact ha₀.trans hb₀.symm

theorem two_expressions_exceed_capacity_one :
    ¬ HasCapacity id ({ glyphCount := 1, Expr := Fin 2, rep := id } : Stage (Fin 2)) := by
  intro h
  have he := capacity_one_forces_subsingleton _ rfl h ⟨0, by decide⟩ ⟨1, by decide⟩
  exact Nat.zero_ne_one (congrArg Fin.val he)

def listRep (m : Nat) : Fin m → List (Fin 1) :=
  fun i => List.replicate i.val ⟨0, by decide⟩

theorem listRep_injective (m : Nat) (x y : Fin m) (h : listRep m x = listRep m y) :
    x = y := by
  apply Fin.ext
  have hl := congrArg List.length h
  unfold listRep at hl
  rw [List.length_replicate, List.length_replicate] at hl
  exact hl

theorem one_glyph_words_exceed_identity_capacity (m : Nat) :
    let S : Stage (Fin m) := { glyphCount := 1, Expr := List (Fin 1), rep := listRep m }
    (∀ x y, S.rep x = S.rep y → x = y) ∧ ¬ HasCapacity id S := by
  refine ⟨listRep_injective m, ?_⟩
  intro h
  have he := capacity_one_forces_subsingleton
    { glyphCount := 1, Expr := List (Fin 1), rep := listRep m } rfl h [] [⟨0, by decide⟩]
  cases he

end Anomalon.Stages

/- 6. A scoped S(n) schedule; independent of the stage-extension contracts. -/
namespace Anomalon.SubsetSchedule

def pow2 : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * pow2 n

theorem pow2_ge_succ (n : Nat) : n + 1 ≤ pow2 n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ k ih => have h : pow2 (k + 1) = 2 * pow2 k := rfl; omega

def stockBacklog (s : Nat) : Nat := pow2 s - s

theorem stockBacklog_positive (s : Nat) : 1 ≤ stockBacklog s := by
  have h := pow2_ge_succ s
  unfold stockBacklog
  omega

theorem stockBacklog_mono (a b : Nat) (h : a ≤ b) :
    stockBacklog a ≤ stockBacklog b := by
  induction b with
  | zero =>
      have he : a = 0 := by omega
      subst a
      exact Nat.le_refl _
  | succ k ih =>
      by_cases hk : a ≤ k
      · have h1 := ih hk
        have h2 := pow2_ge_succ k
        have h3 : pow2 (k + 1) = 2 * pow2 k := rfl
        unfold stockBacklog at *
        omega
      · have he : a = k + 1 := by omega
        subst a
        exact Nat.le_refl _

-- Supplied arithmetic model: lift_cap bounds total next stock, not its increment.
structure UniverseModel where
  S : Nat → Nat
  ground : S 0 = 0
  lift_min : ∀ n, S n + 1 ≤ S (n + 1)
  lift_cap : ∀ n, S (n + 1) ≤ pow2 (S n)

def frugal : UniverseModel where
  S := id
  ground := rfl
  lift_min := fun _ => Nat.le_refl _
  lift_cap := pow2_ge_succ

def backlog (u : UniverseModel) (n : Nat) : Nat := stockBacklog (u.S n)

theorem S_one_forced (u : UniverseModel) : u.S 1 = 1 := by
  have hg := u.ground
  have h1 : u.S 0 + 1 ≤ u.S 1 := u.lift_min 0
  have h2 : u.S 1 ≤ pow2 (u.S 0) := u.lift_cap 0
  have hp : pow2 (u.S 0) = 1 := by rw [u.ground]; rfl
  omega

theorem S_two_forced (u : UniverseModel) : u.S 2 = 2 := by
  have hs := S_one_forced u
  have h1 : u.S 1 + 1 ≤ u.S 2 := u.lift_min 1
  have h2 : u.S 2 ≤ pow2 (u.S 1) := u.lift_cap 1
  have hp : pow2 (u.S 1) = 2 := by rw [hs]; rfl
  omega

theorem S_three_range (u : UniverseModel) : u.S 3 = 3 ∨ u.S 3 = 4 := by
  have hs := S_two_forced u
  have h1 : u.S 2 + 1 ≤ u.S 3 := u.lift_min 2
  have h2 : u.S 3 ≤ pow2 (u.S 2) := u.lift_cap 2
  have hp : pow2 (u.S 2) = 4 := by rw [hs]; rfl
  omega

theorem S_ge_id (u : UniverseModel) (n : Nat) : n ≤ u.S n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ k ih => have h := u.lift_min k; omega

theorem backlog_min_frugal (u : UniverseModel) (n : Nat) :
    backlog frugal n ≤ backlog u n := stockBacklog_mono n (u.S n) (S_ge_id u n)

theorem backlog_positive (u : UniverseModel) (n : Nat) : 1 ≤ backlog u n :=
  stockBacklog_positive (u.S n)

def greedyS : Nat → Nat
  | 0 => 0
  | n + 1 => pow2 (greedyS n)

def greedy : UniverseModel where
  S := greedyS
  ground := rfl
  lift_min := fun n => pow2_ge_succ (greedyS n)
  lift_cap := fun _ => Nat.le_refl _

theorem model_does_not_determine_third_stock : frugal.S 3 ≠ greedy.S 3 := by decide

-- A finite list of words misses a longer word over an already supplied letter.
private def maxLength {α : Type} (f : Nat → List α) : Nat → Nat
  | 0 => 0
  | n + 1 => max (maxLength f n) (f n).length

private theorem maxLength_ge {α : Type} (f : Nat → List α) :
    ∀ n i, i < n → (f i).length ≤ maxLength f n := by
  intro n
  induction n with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ k ih =>
      intro i hi
      have he : maxLength f (k + 1) = max (maxLength f k) (f k).length := rfl
      by_cases h : i < k
      · have hb := ih i h; omega
      · have heq : i = k := by omega
        subst i
        omega

private def extend {α : Type} {m : Nat} (f : Fin m → List α) : Nat → List α :=
  fun i => if h : i < m then f ⟨i, h⟩ else []

theorem finite_words_not_exhaustive {α : Type} (letter : α) (m : Nat)
    (f : Fin m → List α) : ∃ w : List α, ∀ i : Fin m, f i ≠ w := by
  refine ⟨List.replicate (maxLength (extend f) m + 1) letter, ?_⟩
  intro i heq
  have h0 : extend f i.val = f i := by unfold extend; rw [dif_pos i.isLt]
  have h1 : (extend f i.val).length = maxLength (extend f) m + 1 := by
    rw [h0, heq, List.length_replicate]
  have h2 := maxLength_ge (extend f) m i.val i.isLt
  omega

-- This weaker section law has no off-image condition.
structure WeakLift (a b : Nat) where
  embed : Fin a → Fin b
  embedInj : ∀ x y, embed x = embed y → x = y
  retract : Fin b → Option (Fin a)
  retract_embed : ∀ e, retract (embed e) = some e

theorem weak_section_allows_off_image_value :
    ∃ l : WeakLift 1 2, (∀ e : Fin 1, l.embed e ≠ ⟨1, by decide⟩) ∧
      l.retract ⟨1, by decide⟩ = some ⟨0, by decide⟩ := by
  refine ⟨{
    embed := fun _ => ⟨0, by decide⟩
    embedInj := fun x y _ => Subsingleton.elim x y
    retract := fun _ => some ⟨0, by decide⟩
    retract_embed := fun e => congrArg some (Subsingleton.elim _ e)
  }, ?_, rfl⟩
  intro e h
  exact Nat.zero_ne_one (congrArg Fin.val h)

end Anomalon.SubsetSchedule

/- 7. Finite controls: symmetry, supplied boundaries, and declared costs. -/
namespace Anomalon.Symmetry

def Directed (x y : Bool) : Prop := x = false ∧ y = true
def Apart (x y : Bool) : Prop := x ≠ y
def Collapses {Y : Type} (r : Bool → Bool → Prop) (q : Bool → Y) : Prop :=
  ∃ x y, r x y ∧ q x = q y

theorem directed_collapse_iff {Y : Type} (q : Bool → Y) :
    Collapses Directed q ↔ q false = q true := by
  constructor
  · rintro ⟨x, y, ⟨rfl, rfl⟩, h⟩; exact h
  · intro h; exact ⟨false, true, ⟨rfl, rfl⟩, h⟩

theorem apart_collapse_iff {Y : Type} (q : Bool → Y) :
    Collapses Apart q ↔ q false = q true := by
  constructor
  · rintro ⟨x, y, ne, eq⟩
    cases x <;> cases y
    · exact False.elim (ne rfl)
    · exact eq
    · exact eq.symm
    · exact False.elim (ne rfl)
  · intro h; exact ⟨false, true, Bool.noConfusion, h⟩

theorem same_collapse_test {Y : Type} (q : Bool → Y) :
    Collapses Directed q ↔ Collapses Apart q :=
  (directed_collapse_iff q).trans (apart_collapse_iff q).symm

theorem directed_preserving_rigid (f : Bool → Bool)
    (preserve : ∀ x y, Directed x y → Directed (f x) (f y)) : ∀ x, f x = x := by
  have h := preserve false true ⟨rfl, rfl⟩
  intro x; cases x
  · exact h.1
  · exact h.2

theorem swap_control :
    (∀ x y : Bool, Apart x y ↔ Apart (!x) (!y)) ∧
    ¬ (∀ x y : Bool, Directed x y ↔ Directed (!x) (!y)) ∧
    ¬ (∃ x : Bool, !x = x) := by unfold Apart Directed; decide

theorem invariant_cannot_separate {Y : Type} (f : Bool → Y)
    (invariant : ∀ x, f (!x) = f x) : f false = f true := (invariant false).symm

theorem equivariant_can_separate :
    (∀ x : Bool, (id (!x) : Bool) = !(id x)) ∧ id false ≠ id true :=
  ⟨fun _ => rfl, Bool.noConfusion⟩

end Anomalon.Symmetry

namespace Anomalon.FiniteGeometry

-- Each edge uses its own coloring; agreement on shared vertices is not assumed.
theorem edgewise_colorings_need_not_combine :
    (∃ c : Fin 3 → Bool, c 0 ≠ c 1) ∧
    (∃ c : Fin 3 → Bool, c 1 ≠ c 2) ∧
    (∃ c : Fin 3 → Bool, c 2 ≠ c 0) ∧
    ¬ ∃ c : Fin 3 → Bool, c 0 ≠ c 1 ∧ c 1 ≠ c 2 ∧ c 2 ≠ c 0 := by
  refine ⟨⟨fun i => decide (i.val = 1), by decide⟩,
    ⟨fun i => decide (i.val = 2), by decide⟩,
    ⟨fun i => decide (i.val = 0), by decide⟩, ?_⟩
  rintro ⟨c, h01, h12, h20⟩
  cases h0 : c 0 <;> cases h1 : c 1 <;> cases h2 : c 2 <;>
    simp [h0, h1, h2] at h01 h12 h20

structure Triangle where
  e01 : Bool
  e02 : Bool
  e12 : Bool
  face : Bool

def complete (t : Triangle) : Prop := t.e01 = true ∧ t.e02 = true ∧ t.e12 = true
def hollow : Triangle := ⟨true, true, true, false⟩
def filled : Triangle := ⟨true, true, true, true⟩

theorem boundary_does_not_determine_filling :
    (hollow.e01, hollow.e02, hollow.e12) = (filled.e01, filled.e02, filled.e12) ∧
    hollow.face ≠ filled.face ∧ ¬ (∀ t : Triangle, complete t → t.face = true) := by
  refine ⟨rfl, by decide, ?_⟩
  intro h; exact Bool.noConfusion (h hollow ⟨rfl, rfl, rfl⟩)

-- These boundary maps and integer coefficients are supplied structure.
abbrev Chain := Int × Int × Int
def d1 (e : Chain) : Chain := (-(e.1 + e.2.1), e.1 - e.2.2, e.2.1 + e.2.2)
def d2 (t : Int) : Chain := (t, -t, t)

theorem boundary_squared_zero (t : Int) : d1 (d2 t) = (0, 0, 0) := by
  simp [d1, d2]; constructor <;> omega

theorem covering_bound (N : Nat) (width eps L : Int)
    (cell : width ≤ 2 * eps) (cover : L ≤ (N : Int) * width) :
    L ≤ (N : Int) * (2 * eps) :=
  Int.le_trans cover (Int.mul_le_mul_of_nonneg_left cell (Int.natCast_nonneg N))

abbrev Address := List Bool
def down (a : Address) (side : Bool) : Address := a ++ [side]
def parent : Address → Option Address
  | [] => none
  | a@(_ :: _) => some a.dropLast

theorem address_control :
    down [false] true = [false, true] ∧
    parent [false, true] = some [false] ∧ parent [] = none := by decide

end Anomalon.FiniteGeometry

namespace Anomalon.EdgeReplay

abbrev Edge := Bool × Bool
def rename (a : Edge) : Edge := (!a.1, !a.2)
def edge : Edge := (false, true)
def reverse : Edge := (true, false)
-- Counts occurrences; appending a duplicate also costs one.
def cost (edges : List Edge) : Nat := 2 + edges.length

theorem replay_control :
    rename edge = reverse ∧ reverse ∉ [edge] ∧ rename (rename edge) = edge ∧
    cost [edge] = 3 ∧ cost [edge, reverse] = 4 ∧
    cost [edge] = cost [rename edge] ∧ edge ≠ rename edge := by
  unfold rename edge reverse cost; decide

theorem append_commutes (edges : List Edge) (a : Edge) :
    (edges ++ [a]).map rename = edges.map rename ++ [rename a] := by simp

theorem append_cost (edges : List Edge) (a : Edge) :
    cost (edges ++ [a]) = cost edges + 1 := by simp [cost, Nat.add_assoc]

theorem rename_preserves_cost (edges : List Edge) :
    cost (edges.map rename) = cost edges := by simp [cost]

end Anomalon.EdgeReplay

/- 8a. Conditional bit bound and formal quadratic readouts. -/
namespace Anomalon.Quadratic

private theorem mul_expand (x y z w : Int) :
    (x + y) * (z + w) = x * z + x * w + y * z + y * w := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  omega

private theorem mul_sub_expand (x y z w : Int) :
    (x - y) * (z - w) = x * z - x * w - y * z + y * w := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.mul_add,
    Int.mul_neg, Int.neg_mul, Int.mul_neg, Int.neg_mul, Int.neg_neg]
  omega

private theorem sq_expand (x y : Int) :
    (x + y) * (x + y) = x * x + x * y + y * x + y * y :=
  mul_expand x y x y

private theorem sq_sub_expand (x y : Int) :
    (x - y) * (x - y) = x * x - x * y - y * x + y * y :=
  mul_sub_expand x y x y

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  if h : 0 ≤ x then
    exact Int.mul_nonneg h h
  else
    have hn : 0 ≤ -x := by omega
    have hp : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hp
    exact hp

theorem sq_sum_le_twice (a b : Int) :
    (a + b) * (a + b) ≤ 2 * (a * a + b * b) := by
  have h := int_sq_nonneg (a - b)
  rw [sq_sub_expand] at h
  rw [sq_expand]
  omega

def BitClause (e00 e01 e10 e11 : Int) : Prop :=
  (e00 + e10) * (e00 + e10) + (e01 - e11) * (e01 - e11) ≤ 4

instance (e00 e01 e10 e11 : Int) : Decidable (BitClause e00 e01 e10 e11) :=
  inferInstanceAs (Decidable ((e00 + e10) * (e00 + e10) + (e01 - e11) * (e01 - e11) ≤ 4))

theorem chsh_sq_le_eight_of_bitClause (e00 e01 e10 e11 : Int)
    (h : BitClause e00 e01 e10 e11) :
    (e00 + e01 + e10 - e11) * (e00 + e01 + e10 - e11) ≤ 8 := by
  have hs := sq_sum_le_twice (e00 + e10) (e01 - e11)
  have heq : e00 + e01 + e10 - e11 = (e00 + e10) + (e01 - e11) := by omega
  rw [heq]
  unfold BitClause at h
  omega

theorem counting_table_violates_bitClause : ¬ BitClause 1 1 1 (-1) := by decide

theorem all_agree_table_meets_bitClause : BitClause 1 1 1 1 := by decide

theorem counting_table_capacity_eight :
    ((1 + 1) * (1 + 1) + (1 - (-1)) * (1 - (-1)) : Int) = 8 ∧
      (1 + 1 + 1 - (-1) : Int) = 4 := by
  decide

-- Formal integer pairs; the displayed positivity predicate supplies the comparison.
structure Rt2 where
  a : Int
  b : Int
  deriving DecidableEq, Repr

def sqrt2 : Rt2 := ⟨0, 1⟩

def rt2add (x y : Rt2) : Rt2 := ⟨x.a + y.a, x.b + y.b⟩

def rt2sub (x y : Rt2) : Rt2 := ⟨x.a - y.a, x.b - y.b⟩

def rt2mul (x y : Rt2) : Rt2 := ⟨x.a * y.a + 2 * (x.b * y.b), x.a * y.b + x.b * y.a⟩

def rt2conj (x : Rt2) : Rt2 := ⟨x.a, - x.b⟩

def rt2double (x : Rt2) : Rt2 := ⟨2 * x.a, 2 * x.b⟩

def rt2pos (x : Rt2) : Prop :=
  (0 < x.a ∧ (0 ≤ x.b ∨ 2 * (x.b * x.b) < x.a * x.a)) ∨
  (0 < x.b ∧ (0 ≤ x.a ∨ x.a * x.a < 2 * (x.b * x.b)))

instance (x : Rt2) : Decidable (rt2pos x) :=
  inferInstanceAs (Decidable ((0 < x.a ∧ (0 ≤ x.b ∨ 2 * (x.b * x.b) < x.a * x.a)) ∨
    (0 < x.b ∧ (0 ≤ x.a ∨ x.a * x.a < 2 * (x.b * x.b)))))

def rt2lt (x y : Rt2) : Prop := rt2pos (rt2sub y x)

instance (x y : Rt2) : Decidable (rt2lt x y) :=
  inferInstanceAs (Decidable (rt2pos (rt2sub y x)))

theorem sqrt2_squares_to_two : rt2mul sqrt2 sqrt2 = ⟨2, 0⟩ := by decide

theorem conj_involutive (x : Rt2) : rt2conj (rt2conj x) = x := by
  cases x
  simp only [rt2conj, Int.neg_neg]

theorem sqrt2_times (x : Rt2) : rt2mul sqrt2 x = ⟨2 * x.b, x.a⟩ := by
  cases x with
  | mk p q =>
    simp only [rt2mul, sqrt2, Rt2.mk.injEq]
    constructor <;> omega

theorem rt2double_add (x y : Rt2) :
    rt2add (rt2double x) (rt2double y) = rt2double (rt2add x y) := by
  cases x
  cases y
  simp only [rt2add, rt2double, Rt2.mk.injEq]
  constructor <;> omega

def gQuad (x : Rt2) : Rt2 := rt2mul x x

def gConj (x : Rt2) : Rt2 := rt2mul (rt2conj x) (rt2conj x)

def gMid2 (x : Rt2) : Rt2 := rt2add (gQuad x) (gConj x)

def cmpPlus (x y : Rt2) : Rt2 := rt2mul sqrt2 (rt2add x y)

def cmpMinus (x y : Rt2) : Rt2 := rt2mul sqrt2 (rt2sub x y)

theorem cross_identity (x y z w : Int) :
    (x + y) * (z + w) + (x - y) * (z - w) = 2 * (x * z + y * w) := by
  rw [mul_expand, mul_sub_expand]
  omega

theorem polarization_identity (p q : Int) :
    (p + q) * (p + q) - (p + -q) * (p + -q) = 4 * (p * q) := by
  rw [← (Int.sub_eq_add_neg : p - q = p + -q), sq_expand, sq_sub_expand, Int.mul_comm q p]
  omega

theorem sum_sq_identity (p q : Int) :
    (p + q) * (p + q) + (p + -q) * (p + -q) = 2 * (p * p + q * q) := by
  rw [← (Int.sub_eq_add_neg : p - q = p + -q), sq_expand, sq_sub_expand]
  omega

private theorem two_sq (q : Int) : (2 * q) * (2 * q) = 4 * (q * q) := by
  have h22 : (2 * 2 : Int) = 4 := by decide
  calc
    (2 * q) * (2 * q) = 2 * (q * (2 * q)) := by rw [Int.mul_assoc]
    _ = 2 * (2 * (q * q)) := by rw [Int.mul_left_comm q 2 q]
    _ = (2 * 2) * (q * q) := by rw [← Int.mul_assoc]
    _ = 4 * (q * q) := by rw [h22]

theorem quadratic_readout_sqrt2_homogeneous (x : Rt2) :
    gQuad (rt2mul sqrt2 x) = rt2double (gQuad x) := by
  rw [sqrt2_times]
  cases x with
  | mk p q =>
    simp only [gQuad, rt2mul, rt2double, Rt2.mk.injEq]
    constructor
    · rw [two_sq q]
      have h4 : (4 : Int) = 2 * 2 := by decide
      calc
        4 * (q * q) + 2 * (p * p) = 2 * (p * p) + 4 * (q * q) := by rw [Int.add_comm]
        _ = 2 * (p * p) + 2 * (2 * (q * q)) := by rw [h4, Int.mul_assoc]
        _ = 2 * (p * p + 2 * (q * q)) := by rw [← Int.mul_add]
    · have h1 : (2 * q) * p = 2 * (q * p) := Int.mul_assoc 2 q p
      have h2 : p * (2 * q) = 2 * (p * q) := by
        calc
          p * (2 * q) = (p * 2) * q := by rw [← Int.mul_assoc]
          _ = (2 * p) * q := by rw [Int.mul_comm p 2]
          _ = 2 * (p * q) := by rw [Int.mul_assoc]
      calc
        (2 * q) * p + p * (2 * q) = 2 * (q * p) + 2 * (p * q) := by rw [h1, h2]
        _ = 2 * (q * p + p * q) := by rw [← Int.mul_add]
        _ = 2 * (p * q + q * p) := by rw [Int.add_comm (q * p) (p * q)]

private theorem distribute4 (t u v w : Int) :
    2 * (t + u + v + w) = 2 * t + 2 * u + 2 * v + 2 * w := by
  rw [Int.mul_add, Int.mul_add, Int.mul_add]

private theorem sub_square_sum (x y : Int) :
    x * x - x * y - y * x + y * y = x * x + -(x * y) + -(y * x) + y * y := by
  omega

theorem quadratic_readout_conserves (x y : Rt2) :
    rt2add (gQuad (rt2add x y)) (gQuad (rt2sub x y)) =
      rt2double (rt2add (gQuad x) (gQuad y)) := by
  cases x with
  | mk p q =>
    cases y with
    | mk r s =>
      simp only [gQuad, rt2mul, rt2add, rt2sub, rt2double, Rt2.mk.injEq]
      constructor
      · rw [sq_expand p r, sq_expand q s, sq_sub_expand p r, sq_sub_expand q s,
          sub_square_sum p r, sub_square_sum q s, distribute4, distribute4]
        omega
      · rw [mul_expand p r q s, mul_expand q s p r, mul_sub_expand p r q s, mul_sub_expand q s p r]
        omega

-- Scaling by sqrt2 gives four times the original total; no probability normalization.
theorem quadratic_readout_conserves_scaled (x y : Rt2) :
    rt2add (gQuad (cmpPlus x y)) (gQuad (cmpMinus x y)) =
      rt2double (rt2double (rt2add (gQuad x) (gQuad y))) := by
  unfold cmpPlus cmpMinus
  rw [quadratic_readout_sqrt2_homogeneous, quadratic_readout_sqrt2_homogeneous,
    rt2double_add, quadratic_readout_conserves]

theorem rt2mul_comm (x y : Rt2) : rt2mul x y = rt2mul y x := by
  cases x
  cases y
  simp only [rt2mul, Rt2.mk.injEq, Int.mul_comm]
  constructor <;> first | trivial | omega

theorem rt2conj_mul (x y : Rt2) : rt2conj (rt2mul x y) = rt2mul (rt2conj x) (rt2conj y) := by
  cases x
  cases y
  simp only [rt2mul, rt2conj, Rt2.mk.injEq, Int.neg_mul, Int.mul_neg, Int.neg_neg]
  constructor <;> first | trivial | omega

theorem rt2mul_assoc (x y z : Rt2) : rt2mul (rt2mul x y) z = rt2mul x (rt2mul y z) := by
  cases x
  cases y
  cases z
  simp only [rt2mul, Rt2.mk.injEq, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm,
    Int.mul_left_comm]
  constructor <;> first | trivial | omega

theorem gConj_mul (x y : Rt2) : gConj (rt2mul x y) = rt2mul (gConj x) (gConj y) := by
  unfold gConj
  rw [rt2conj_mul]
  rw [rt2mul_assoc, ← rt2mul_assoc (rt2conj y), rt2mul_comm (rt2conj y) (rt2conj x),
    rt2mul_assoc, ← rt2mul_assoc]

theorem quartic_rival_not_conserved :
    (3 * 3 + 4 * 4 + 0 * 0 : Int) = 25 ∧
    (3 * 3 * (3 * 3) + 4 * 4 * (4 * 4) + 0 * 0 * (0 * 0) : Int) = 337 ∧
    rt2add (gQuad ⟨0, 7⟩) (gQuad ⟨0, -1⟩) = ⟨100, 0⟩ ∧
    rt2add (gQuad (gQuad ⟨0, 7⟩)) (gQuad (gQuad ⟨0, -1⟩)) = ⟨9608, 0⟩ ∧
    (25 * (10 * 10) : Int) = 100 * (5 * 5) ∧
    (337 * (10 * 10 * (10 * 10)) : Int) ≠ 9608 * (5 * 5 * (5 * 5)) ∧
    (337 * 4 : Int) = 1348 ∧ (9608 : Int) = 2402 * 4 := by
  decide

def c1 : Rt2 := ⟨-3, -8⟩

def c2 : Rt2 := ⟨12, -2⟩

theorem conjugate_state_divergence :
    gQuad c1 = ⟨137, 48⟩ ∧ gQuad c2 = ⟨152, -48⟩ ∧
    gConj c1 = ⟨137, -48⟩ ∧ gConj c2 = ⟨152, 48⟩ ∧
    rt2add (gQuad c1) (gQuad c2) = ⟨289, 0⟩ ∧ rt2add (gConj c1) (gConj c2) = ⟨289, 0⟩ ∧
    gConj c1 ≠ gQuad c1 ∧
    gMid2 c1 = ⟨274, 0⟩ ∧ gMid2 c2 = ⟨304, 0⟩ ∧ rt2add (gMid2 c1) (gMid2 c2) = ⟨578, 0⟩ ∧
    gMid2 ⟨1, 1⟩ = ⟨6, 0⟩ ∧ gMid2 ⟨3, 2⟩ = ⟨34, 0⟩ ∧ (6 * 6 : Int) ≠ 2 * 34 := by
  decide

theorem conjugate_readout_reverses_order :
    rt2pos ⟨-1, 1⟩ ∧ rt2lt ⟨-1, 1⟩ ⟨1, 0⟩ ∧
    gConj ⟨-1, 1⟩ = ⟨3, 2⟩ ∧ gConj ⟨1, 0⟩ = ⟨1, 0⟩ ∧ rt2lt ⟨1, 0⟩ ⟨3, 2⟩ ∧
    gMid2 ⟨-1, 1⟩ = ⟨6, 0⟩ ∧ rt2lt ⟨2, 0⟩ ⟨6, 0⟩ := by
  decide

theorem gMid_not_multiplicative :
    rt2mul ⟨1, 1⟩ ⟨1, 1⟩ = ⟨3, 2⟩ ∧
      rt2double (gMid2 (rt2mul ⟨1, 1⟩ ⟨1, 1⟩)) ≠ rt2mul (gMid2 ⟨1, 1⟩) (gMid2 ⟨1, 1⟩) := by
  decide

theorem no_integer_scalar_squares_to_two : ¬ ∃ s : Int, s * s = 2 := by
  rintro ⟨s, hs⟩
  have hmul : (s * s).natAbs = s.natAbs * s.natAbs := Int.natAbs_mul s s
  rw [hs] at hmul
  have h2 : (2 : Int).natAbs = 2 := by decide
  rw [h2] at hmul
  match h0 : s.natAbs with
  | 0 => simp [h0] at hmul
  | 1 => simp [h0] at hmul
  | n + 2 =>
    have hle : 2 ≤ s.natAbs := by omega
    have hsq : 4 ≤ s.natAbs * s.natAbs := Nat.mul_le_mul hle hle
    omega

theorem shared_part_has_no_integer_normalizer : ¬ ∃ s : Int, s * s * 2 = 1 := by
  rintro ⟨s, hs⟩
  omega

end Anomalon.Quadratic

/- 8b. Exact classification of modular report factorization. -/
namespace Anomalon.Modular
open Anomalon.Reports

def modRead (N k : Nat) (x : Fin N) : Nat := x.val % k

theorem mod_descends_of_dvd (N m d : Nat) (hdm : d ∣ m) :
    FibreConstant (modRead N m) (modRead N d) := by
  intro x y hxy
  unfold modRead at *
  rw [← Nat.mod_mod_of_dvd x.val hdm, ← Nat.mod_mod_of_dvd y.val hdm, hxy]

theorem mod_not_descends (N m d : Nat) (hmN : m < N) (h : ¬ d ∣ m) :
    ¬ FibreConstant (modRead N m) (modRead N d) := by
  intro hc
  have heq := hc ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le m) hmN⟩ ⟨m, hmN⟩
    (by simp [modRead])
  apply h
  simp [modRead] at heq
  exact Nat.dvd_of_mod_eq_zero heq.symm

theorem mod_descends_iff_general (N m d : Nat) :
    FibreConstant (modRead N m) (modRead N d) ↔ d ∣ m ∨ N ≤ m := by
  constructor
  · intro h
    by_cases hdm : d ∣ m
    · exact Or.inl hdm
    · cases Nat.lt_or_ge m N with
      | inl hlt => exact absurd h (mod_not_descends N m d hlt hdm)
      | inr hge => exact Or.inr hge
  · intro h
    cases h with
    | inl hdm => exact mod_descends_of_dvd N m d hdm
    | inr hle =>
      intro x y hxy
      unfold modRead at *
      rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt hle),
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le y.isLt hle)] at hxy
      rw [hxy]

theorem mod_descends_without_dvd_N :
    FibreConstant (modRead 4 4) (modRead 4 3) ∧ ¬ (3 ∣ 4) :=
  ⟨(mod_descends_iff_general 4 4 3).mpr (Or.inr (Nat.le_refl 4)), by decide⟩

theorem fixture_twelve_four_two : FibreConstant (modRead 12 4) (modRead 12 2) :=
  mod_descends_of_dvd 12 4 2 ⟨2, rfl⟩

theorem fixture_twelve_four_three :
    modRead 12 4 ⟨0, by decide⟩ = modRead 12 4 ⟨4, by decide⟩ ∧
    modRead 12 3 ⟨0, by decide⟩ ≠ modRead 12 3 ⟨4, by decide⟩ ∧
    ¬ FibreConstant (modRead 12 4) (modRead 12 3) :=
  ⟨by decide, by decide, mod_not_descends 12 4 3 (by decide) (by decide)⟩

end Anomalon.Modular

/- 8c. A declared arithmetic cost formula. -/
namespace Anomalon.WrittenPrice
-- Arithmetic for a declared formula; no algorithm or measured lookup cost is supplied.
def rounds (n m : Nat) : Nat := n * m - 1
def lookupBudget (n m c : Nat) : Nat := rounds n m * (n * m * (1 + c))
theorem rounds_lt_of_pos (n m : Nat) (h : 0 < n * m) : rounds n m < n * m := by
  unfold rounds
  omega
theorem price_arith (a c : Nat) : a + (a - 1) * (a * (1 + c)) ≤ a * (a * (1 + c)) := by
  cases a with
  | zero => simp
  | succ a' =>
    have hb : a' + 1 ≤ (a' + 1) * (1 + c) := Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.add_sub_cancel, Nat.succ_mul a' ((a' + 1) * (1 + c))]
    omega
theorem price_written (n m c : Nat) :
    n * m + lookupBudget n m c ≤ n * m * (n * m * (1 + c)) := by
  unfold lookupBudget rounds
  exact price_arith (n * m) c
end Anomalon.WrittenPrice

/- 9. Adaptive interaction and the exact finite-exhaustion boundary. -/
namespace Anomalon.Interaction
universe u r z

-- Cases share an adaptive interface; visible menu changes belong in nodes/replies.
-- Policies are deterministic; their complexity is unrestricted.

structure Interface where
  Node : Type u
  Move : Node → Type u
  Reply : (h : Node) → Move h → Type u
  next : (h : Node) → (a : Move h) → Reply h a → Node

abbrev Source (I : Interface.{u}) := (h : I.Node) → (a : I.Move h) → I.Reply h a
abbrev Policy (I : Interface.{u}) (Y : Type r) := (h : I.Node) → Sum Y (I.Move h)
variable {I : Interface.{u}} {Y : Type r} {X : Type z}

-- Fuel bounds how far a proof inspects a run. It is not an input to the policy.
-- A stop consumes no calls. A reply of 'none' and running out of fuel are separate.
def run (E : Source I) (p : Policy I Y) : Nat → I.Node → Option Y
  | 0, h => match p h with
    | .inl y => some y
    | .inr _ => none
  | d+1, h => match p h with
    | .inl y => some y
    | .inr a => run E p d (I.next h a (E h a))

def Agree (E F : Source I) : Nat → I.Node → Prop
  | 0, _ => True
  | d+1, h => ∀ a, E h a = F h a ∧ Agree E F d (I.next h a (E h a))

theorem same_decision (E F : Source I) (p : Policy I Y) (d : Nat) (h : I.Node)
    (ok : Agree E F d h) : run E p d h = run F p d h := by
  induction d generalizing h with
  | zero => rfl
  | succ d ih =>
    cases e : p h with
    | inl y => simp [run,e]
    | inr a =>
      obtain ⟨eq,rest⟩ := ok a
      simp only [run,e,← eq]
      exact ih _ rest

-- A local, inductively preserved simulation covers every finite continuation.
def Invariant (E F : Source I) (R : I.Node → Prop) :=
  ∀ h, R h → ∀ a, E h a = F h a ∧ R (I.next h a (E h a))

theorem all_depths {E F : Source I} {R : I.Node → Prop} (step : Invariant E F R)
    (d : Nat) (h : I.Node) (initial : R h) : Agree E F d h := by
  induction d generalizing h with
  | zero => trivial
  | succ d ih =>
    intro a
    obtain ⟨eq,again⟩ := step h initial a
    exact ⟨eq,ih _ again⟩

theorem answer_unique (E : Source I) (p : Policy I Y) {a b : Y}
    (d k : Nat) (h : I.Node) (s : run E p d h = some a) (q : run E p k h = some b) :
    a = b := by
  induction d generalizing k h with
  | zero =>
    cases e : p h with
    | inr _ => simp [run,e] at s
    | inl _ => cases k <;> simp only [run,e,Option.some.injEq] at s q <;> exact s.symm.trans q
  | succ d ih =>
    cases e : p h with
    | inl _ => cases k <;> simp only [run,e,Option.some.injEq] at s q <;> exact s.symm.trans q
    | inr a =>
      cases k with
      | zero => simp [run,e] at q
      | succ k =>
        simp only [run,e] at s q
        exact ih _ _ s q

def Recovers (E : X → Source I) (h : I.Node) (f : X → Y) :=
  ∃ p : Policy I Y, ∀ x, ∃ d, run (E x) p d h = some (f x)

theorem persistent_limit {E : X → Source I} {h : I.Node} {f : X → Y}
    {x y : X} (sep : f x ≠ f y) {R : I.Node → Prop}
    (initial : R h) (step : Invariant (E x) (E y) R) : ¬ Recovers E h f := by
  rintro ⟨p,ok⟩
  obtain ⟨d,doneX⟩ := ok x
  obtain ⟨k,doneY⟩ := ok y
  have eq := same_decision (E x) (E y) p d h (all_depths step d h initial)
  exact sep (answer_unique (E y) p d k h (eq.symm.trans doneX) doneY)

-- A finite observation can certify P only if every allowed indistinguishable
-- continuation supports P. The comparison neighborhood here covers all policies.
theorem no_finite_certificate {W : Type z} (E : W → Source I) (P : W → Prop)
    (h : I.Node) (actual : W)
    (openFuture : ∀ d, ∃ w, Agree (E actual) (E w) d h ∧ ¬ P w)
    (p : Policy I Bool) (sound : ∀ w d, run (E w) p d h = some true → P w) :
    ∀ d, run (E actual) p d h ≠ some true := by
  intro d yes
  obtain ⟨w,eq,bad⟩ := openFuture d
  exact bad (sound w d ((same_decision _ _ p d h eq).symm.trans yes))

end Anomalon.Interaction

namespace Anomalon.Interaction.Witness
abbrev History := List (Nat × Option Bool)
-- After j probes there are j+1 addresses, indexed 0 through j. This count
-- comes from the transcript. Neither the mode nor the hidden bit is visible.
abbrev protocol : Interface.{0} where
  Node := History
  Move := fun h => Fin (h.length+1)
  Reply := fun _ _ => Option Bool
  next := fun h a o => (a.val,o)::h

abbrev Mode := Option Nat
def source (mode : Mode) (b : Bool) : Source protocol :=
  fun _ a => if mode = some a.val then some b else none

theorem sealed_blind : ¬ Recovers (source none) [] id := by
  apply persistent_limit (x := false) (y := true) (R := fun _ => True)
  · decide
  · trivial
  · exact fun _ _ _ => ⟨rfl,trivial⟩

-- Uniform agreement for *all* legal ways to spend d calls.
theorem same_prefix (n d : Nat) (b : Bool) (h : History) (limit : h.length + d ≤ n) :
    Agree (source none b) (source (some n) b) d h := by
  induction d generalizing h with
  | zero => trivial
  | succ d ih =>
    intro a
    have small : a.val < h.length + 1 := a.isLt
    have ne : n ≠ a.val := by omega
    refine ⟨by simp [source,ne], ?_⟩
    apply ih
    change (h.length + 1) + d ≤ n
    omega

def lastReply : History → Option Bool
  | [] => none
  | (_,v)::_ => v

variable {Y : Type}
def askNext (f : Bool → Y) : Policy protocol Y := fun h =>
  match lastReply h with
  | some b => .inl (f b)
  | none => .inr ⟨h.length,Nat.lt_succ_self _⟩

theorem retrieve (n k : Nat) (f : Bool → Y) (b : Bool) (h : History)
    (silent : lastReply h = none) (eq : h.length + k = n) :
    run (source (some n) b) (askNext f) (k+1) h = some (f b) := by
  induction k generalizing h with
  | zero =>
    have yes : n = h.length := by omega
    rw [run]
    simp only [askNext, silent]
    simp [run, askNext, source, yes, protocol, lastReply]
  | succ k ih =>
    have no : n ≠ h.length := by omega
    have rest : ((h.length, none)::h).length + k = n := by simp; omega
    have ok := ih ((h.length,none)::h) rfl rest
    rw [run]
    simp only [askNext,silent,source,protocol,Option.some.injEq,no,↓reduceIte]
    exact ok

-- Even the same strategy, without knowing n, works on every open mode.
theorem eventually_reads (n : Nat) (f : Bool → Y) :
    Recovers (source (some n)) [] f :=
  ⟨askNext f, fun b => ⟨n+1,retrieve n n f b [] rfl (Nat.zero_add n)⟩⟩

def exhausted (mode : Mode) : Prop := ¬ Recovers (source mode) [] id
theorem exhausted_iff (m : Mode) : exhausted m ↔ m = none := by
  cases m with
  | none => exact ⟨fun _ => rfl,fun _ => sealed_blind⟩
  | some n => exact ⟨fun h => False.elim (h (eventually_reads n id)), fun h => by cases h⟩

-- The rule may be tailored to the hidden bit and still cannot certify exhaustion
-- if it has to be sound across the modes. Reading the bit differs from proving
-- that a source of evidence for it can never become available.
theorem cannot_certify_exhaustion (b : Bool) (p : Policy protocol Bool)
    (sound : ∀ m d, run (source m b) p d [] = some true → exhausted m) :
    ∀ d, run (source none b) p d [] ≠ some true := by
  apply no_finite_certificate (fun m => source m b) exhausted [] none _ p sound
  intro d
  exact ⟨some d, same_prefix d d b [] (by simp),
    fun bad => bad (eventually_reads d id)⟩
-- A supplied bound D promises that all responsive addresses are in [0,D).
-- True certifies exhaustion, and false is returned on seeing a witness.
def inspect (D : Nat) : Policy protocol Bool := fun h =>
  match lastReply h with
  | some _ => .inl false
  | none =>
    if h.length < D then .inr ⟨h.length,Nat.lt_succ_self _⟩ else .inl true

theorem inspect_silent (D k : Nat) (b : Bool) (h : History)
    (e : h.length + k = D) (blank : lastReply h = none) :
    run (source none b) (inspect D) k h = some true := by
  induction k generalizing h with
  | zero =>
    have no : ¬ h.length < D := by omega
    simp [run, inspect, blank, no]
  | succ k ih =>
    have allow : h.length < D := by omega
    have rest : ((h.length,none)::h).length + k = D := by simp; omega
    rw [run]
    simp only [inspect,blank,allow,↓reduceIte]
    exact ih ((h.length,none)::h) rest rfl

theorem inspect_live (D n k : Nat) (b : Bool) (h : History)
    (inRange : n < D) (e : h.length + k = n) (blank : lastReply h = none) :
    run (source (some n) b) (inspect D) (k+1) h = some false := by
  induction k generalizing h with
  | zero =>
    have yes : n = h.length := by omega
    have ok : h.length < D := by omega
    rw [run]
    simp only [inspect,blank,ok,↓reduceIte]
    simp [run, source, yes, protocol, inspect, lastReply]
  | succ k ih =>
    have no : n ≠ h.length := by omega
    have ok : h.length < D := by omega
    have rest : ((h.length,none)::h).length + k = n := by simp; omega
    rw [run]
    simp only [inspect,blank,ok,↓reduceIte,source,protocol,Option.some.injEq,no]
    exact ih ((h.length,none)::h) rest rfl

def Permitted (A : Nat → Prop) : Mode → Prop
  | none => True
  | some n => A n

def Sound (A : Nat → Prop) (p : Policy protocol Bool) :=
  ∀ m, Permitted A m → ∀ b d, run (source m b) p d [] = some true → exhausted m

theorem bounded_sound (A : Nat → Prop) (D : Nat) (bound : ∀ n, A n → n < D) :
    Sound A (inspect D) := by
  intro m legal b d yes
  cases m with
  | none => exact sealed_blind
  | some n =>
    have no := inspect_live D n n b [] (bound n legal) (Nat.zero_add n) rfl
    exact Bool.noConfusion (answer_unique _ _ _ _ _ yes no)

-- Exact equivalence for a given D, also showing the budget lower bound.
theorem exhaustion_by_D_iff (A : Nat → Prop) (D : Nat) :
    (∃ p : Policy protocol Bool, Sound A p ∧
      ∀ b, run (source none b) p D [] = some true) ↔
    (∀ n, A n → n < D) := by
  constructor
  · rintro ⟨p,sound,cert⟩ n allowed
    by_cases h : n < D
    · exact h
    · have small : ([] : History).length + D ≤ n := by simp; omega
      have agree := same_prefix n D false [] small
      have eq := same_decision _ _ p D [] agree
      have bad := sound (some n) allowed false D (eq.symm.trans (cert false))
      exact False.elim (bad (eventually_reads n id))
  · intro bound
    exact ⟨inspect D, bounded_sound A D bound,
      fun b => inspect_silent D D b [] (Nat.zero_add D) rfl⟩

-- Two models agree on every strategy within D calls yet disagree on
-- recoverability. This includes D=0.
theorem opposite_futures (D : Nat) (b : Bool) :
    Agree (source none b) (source (some D) b) D [] ∧
      exhausted none ∧ Recovers (source (some D)) [] id :=
  ⟨same_prefix D D b [] (by simp),sealed_blind,eventually_reads D id⟩
end Anomalon.Interaction.Witness
