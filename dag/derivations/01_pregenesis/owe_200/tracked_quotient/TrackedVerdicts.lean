import Owe200.AssemblyLogic
import CountermodelTransfer

namespace Owe200.PublishedPrinciples.Tracked

open Lean Lean4Lean Owe200.DeclarationBridge Owe200.TargetEnvironment Owe200.Assembly
open Fork (Schema named statement)

def TrueAt : Schema → Prop
  | .em => Assembly.EM
  | .wlem => Assembly.WLEM
  | .boolComp => Assembly.BoolComp
  | .uniqueBool => Assembly.UniqueBool
  | .unique => Assembly.Unique

theorem verdict (em : Assembly.EM) (s : Schema) : TrueAt s ↔ s = .em ∨ s = .wlem := by
  cases s with
  | em => exact ⟨fun _ => .inl rfl, fun _ => em⟩
  | wlem => exact ⟨fun _ => .inr rfl, fun _ => wlem em⟩
  | boolComp => exact ⟨fun h => (no_boolComp h).elim, by simp⟩
  | uniqueBool => exact ⟨fun h => (no_uniqueBool em h).elim, by simp⟩
  | unique => exact ⟨fun h => (no_unique em h).elim, by simp⟩

/-- The same published body that the corrected kernel unfolds and the
    ordered virtual environment types is the formula being evaluated. -/
theorem published_verdict (em : Assembly.EM) (s : Schema) :
    ∃ e, read (named s) = some e ∧ e.val.value = s.expr ∧
      formulaEnv.IsDefEq 0 [] (.const e.val.name []) s.expr (.sort .zero) ∧
      (TrueAt s ↔ s = .em ∨ s = .wlem) := by
  have inside : named s ∈ principles := by
    cases s <;> repeat first | exact List.Mem.head _ | apply List.Mem.tail
  obtain ⟨e, parsed, _, _, eqn⟩ := five_typed_unfoldings (named s) inside
  have recognized := Fork.source_meaning s
  rw [parsed] at recognized
  have body : e.val.value = s.expr := Option.some.inj recognized
  exact ⟨e, parsed, body, body ▸ eqn, verdict em s⟩

/-- Every published schema has a negative interpretation on at least one
    of these two fragments under the stated external excluded middle. -/
theorem five_separated (em : Assembly.EM) (s : Schema) : ¬ Fork.Forces s ∨ ¬ TrueAt s := by
  cases s with
  | em => exact .inl Fork.negative_cases.1
  | wlem => exact .inl Fork.negative_cases.2.1
  | boolComp => exact .inr no_boolComp
  | uniqueBool => exact .inr (no_uniqueBool em)
  | unique => exact .inr (no_unique em)

/-- The ordinary classical control uses the published propositions themselves. -/
def classicalStatement : Schema → Prop
  | .em => WitnessedDifference.LocatedCellPrices.EM
  | .wlem => WitnessedDifference.ApartnessSchemaPrices.WLEM
  | .boolComp => WitnessedDifference.LocatedCellPrices.BoolComp
  | .uniqueBool => WitnessedDifference.LocatedCellPrices.UniqueChoiceBool
  | .unique => WitnessedDifference.PointingExtraction.UniqueChoice

theorem classical_positive (s : Schema) : classicalStatement s := by
  classical
  cases s with
  | em => exact Classical.em
  | wlem => exact wlem Classical.em
  | boolComp =>
    intro A p
    exact ⟨fun x => decide (p x), fun x => by simp⟩
  | uniqueBool =>
    intro A r total _
    exact ⟨fun x => Classical.choose (total x), fun x => Classical.choose_spec (total x)⟩
  | unique =>
    intro A B r total _
    exact ⟨fun x => Classical.choose (total x), fun x => Classical.choose_spec (total x)⟩

theorem positive_and_negative (s : Schema) :
    classicalStatement s ∧ (¬ Fork.Forces s ∨ ¬ TrueAt s) :=
  ⟨classical_positive s, five_separated Classical.em s⟩

/-- One remaining direction, specialized to the negative assembly cases.
    The hypotheses refer to arbitrary successful typed target judgments in
    the same checked stream and to the code of the named proposition. -/
theorem no_target_proof_if_sound {D : Type v} {s : Schema} {seed : Kernel.Environment}
    {ds : List Declaration} (source : Fork.HasStatement ds s) (em : Assembly.EM)
    (refuted : s = .boolComp ∨ s = .uniqueBool ∨ s = .unique)
    (eval : Expr → Option D) (member : D → D → Prop) (code : D)
    (namedCode : eval (statement s) = some code)
    (truth : (∃ x, member x code) ↔ TrueAt s)
    (sound : Fork.HasStatement ds s → ∀ {x y A}, Judgment seed ds [] [] x y A → Valid eval member x y A) :
    ¬ ∃ p, Conversion seed ds [] [] p p (statement s) := by
  rintro ⟨_, h⟩
  obtain ⟨x, _, _, _, typed, inside⟩ := conversion_sound (fun h => sound source h) h
  cases Option.some.inj (namedCode.symm.trans typed)
  have yes := truth.mp ⟨x, inside⟩
  rcases refuted with rfl | rfl | rfl
  · exact no_boolComp yes
  · exact no_uniqueBool em yes
  · exact no_unique em yes

#print axioms verdict
#print axioms published_verdict
#print axioms five_separated
#print axioms classical_positive
#print axioms positive_and_negative
#print axioms no_target_proof_if_sound

end Owe200.PublishedPrinciples.Tracked
