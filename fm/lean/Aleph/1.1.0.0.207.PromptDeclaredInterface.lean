import Init.Grind

/-!
# Aleph.«1.1.0.0.207.PromptDeclaredInterface» — promotion batch 1 (Track 2 Slice B2)

Core-only Lean 4 (Init.Grind only; no Mathlib). AuthorityEffect: None.
Promoted 2026-12-25 from
`fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/PromptDeclaredInterface.lean`
at main `3d93b2fa0f6f60763463f2448127ca1f35f04017` (source sha256 `396e056c680230f589b9796d1da8be0cfb74447295e2c3bd8cc0e325905124f3`),
classified tactic-only in `AlephExternalCensus/CENSUS.md`. Porting diff, complete:
`import Mathlib.Tactic.NormNum` -> `import Init.Grind`; `ℚ` -> `Rat` (same type;
the notation is Mathlib's); three `by norm_num` -> `by grind`. Every declaration
statement is otherwise verbatim. The AlephExternal original is NOT deleted
(retirement is Jeremy's; duplicate-owner fence + deletion ledger in the census
doc; no shim). Aggregate registration in `fm/lean/Aleph.lean` is owed to the
B1 owner: `import Aleph.«1.1.0.0.207.PromptDeclaredInterface»`.
-/

/-!
# AlephExternal.Sciences.Physics.Quantum.PromptDeclaredInterface

Moved verbatim from `fm/lean/Sciences/Physics/Quantum/PromptDeclaredInterface.lean` (pin `abc966fa`) when the
`fm/lean/Sciences` folder was eliminated (no shims). Route: aleph-external-tactic-only-fence.
AuthorityEffect: None. Original sha256: 6540401a3a7e73e33130e51ad5693328774505ddbc706eb22ae80758f6243cf3
-/

/- Operations and laws below are supplied assumptions. They do not select
   quantum mechanics from primitive difference. Exact examples use real-rational
   entries in the admitted complex framework. AuthorityEffect: None. -/
namespace QuantumMechanics.PromptDeclaredInterface
structure Inputs (K V State Effect : Type) where
  inner : V → V → K
  positiveState : State → Prop
  admissibleEffect : Effect → Prop
  pairing : State → Effect → Rat
  unit : Effect
  tensor : State → State → State
  channel : State → State
  step : State → State
  record : State → Type
  normalized : ∀ s, positiveState s → pairing s unit = 1
  channel_positive : ∀ s, positiveState s → positiveState (channel s)

theorem normalization_consumes_supplied_law {K V S E : Type}
    (i : Inputs K V S E) (s : S) (hs : i.positiveState s) :
    i.pairing s i.unit = 1 := i.normalized s hs
theorem admitted_channel_composes {K V S E : Type}
    (i : Inputs K V S E) (s : S) (hs : i.positiveState s) :
    i.positiveState (i.channel (i.channel s)) :=
  i.channel_positive _ (i.channel_positive _ hs)
theorem concrete_density_trace_and_Born :
    (9/25 : Rat) + 16/25 = 1 ∧
    (9/25 : Rat)*1 + (12/25)*0 + (12/25)*0 + (16/25)*0 = 9/25 := by grind
theorem concrete_pinching_preserves_trace :
    (9/25 : Rat) + 16/25 = 1 ∧ (9/25 : Rat)*(16/25)-(12/25)^2 = 0 := by grind
theorem supplied_rotation_is_orthogonal :
    (3/5 : Rat)^2+(4/5)^2=1 ∧ (3/5 : Rat)*(-4/5)+(4/5)*(3/5)=0 := by grind
end QuantumMechanics.PromptDeclaredInterface
#print axioms QuantumMechanics.PromptDeclaredInterface.normalization_consumes_supplied_law
#print axioms QuantumMechanics.PromptDeclaredInterface.admitted_channel_composes
#print axioms QuantumMechanics.PromptDeclaredInterface.concrete_density_trace_and_Born
#print axioms QuantumMechanics.PromptDeclaredInterface.concrete_pinching_preserves_trace
#print axioms QuantumMechanics.PromptDeclaredInterface.supplied_rotation_is_orthogonal
