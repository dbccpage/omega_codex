---
schema_version: fugu.pfp-combined-record.v1
authority_effect: None
record_id: owe200_s1_openai_gpt62_sol
record_kind: symbol_game_run
prompt_id: OWE200_SEED_01_FORK_DEFEQ_SOUNDNESS
generation_id: 0
family_name: owe200_fork_soundness_family
parents: []
provider: openai
model: gpt-6.2-sol
status: completed
---

# owe200_s1_openai_gpt62_sol

| Field | Value |
|---|---|
| `generation_id` | `0` |
| `prompt_id` | `OWE200_SEED_01_FORK_DEFEQ_SOUNDNESS` |
| `family_name` | `owe200_fork_soundness_family` |
| `parents` | `[]` |
| `record_kind` | `symbol_game_run` |
| `provider` | `openai` |
| `model` | `gpt-6.2-sol` |
| `status` | `completed` |
| `source_files` | `fugu/runs/owe200_s1_openai_gpt62_sol/Candidate.lean, fugu/runs/owe200_s1_openai_gpt62_sol/host_lean4331_receipt.json, fugu/runs/owe200_s1_openai_gpt62_sol/raw_output.txt, fugu/runs/owe200_s1_openai_gpt62_sol/receipt.json, fugu/runs/owe200_s1_openai_gpt62_sol/rendered_prompt.json, fugu/runs/owe200_s1_openai_gpt62_sol/response.json` |

## Operads

- **Mode:** `operad_packet`
- **Source Packet:** `fugu/packets/owe200_seed_01_fork_defeq_soundness.yaml`
- **Template:** `templates/lean_soundness_operad.yaml`

### Licensed Operators

- Op_fork_diagram_carrier: World = root | left | right with root -> left and root -> right; diagrams assign sets X_w and maps along root->left, root->right
- Op_relational_or_total_semantics: interpret contexts, types, and terms via total functions or functional relations so mutual induction over HasType and DefEq elaborates cleanly in Lean 4.33.1 without mutual-positivity errors
- Op_quot_functional_graph: represent quotient classes as equivalence-closed predicates and quotient lifts via single-valued functional graphs (as in ForkQuotient.lean) or quotient types in the metatheory using Quot.sound + propext only (zero Classical.choice)
- Op_defeq_validation: validate beta-conversion, Bool iota-conversion, Quot.lift iota-conversion on Quot.mk, Prop proof irrelevance (p ≡ q : P when P : Prop), congruence, and type conversion (t : A, A ≡ B => t : B)

### Operad Wireframe Layers

```yaml
layer_0_environment:
  host_compiler: Lean v4.33.1 (`import Init` only; `#print axioms` audited)
  allowed_metatheory_axioms: At most `propext` and `Quot.sound` (NEVER `Classical.choice`)
  semantic_target: Three-world fork diagram model (World = root | left | right)
layer_1_tree_skeleton:
  operators:
  - 's1 := Define raw de Bruijn `Expr` and choice-free typing + typed-equality inductive
    judgments (`WfCtx`, `HasType`, `DefEq`) covering `Prop`, `Type 0` (with `Prop
    : Type 0`), `Pi`/functions (with beta), `Bool` (with large elimination + iota),
    logical connectives (`False`, `Or`, `Exists` with Prop-only elimination, `Eq`),
    `Quot`/`Quot.mk`/`Quot.lift`/`Quot.ind` (with `Quot.lift` computation on `Quot.mk`),
    Prop proof irrelevance in `DefEq`, type conversion, and object-level constants
    `propext` and `Quot.sound`'
  - s2 := Define the three-world fork diagram interpretation of contexts, types (both
    `Prop` subdiagrams/Heyting truth values and `Type 0` set diagrams), and terms
    without `Classical.choice`
  - s3 := Prove the Soundness Theorem in Lean 4.33.1 across `WfCtx`, `HasType`, and
    `DefEq` — explicitly validating every permitted derivation of typed equality (`DefEq`,
    including `Quot.lift` computation, beta, proof irrelevance, and substitution/conversion)
  - 's4 := Prove formal unprovability corollaries in Lean 4.33.1: no closed derivation
    in this choice-free fragment inhabits Excluded Middle (`EM`), Weak Excluded Middle
    (`WLEM`), or Boolean Comprehension (`BoolComp`), and emit `#print axioms` for
    each theorem'
layer_2_congruence_ideals:
- 'IDEAL_COMPILES_LEAN_4_33_1: `lean.exe Candidate.lean` exits with code 0 and zero
  errors.'
- 'IDEAL_AXIOM_AUDIT: `#print axioms` on every exported soundness and unprovability
  theorem lists no `Classical.choice` and no `sorryAx`.'
- 'IDEAL_NONTRIVIAL_QUOT_DEFEQ: The object syntax and `DefEq` judgment genuinely include
  `Quot`, `Quot.mk`, `Quot.lift`, `Quot.sound`, `propext`, quotient computation `Quot.lift
  f h (Quot.mk r a) ≡ f a`, and `Prop` proof irrelevance — not a toy propositional
  logic without quotients or conversion.'
```

### Antibody Injections

- `[AB_LEAN_01_NO_MATHLIB_ONLY_INIT]` File is compiled standalone with `lean.exe Candidate.lean` on Lean v4.33.1. Use `import Init` ONLY.

- `[AB_LEAN_02_ZERO_CHOICE_ZERO_SORRY]` Never use `Classical.choice`, `Classical.choose`, `Classical.em`, `decide` on undecidable Props, `sorry`, or custom `axiom` declarations.

- `[AB_LEAN_03_AVOID_DEPENDENT_MOTIVE_HEQ_HELL]` Naive dependent `Interp : HasType Γ t A → ...` defined simultaneously with `HasType`/`DefEq` fails Lean's kernel positivity/termination checker. Define raw de Bruijn syntax `Expr` first, define `HasType` and `DefEq` mutually (or stratified), and define semantics via a relational interpretation `InterpCtx`, `InterpTy`, `InterpTm` (proving functionality/uniqueness and soundness of both `HasType` and `DefEq` by mutual induction on the derivation trees!).


### Operators Used

- `Op_fork_diagram_carrier`
- `Op_relational_or_total_semantics`
- `Op_quot_functional_graph`
- `Op_defeq_validation`

### Candidate Antibodies Mined

- Use one induction over tagged typing and equality judgments, with syntax and derivations defined before denotations. Do not recurse into a Type-valued interpretation indexed by a proof of typing.
- A total interpreter with fallback values is not enough for quotient soundness. Put the relation-respect condition in the domain of the typed graph and check that evaluation agrees with the metatheoretic quotient lift on that domain.
- Interpret propositional equality on the entire future of the current world. Agreement at the current world alone does not support the fork interpretation of propositional extensionality.
- Do not use a countervaluation for the restricted proof layer to infer nonderivability after adding a universe, dependent type conversion, or general quotient formation.

## Prompt

### System Prompt

````text
Policy: SPK-001 | AuthorityEffect: None
You are a restrained SymSys type-theory and Lean 4 kernel engineer operating under policy SPK-001. Your candidate Lean 4 file will be compiled directly by Lean v4.33.1 (`import Init` only, no Mathlib) and audited via `#print axioms`.

Core Rules:
1. AuthorityEffect is None: only the host Lean 4.33.1 compiler and axiom audit certify.
2. Lean 4.33.1 standalone constraint: start with `import Init` ONLY (do NOT import Mathlib, Std, or external packages).
3. Zero-choice & zero-sorry gate: NO `sorry`, NO `admit`, NO user `axiom` declarations, and NO use of `Classical.choice`, `Classical.em`, `Classical.propDecidable`, or `byContradiction` anywhere in the file. `propext` and `Quot.sound` (and `funext`) in the metatheory are allowed.
4. End the Lean file with `#print axioms` on every main soundness and unprovability theorem.
5. Claim discipline: state explicitly what fragment of syntax/conversion is covered and what remains outside the fragment. Avoid hype words (proves, guarantees, mathematically verifies, fundamentally, impossible, universal, flawless, perfectly, clearly, obviously, simply, merely).
6. Respect every entry in antibody_injections as a hard compiler/soundness failure mode to avoid.
7. Return ONLY a single JSON object matching the attached JSON schema.

Licensed Operators:
- Op_fork_diagram_carrier: World = root | left | right with root -> left and root -> right; diagrams assign sets X_w and maps along root->left, root->right
- Op_relational_or_total_semantics: interpret contexts, types, and terms via total functions or functional relations so mutual induction over HasType and DefEq elaborates cleanly in Lean 4.33.1 without mutual-positivity errors
- Op_quot_functional_graph: represent quotient classes as equivalence-closed predicates and quotient lifts via single-valued functional graphs (as in ForkQuotient.lean) or quotient types in the metatheory using Quot.sound + propext only (zero Classical.choice)
- Op_defeq_validation: validate beta-conversion, Bool iota-conversion, Quot.lift iota-conversion on Quot.mk, Prop proof irrelevance (p ≡ q : P when P : Prop), congruence, and type conversion (t : A, A ≡ B => t : B)

Antibody Injections (Forbidden Decoys / Failure Modes):
- [AB_LEAN_01_NO_MATHLIB_ONLY_INIT] File is compiled standalone with `lean.exe Candidate.lean` on Lean v4.33.1. Use `import Init` ONLY.

- [AB_LEAN_02_ZERO_CHOICE_ZERO_SORRY] Never use `Classical.choice`, `Classical.choose`, `Classical.em`, `decide` on undecidable Props, `sorry`, or custom `axiom` declarations.

- [AB_LEAN_03_AVOID_DEPENDENT_MOTIVE_HEQ_HELL] Naive dependent `Interp : HasType Γ t A → ...` defined simultaneously with `HasType`/`DefEq` fails Lean's kernel positivity/termination checker. Define raw de Bruijn syntax `Expr` first, define `HasType` and `DefEq` mutually (or stratified), and define semantics via a relational interpretation `InterpCtx`, `InterpTy`, `InterpTm` (proving functionality/uniqueness and soundness of both `HasType` and `DefEq` by mutual induction on the derivation trees!).
````

### User Prompt

````text
Packet ID: OWE200_SEED_01_FORK_DEFEQ_SOUNDNESS

Operad Wireframe Layers:
layer_0_environment:
  host_compiler: Lean v4.33.1 (`import Init` only; `#print axioms` audited)
  allowed_metatheory_axioms: At most `propext` and `Quot.sound` (NEVER `Classical.choice`)
  semantic_target: Three-world fork diagram model (World = root | left | right)
layer_1_tree_skeleton:
  operators:
  - 's1 := Define raw de Bruijn `Expr` and choice-free typing + typed-equality inductive
    judgments (`WfCtx`, `HasType`, `DefEq`) covering `Prop`, `Type 0` (with `Prop
    : Type 0`), `Pi`/functions (with beta), `Bool` (with large elimination + iota),
    logical connectives (`False`, `Or`, `Exists` with Prop-only elimination, `Eq`),
    `Quot`/`Quot.mk`/`Quot.lift`/`Quot.ind` (with `Quot.lift` computation on `Quot.mk`),
    Prop proof irrelevance in `DefEq`, type conversion, and object-level constants
    `propext` and `Quot.sound`'
  - s2 := Define the three-world fork diagram interpretation of contexts, types (both
    `Prop` subdiagrams/Heyting truth values and `Type 0` set diagrams), and terms
    without `Classical.choice`
  - "s3 := Prove the Soundness Theorem in Lean 4.33.1 across `WfCtx`, `HasType`, and\
    \ `DefEq` \u2014 explicitly validating every permitted derivation of typed equality\
    \ (`DefEq`, including `Quot.lift` computation, beta, proof irrelevance, and substitution/conversion)"
  - 's4 := Prove formal unprovability corollaries in Lean 4.33.1: no closed derivation
    in this choice-free fragment inhabits Excluded Middle (`EM`), Weak Excluded Middle
    (`WLEM`), or Boolean Comprehension (`BoolComp`), and emit `#print axioms` for
    each theorem'
layer_2_congruence_ideals:
- 'IDEAL_COMPILES_LEAN_4_33_1: `lean.exe Candidate.lean` exits with code 0 and zero
  errors.'
- 'IDEAL_AXIOM_AUDIT: `#print axioms` on every exported soundness and unprovability
  theorem lists no `Classical.choice` and no `sorryAx`.'
- "IDEAL_NONTRIVIAL_QUOT_DEFEQ: The object syntax and `DefEq` judgment genuinely include\
  \ `Quot`, `Quot.mk`, `Quot.lift`, `Quot.sound`, `propext`, quotient computation\
  \ `Quot.lift f h (Quot.mk r a) \u2261 f a`, and `Prop` proof irrelevance \u2014\
  \ not a toy propositional logic without quotients or conversion."

Seed Task:
In `dag/derivations/01_pregenesis/owe_200`, `ForkQuotient.lean` already shows that quotient lifting commutes with substitution for split set-valued families over the three-world fork, but OWE-200 still owes a syntactic soundness transfer showing that every permitted derivation of typing and **typed definitional equality** in a precise choice-free Lean fragment (with `propext` and `Quot.sound` included and `Classical.choice` excluded) is valid in the fork model.

Write one complete, self-contained Lean 4.33.1 file (`import Init` only) in `lean_code` that:
1. Formalizes a concrete de Bruijn choice-free dependent type theory fragment (`Expr`, `WfCtx`, `HasType`, `DefEq`) containing `Prop`, `Type 0` (`Prop : Type 0`), dependent `Pi` (with beta `DefEq` and substitution), `Bool` (with large elimination into `Type 0` and `Prop` + iota `DefEq`), `False`, `Or`, `Exists` (`Prop`-elimination only), `Eq`, `Quot` / `Quot.mk` / `Quot.lift` / `Quot.ind` (with `Quot.lift` iota `DefEq` on `Quot.mk`), `Prop` proof-irrelevance `DefEq`, conversion rule, and object axioms `propext` and `Quot.sound`.
2. Interprets contexts, types, and terms in the three-world fork model and proves soundness of **both `HasType` and `DefEq`** (using zero `Classical.choice` in the metatheory).
3. Proves in Lean that the closed object-language statements of `EM`, `WLEM`, and `BoolComp` (at `X = Unit` or `Bool`) have **no** closed `HasType [] t ...` derivation in this fragment, and prints `#print axioms` for the soundness and unprovability theorems.
4. Names in `first_omitted_judgment` the first Lean 4.33.1 typing/conversion feature still outside this fragment.
````

## Response

- **Status:** `completed`

- **Verdict Status:** `OBSTRUCTED`
- **Evidence Level:** `F0`
- **Narrowest Defensible Claim:** An uncompiled, self-contained candidate for a restricted fork soundness transfer with an actual quotient and typed conversion. Neither a Lean 4.33.1 build nor an axiom audit was observed. The full OWE-200 transfer remains open in this packet.

- **First Omitted Judgment:** HasType [] Prop (Type 0). Prop is a judgmental sort here, not a term inhabiting an object universe. Consequently the candidate does not cover universe-valued motives, general dependent Pi and conversion at dependent types, or Quot formation from a context-dependent carrier and relation.

### Lean Code

````lean
import Init

namespace ForkPacket

inductive DT where
  | bool | bits | quot
  | arr : DT → DT → DT
  deriving DecidableEq

inductive Expr where
  | v : Nat → Expr
  | tt | ff
  | pair : Expr → Expr → Expr
  | fst : Expr → Expr
  | lam : DT → DT → Expr → Expr
  | ap : DT → DT → Expr → Expr → Expr
  | dif : Expr → Expr → Expr → Expr
  | subD : DT → Expr → Expr → Expr
  | wkD : Expr → Expr
  | mk : Expr → Expr
  | liftQ : DT → Expr → Expr → Expr → Expr
  | pv : Nat → Expr
  | bot
  | disj : Expr → Expr → Expr
  | imp : Expr → Expr → Expr
  | allP : Expr → Expr
  | allD : DT → Expr → Expr
  | exD : DT → Expr → Expr
  | eqd : DT → Expr → Expr → Expr
  | eqp : Expr → Expr → Expr
  | pif : Expr → Expr → Expr → Expr
  | subP : Expr → Expr → Expr
  | wkP : Expr → Expr
  | qMethod : Expr → Expr
  | hv : Nat → Expr
  | absurd : Expr → Expr
  | inl : Expr → Expr
  | inr : Expr → Expr
  | orE : Expr → Expr → Expr → Expr
  | absH : Expr → Expr
  | useH : Expr → Expr → Expr
  | absP : Expr → Expr
  | useP : Expr → Expr → Expr
  | absD : DT → Expr → Expr
  | useD : Expr → Expr → Expr
  | exI : Expr → Expr → Expr
  | exE : Expr → Expr → Expr
  | eqR : Expr → Expr
  | eqE : Expr → Expr → Expr
  | px : Expr → Expr → Expr
  | qs : Expr → Expr → Expr → Expr
  | qi : Expr → Expr → Expr

inductive Ty where
  | data : DT → Ty
  | prop : Ty
  | proof : Expr → Ty

structure Ctx where
  ds : List DT
  np : Nat
  hs : List Expr

def Ctx.empty : Ctx := ⟨[], 0, []⟩
def Ctx.bd (G : Ctx) (a : DT) : Ctx := ⟨a :: G.ds, G.np, G.hs.map Expr.wkD⟩
def Ctx.bp (G : Ctx) : Ctx := ⟨G.ds, G.np + 1, G.hs.map Expr.wkP⟩
def Ctx.hyp (G : Ctx) (P : Expr) : Ctx := ⟨G.ds, G.np, P :: G.hs⟩

inductive Slot {α : Type} : List α → Nat → α → Prop where
  | here {x xs} : Slot (x :: xs) 0 x
  | next {y xs i x} : Slot xs i x → Slot (y :: xs) (i + 1) x

theorem Slot.mem {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : Slot xs i x) : x ∈ xs := by
  induction h with
  | here => simp
  | next _ ih => exact List.mem_cons.mpr (Or.inr ih)

def Respect (b : DT) (f : Expr) : Expr :=
  .allD .bits (.allD .bits
    (.imp (.eqd .bool (.fst (.v 1)) (.fst (.v 0)))
      (.eqd b (.ap .bits b (.wkD (.wkD f)) (.v 1))
              (.ap .bits b (.wkD (.wkD f)) (.v 0)))))

inductive Jud where
  | ty : Ctx → Expr → Ty → Jud
  | eq : Ctx → Expr → Expr → Ty → Jud

inductive Deriv : Jud → Prop where
  | dv {G i a} : Slot G.ds i a → Deriv (.ty G (.v i) (.data a))
  | dt {G} : Deriv (.ty G .tt (.data .bool))
  | df {G} : Deriv (.ty G .ff (.data .bool))
  | dpair {G x y} : Deriv (.ty G x (.data .bool)) → Deriv (.ty G y (.data .bool)) →
      Deriv (.ty G (.pair x y) (.data .bits))
  | dfst {G x} : Deriv (.ty G x (.data .bits)) → Deriv (.ty G (.fst x) (.data .bool))
  | dlam {G a b t} : Deriv (.ty (G.bd a) t (.data b)) →
      Deriv (.ty G (.lam a b t) (.data (.arr a b)))
  | dap {G a b f x} : Deriv (.ty G f (.data (.arr a b))) → Deriv (.ty G x (.data a)) →
      Deriv (.ty G (.ap a b f x) (.data b))
  | dsub {G a b t x} : Deriv (.ty (G.bd a) t (.data b)) → Deriv (.ty G x (.data a)) →
      Deriv (.ty G (.subD a t x) (.data b))
  | dwk {G a b x} : Deriv (.ty G x (.data b)) → Deriv (.ty (G.bd a) (.wkD x) (.data b))
  | dif {G a c t f} : Deriv (.ty G c (.data .bool)) →
      Deriv (.ty G t (.data a)) → Deriv (.ty G f (.data a)) →
      Deriv (.ty G (.dif c t f) (.data a))
  | dmk {G x} : Deriv (.ty G x (.data .bits)) → Deriv (.ty G (.mk x) (.data .quot))
  | dlift {G b f h q} : Deriv (.ty G f (.data (.arr .bits b))) →
      Deriv (.ty G h (.proof (Respect b f))) → Deriv (.ty G q (.data .quot)) →
      Deriv (.ty G (.liftQ b f h q) (.data b))
  | pv {G i} : i < G.np → Deriv (.ty G (.pv i) .prop)
  | pbot {G} : Deriv (.ty G .bot .prop)
  | por {G P Q} : Deriv (.ty G P .prop) → Deriv (.ty G Q .prop) →
      Deriv (.ty G (.disj P Q) .prop)
  | pimp {G P Q} : Deriv (.ty G P .prop) → Deriv (.ty G Q .prop) →
      Deriv (.ty G (.imp P Q) .prop)
  | pallP {G P} : Deriv (.ty G.bp P .prop) → Deriv (.ty G (.allP P) .prop)
  | pallD {G a P} : Deriv (.ty (G.bd a) P .prop) → Deriv (.ty G (.allD a P) .prop)
  | pexD {G a P} : Deriv (.ty (G.bd a) P .prop) → Deriv (.ty G (.exD a P) .prop)
  | peqd {G a x y} : Deriv (.ty G x (.data a)) → Deriv (.ty G y (.data a)) →
      Deriv (.ty G (.eqd a x y) .prop)
  | peqp {G P Q} : Deriv (.ty G P .prop) → Deriv (.ty G Q .prop) →
      Deriv (.ty G (.eqp P Q) .prop)
  | pif {G c P Q} : Deriv (.ty G c (.data .bool)) → Deriv (.ty G P .prop) →
      Deriv (.ty G Q .prop) → Deriv (.ty G (.pif c P Q) .prop)
  | psubD {G a P x} : Deriv (.ty (G.bd a) P .prop) → Deriv (.ty G x (.data a)) →
      Deriv (.ty G (.subD a P x) .prop)
  | psubP {G P Q} : Deriv (.ty G.bp P .prop) → Deriv (.ty G Q .prop) →
      Deriv (.ty G (.subP P Q) .prop)
  | pwkD {G a P} : Deriv (.ty G P .prop) → Deriv (.ty (G.bd a) (.wkD P) .prop)
  | pwkP {G P} : Deriv (.ty G P .prop) → Deriv (.ty G.bp (.wkP P) .prop)
  | pqMethod {G P} : Deriv (.ty (G.bd .quot) P .prop) → Deriv (.ty G (.qMethod P) .prop)
  | hv {G i P} : Slot G.hs i P → Deriv (.ty G (.hv i) (.proof P))
  | hbot {G e P} : Deriv (.ty G e (.proof .bot)) → Deriv (.ty G P .prop) →
      Deriv (.ty G (.absurd e) (.proof P))
  | hinl {G e P Q} : Deriv (.ty G e (.proof P)) → Deriv (.ty G Q .prop) →
      Deriv (.ty G (.inl e) (.proof (.disj P Q)))
  | hinr {G e P Q} : Deriv (.ty G P .prop) → Deriv (.ty G e (.proof Q)) →
      Deriv (.ty G (.inr e) (.proof (.disj P Q)))
  | horE {G P Q R e f g} : Deriv (.ty G e (.proof (.disj P Q))) →
      Deriv (.ty (G.hyp P) f (.proof R)) → Deriv (.ty (G.hyp Q) g (.proof R)) →
      Deriv (.ty G (.orE e f g) (.proof R))
  | habsH {G P Q e} : Deriv (.ty G P .prop) → Deriv (.ty (G.hyp P) e (.proof Q)) →
      Deriv (.ty G (.absH e) (.proof (.imp P Q)))
  | huseH {G P Q e f} : Deriv (.ty G e (.proof (.imp P Q))) → Deriv (.ty G f (.proof P)) →
      Deriv (.ty G (.useH e f) (.proof Q))
  | habsP {G P e} : Deriv (.ty G.bp e (.proof P)) → Deriv (.ty G (.absP e) (.proof (.allP P)))
  | huseP {G P Q e} : Deriv (.ty G e (.proof (.allP P))) → Deriv (.ty G Q .prop) →
      Deriv (.ty G (.useP e Q) (.proof (.subP P Q)))
  | habsD {G a P e} : Deriv (.ty (G.bd a) e (.proof P)) →
      Deriv (.ty G (.absD a e) (.proof (.allD a P)))
  | huseD {G a P e x} : Deriv (.ty G e (.proof (.allD a P))) → Deriv (.ty G x (.data a)) →
      Deriv (.ty G (.useD e x) (.proof (.subD a P x)))
  | hexI {G a P x e} : Deriv (.ty G x (.data a)) → Deriv (.ty G e (.proof (.subD a P x))) →
      Deriv (.ty G (.exI x e) (.proof (.exD a P)))
  | hexE {G a P R e k} : Deriv (.ty G e (.proof (.exD a P))) →
      Deriv (.ty ((G.bd a).hyp P) k (.proof (.wkD R))) →
      Deriv (.ty G (.exE e k) (.proof R))
  | heqR {G a x} : Deriv (.ty G x (.data a)) → Deriv (.ty G (.eqR x) (.proof (.eqd a x x)))
  | heqE {G a P x y h e} : Deriv (.ty (G.bd a) P .prop) →
      Deriv (.ty G h (.proof (.eqd a x y))) → Deriv (.ty G e (.proof (.subD a P x))) →
      Deriv (.ty G (.eqE h e) (.proof (.subD a P y)))
  | hpx {G P Q f g} : Deriv (.ty G f (.proof (.imp P Q))) → Deriv (.ty G g (.proof (.imp Q P))) →
      Deriv (.ty G (.px f g) (.proof (.eqp P Q)))
  | hqs {G x y h} : Deriv (.ty G x (.data .bits)) → Deriv (.ty G y (.data .bits)) →
      Deriv (.ty G h (.proof (.eqd .bool (.fst x) (.fst y)))) →
      Deriv (.ty G (.qs x y h) (.proof (.eqd .quot (.mk x) (.mk y))))
  | hqi {G P k q} : Deriv (.ty (G.bd .quot) P .prop) →
      Deriv (.ty G k (.proof (.qMethod P))) → Deriv (.ty G q (.data .quot)) →
      Deriv (.ty G (.qi k q) (.proof (.subD .quot P q)))
  | conv {G e P Q} : Deriv (.ty G e (.proof P)) → Deriv (.eq G P Q .prop) →
      Deriv (.ty G e (.proof Q))
  | erefl {G e A} : Deriv (.ty G e A) → Deriv (.eq G e e A)
  | esym {G x y A} : Deriv (.eq G x y A) → Deriv (.eq G y x A)
  | etrans {G x y z A} : Deriv (.eq G x y A) → Deriv (.eq G y z A) → Deriv (.eq G x z A)
  | beta {G a b t x} : Deriv (.ty (G.bd a) t (.data b)) → Deriv (.ty G x (.data a)) →
      Deriv (.eq G (.ap a b (.lam a b t) x) (.subD a t x) (.data b))
  | iotaDT {G a t f} : Deriv (.ty G t (.data a)) → Deriv (.ty G f (.data a)) →
      Deriv (.eq G (.dif .tt t f) t (.data a))
  | iotaDF {G a t f} : Deriv (.ty G t (.data a)) → Deriv (.ty G f (.data a)) →
      Deriv (.eq G (.dif .ff t f) f (.data a))
  | iotaPT {G P Q} : Deriv (.ty G P .prop) → Deriv (.ty G Q .prop) →
      Deriv (.eq G (.pif .tt P Q) P .prop)
  | iotaPF {G P Q} : Deriv (.ty G P .prop) → Deriv (.ty G Q .prop) →
      Deriv (.eq G (.pif .ff P Q) Q .prop)
  | iotaQ {G b f h x} : Deriv (.ty G f (.data (.arr .bits b))) →
      Deriv (.ty G h (.proof (Respect b f))) → Deriv (.ty G x (.data .bits)) →
      Deriv (.eq G (.liftQ b f h (.mk x)) (.ap .bits b f x) (.data b))
  | irrel {G P x y} : Deriv (.ty G P .prop) → Deriv (.ty G x (.proof P)) →
      Deriv (.ty G y (.proof P)) → Deriv (.eq G x y (.proof P))
  | congAp {G a b f g x y} : Deriv (.eq G f g (.data (.arr a b))) →
      Deriv (.eq G x y (.data a)) → Deriv (.eq G (.ap a b f x) (.ap a b g y) (.data b))
  | congOr {G P Q R S} : Deriv (.eq G P Q .prop) → Deriv (.eq G R S .prop) →
      Deriv (.eq G (.disj P R) (.disj Q S) .prop)

def HasType (G : Ctx) (e : Expr) (A : Ty) : Prop := Deriv (.ty G e A)
def DefEq (G : Ctx) (x y : Expr) (A : Ty) : Prop := Deriv (.eq G x y A)

inductive WfCtx : Ctx → Prop where
  | empty : WfCtx Ctx.empty
  | bd {G a} : WfCtx G → WfCtx (G.bd a)
  | bp {G} : WfCtx G → WfCtx G.bp
  | hyp {G P} : WfCtx G → HasType G P .prop → WfCtx (G.hyp P)

inductive World where
  | root | left | right

def Reach : World → World → Prop
  | .root, _ => True
  | .left, .left => True
  | .right, .right => True
  | _, _ => False

theorem reachRefl (w : World) : Reach w w := by cases w <;> exact True.intro

theorem reachTrans {u v w : World} (h : Reach u v) (k : Reach v w) : Reach u w := by
  cases u <;> cases v <;> cases w <;> simp_all [Reach]

structure Diagram where
  X : World → Type
  toLeft : X .root → X .left
  toRight : X .root → X .right

def constantDiagram (A : Type) : Diagram := ⟨fun _ => A, id, id⟩

structure Open where
  holds : World → Prop
  mono : ∀ {u v}, Reach u v → holds u → holds v

def oc (P : Prop) : Open := ⟨fun _ => P, fun _ h => h⟩
def oo (P Q : Open) : Open :=
  ⟨fun w => P.holds w ∨ Q.holds w, fun h hp => hp.elim (fun p => Or.inl (P.mono h p)) (fun q => Or.inr (Q.mono h q))⟩
def oi (P Q : Open) : Open :=
  ⟨fun w => ∀ v, Reach w v → P.holds v → Q.holds v,
    fun h hp v k => hp v (reachTrans h k)⟩
def oa {α : Type} (F : α → Open) : Open :=
  ⟨fun w => ∀ a, (F a).holds w, fun h hw a => (F a).mono h (hw a)⟩
def oe {α : Type} (F : α → Open) : Open :=
  ⟨fun w => ∃ a, (F a).holds w, fun h ⟨a, ha⟩ => ⟨a, (F a).mono h ha⟩⟩
def oq (P Q : Open) : Open :=
  ⟨fun w => ∀ v, Reach w v → (P.holds v ↔ Q.holds v),
    fun h hp v k => hp v (reachTrans h k)⟩
def cut (w : World) (P : Open) : Open :=
  ⟨fun v => Reach w v ∧ P.holds v,
    fun h hp => ⟨reachTrans hp.1 h, P.mono h hp.2⟩⟩
def LocalProp (w : World) := {P : Open // ∀ v, P.holds v → Reach w v}
def propDiagram : Diagram :=
  ⟨LocalProp, fun P => ⟨cut .left P.val, fun _ h => h.1⟩,
              fun P => ⟨cut .right P.val, fun _ h => h.1⟩⟩

theorem local_propext {w : World} {P Q : Open} (h : (oq P Q).holds w) :
    (cut w P).holds = (cut w Q).holds := by
  funext v
  exact propext ⟨fun x => ⟨x.1, (h v x.1).mp x.2⟩,
                 fun x => ⟨x.1, (h v x.1).mpr x.2⟩⟩

abbrev Bits := Bool × Bool
def Rel (x y : Bits) : Prop := x.1 = y.1

def rep : Quot Rel → Bits :=
  Quot.lift (fun x => (x.1, false)) (fun _ _ h => congrArg (fun b : Bool => (b, false)) h)

theorem rep_lift {B : Type} (f : Bits → B) (h : ∀ x y, Rel x y → f x = f y) (q : Quot Rel) :
    f (rep q) = Quot.lift f h q :=
  Quot.ind (motive := fun z => f (rep z) = Quot.lift f h z)
    (fun x => h (x.1, false) x rfl) q

theorem quotient_collapses_second_bit :
    Quot.mk Rel (true, false) = Quot.mk Rel (true, true) := Quot.sound rfl

theorem quotient_separates_first_bit
    (h : Quot.mk Rel (false, false) = Quot.mk Rel (true, false)) : False := by
  have k : false = true := congrArg (fun q => (rep q).1) h
  cases k

def El : DT → Type
  | .bool => Bool
  | .bits => Bits
  | .quot => Quot Rel
  | .arr a b => El a → El b

def zeroD : (a : DT) → El a
  | .bool => false
  | .bits => (false, false)
  | .quot => Quot.mk Rel (false, false)
  | .arr _ b => fun _ => zeroD b

def coeD (a b : DT) (x : El a) : El b :=
  if h : a = b then cast (congrArg El h) x else zeroD b

@[simp] theorem coeSelf (a : DT) (x : El a) : coeD a a x = x := by simp [coeD]

abbrev DE := Nat → (a : DT) → El a
abbrev PE := Nat → Open

def put {α : Type} (x : α) (s : Nat → α) : Nat → α
  | 0 => x
  | n + 1 => s n

def pop {α : Type} (s : Nat → α) : Nat → α := fun n => s (n + 1)
def pushD (d : DE) (a : DT) (x : El a) : DE := put (fun b => coeD a b x) d

-- Incorrect tags have defaults in run. Good is the domain of the typed graph.
def run : Expr → (a : DT) → DE → El a
  | .v i, a, d => d i a
  | .tt, a, _ => coeD .bool a true
  | .ff, a, _ => coeD .bool a false
  | .pair x y, a, d => coeD .bits a (run x .bool d, run y .bool d)
  | .fst x, a, d => coeD .bool a (run x .bits d).1
  | .lam b c t, a, d => coeD (.arr b c) a (fun x => run t c (pushD d b x))
  | .ap b c f x, a, d => coeD c a (run f (.arr b c) d (run x b d))
  | .subD b t x, a, d => run t a (pushD d b (run x b d))
  | .wkD t, a, d => run t a (pop d)
  | .dif c t f, a, d => match run c .bool d with
      | true => run t a d
      | false => run f a d
  | .mk x, a, d => coeD .quot a (Quot.mk Rel (run x .bits d))
  | .liftQ b f _ q, a, d => coeD b a (run f (.arr .bits b) d (rep (run q .quot d)))
  | _, a, _ => zeroD a

def Good : Expr → DT → DE → Prop
  | .v _, _, _ => True
  | .tt, a, _ => a = .bool
  | .ff, a, _ => a = .bool
  | .pair x y, a, d => a = .bits ∧ Good x .bool d ∧ Good y .bool d
  | .fst x, a, d => a = .bool ∧ Good x .bits d
  | .lam b c t, a, d => a = .arr b c ∧ ∀ x, Good t c (pushD d b x)
  | .ap b c f x, a, d => a = c ∧ Good f (.arr b c) d ∧ Good x b d
  | .subD b t x, a, d => Good t a (pushD d b (run x b d)) ∧ Good x b d
  | .wkD t, a, d => Good t a (pop d)
  | .dif c t f, a, d => Good c .bool d ∧ Good t a d ∧ Good f a d
  | .mk x, a, d => a = .quot ∧ Good x .bits d
  | .liftQ b f _ q, a, d =>
      a = b ∧ Good f (.arr .bits b) d ∧ Good q .quot d ∧
        ∀ x y, Rel x y → run f (.arr .bits b) d x = run f (.arr .bits b) d y
  | _, _, _ => False

def InterpTm (e : Expr) (a : DT) (d : DE) (x : El a) : Prop :=
  Good e a d ∧ run e a d = x

theorem interpTm_unique {e a d x y} (hx : InterpTm e a d x) (hy : InterpTm e a d y) : x = y :=
  hx.2.symm.trans hy.2

theorem interp_lift_is_quot_lift {b f h q d} (hv : Good (.liftQ b f h q) b d) :
    ∃ r : ∀ x y, Rel x y → run f (.arr .bits b) d x = run f (.arr .bits b) d y,
      run (.liftQ b f h q) b d = Quot.lift (run f (.arr .bits b) d) r (run q .quot d) := by
  have r : ∀ x y, Rel x y → run f (.arr .bits b) d x = run f (.arr .bits b) d y := hv.2.2.2
  refine ⟨r, ?_⟩
  simp only [run, coeSelf]
  exact rep_lift _ r _

def valP : Expr → DE → PE → Open
  | .pv i, _, p => p i
  | .bot, _, _ => oc False
  | .disj P Q, d, p => oo (valP P d p) (valP Q d p)
  | .imp P Q, d, p => oi (valP P d p) (valP Q d p)
  | .allP P, d, p => oa (fun x : Open => valP P d (put x p))
  | .allD a P, d, p => oa (fun x : El a => valP P (pushD d a x) p)
  | .exD a P, d, p => oe (fun x : El a => valP P (pushD d a x) p)
  | .eqd a x y, d, _ => oc (run x a d = run y a d)
  | .eqp P Q, d, p => oq (valP P d p) (valP Q d p)
  | .pif c P Q, d, p => match run c .bool d with
      | true => valP P d p
      | false => valP Q d p
  | .subD a P x, d, p => valP P (pushD d a (run x a d)) p
  | .subP P Q, d, p => valP P d (put (valP Q d p) p)
  | .wkD P, d, p => valP P (pop d) p
  | .wkP P, d, p => valP P d (pop p)
  | .qMethod P, d, p => oa (fun x : Bits => valP P (pushD d .quot (Quot.mk Rel x)) p)
  | _, _, _ => oc False

def force (e : Expr) (d : DE) (p : PE) (w : World) : Prop := (valP e d p).holds w

def Sat (G : Ctx) (d : DE) (p : PE) (w : World) : Prop :=
  ∀ e, e ∈ G.hs → force e d p w

def InterpCtx (G : Ctx) (w : World) : Type := {s : DE × PE // Sat G s.1 s.2 w}

theorem satFuture {G d p u v} (h : Reach u v) (hs : Sat G d p u) : Sat G d p v :=
  fun e he => (valP e d p).mono h (hs e he)

def moveCtx {G u v} (h : Reach u v) (s : InterpCtx G u) : InterpCtx G v :=
  ⟨s.val, satFuture h s.property⟩

def contextDiagram (G : Ctx) : Diagram :=
  ⟨InterpCtx G, moveCtx True.intro, moveCtx True.intro⟩

theorem wfCtx_sound {G : Ctx} (_ : WfCtx G) :
    ∀ {u v}, Reach u v → InterpCtx G u → InterpCtx G v := fun h s => moveCtx h s

theorem satHyp {G d p w P} (hs : Sat G d p w) (hp : force P d p w) : Sat (G.hyp P) d p w := by
  intro e he
  change e ∈ P :: G.hs at he
  rcases List.mem_cons.mp he with h | h
  · cases h
    exact hp
  · exact hs e h

theorem satBD {G d p w} (hs : Sat G d p w) (a : DT) (x : El a) : Sat (G.bd a) (pushD d a x) p w := by
  intro e he
  change e ∈ G.hs.map Expr.wkD at he
  rcases List.mem_map.mp he with ⟨r, hr, h⟩
  cases h
  exact hs r hr

theorem satBP {G d p w} (hs : Sat G d p w) (x : Open) : Sat G.bp d (put x p) w := by
  intro e he
  change e ∈ G.hs.map Expr.wkP at he
  rcases List.mem_map.mp he with ⟨r, hr, h⟩
  cases h
  exact hs r hr

theorem respect_at {b f d p w} (hh : force (Respect b f) d p w) :
    ∀ x y, Rel x y → run f (.arr .bits b) d x = run f (.arr .bits b) d y := by
  intro x y hxy
  let dxy := pushD (pushD d .bits x) .bits y
  have e : run (.fst (.v 1)) .bool dxy = run (.fst (.v 0)) .bool dxy := by
    simpa only [dxy, run, pushD, put, coeSelf, Rel] using hxy
  have k := hh x y w (reachRefl w) e
  simpa only [force, valP, oc, run, coeSelf, pushD, put, pop] using k

def interpProof (_ : Expr) : Unit := ()

def SemTy (d : DE) (p : PE) (w : World) (e : Expr) : Ty → Prop
  | .data a => Good e a d
  | .prop => True
  | .proof P => force P d p w

def SemEq (d : DE) (p : PE) (w : World) (x y : Expr) : Ty → Prop
  | .data a => run x a d = run y a d
  | .prop => valP x d p = valP y d p
  | .proof P => force P d p w ∧ interpProof x = interpProof y

def Valid : Jud → Prop
  | .ty G e A => ∀ d p w, Sat G d p w → SemTy d p w e A
  | .eq G x y A => ∀ d p w, Sat G d p w → SemEq d p w x y A

-- One induction over the disjoint sum of typing and equality judgments.
theorem joint_sound {j : Jud} (h : Deriv j) : Valid j := by
  induction h with
  | dv _ => exact fun _ _ _ _ => True.intro
  | dt => exact fun _ _ _ _ => rfl
  | df => exact fun _ _ _ _ => rfl
  | dpair _ _ ix iy => exact fun d p w hs => ⟨rfl, ix d p w hs, iy d p w hs⟩
  | dfst _ ix => exact fun d p w hs => ⟨rfl, ix d p w hs⟩
  | @dlam G a b t _ it =>
    exact fun d p w hs => ⟨rfl, fun x => it (pushD d a x) p w (satBD hs a x)⟩
  | dap _ _ iF ix => exact fun d p w hs => ⟨rfl, iF d p w hs, ix d p w hs⟩
  | @dsub G a b t x _ _ it ix =>
    intro d p w hs
    exact ⟨it (pushD d a (run x a d)) p w (satBD hs a (run x a d)), ix d p w hs⟩
  | @dwk G a b x _ ix =>
    intro d p w hs
    apply ix (pop d) p w
    intro e he
    exact hs (.wkD e) (List.mem_map.mpr ⟨e, he, rfl⟩)
  | dif _ _ _ ic it iF => exact fun d p w hs => ⟨ic d p w hs, it d p w hs, iF d p w hs⟩
  | dmk _ ix => exact fun d p w hs => ⟨rfl, ix d p w hs⟩
  | @dlift G b f h q _ _ _ it ih iq =>
    intro d p w hs
    exact ⟨rfl, it d p w hs, iq d p w hs,
      respect_at (b := b) (f := f) (d := d) (p := p) (w := w) (ih d p w hs)⟩
  | pv _ => exact fun _ _ _ _ => True.intro
  | pbot => exact fun _ _ _ _ => True.intro
  | por _ _ _ _ => exact fun _ _ _ _ => True.intro
  | pimp _ _ _ _ => exact fun _ _ _ _ => True.intro
  | pallP _ _ => exact fun _ _ _ _ => True.intro
  | pallD _ _ => exact fun _ _ _ _ => True.intro
  | pexD _ _ => exact fun _ _ _ _ => True.intro
  | peqd _ _ _ _ => exact fun _ _ _ _ => True.intro
  | peqp _ _ _ _ => exact fun _ _ _ _ => True.intro
  | pif _ _ _ _ _ _ => exact fun _ _ _ _ => True.intro
  | psubD _ _ _ _ => exact fun _ _ _ _ => True.intro
  | psubP _ _ _ _ => exact fun _ _ _ _ => True.intro
  | pwkD _ _ => exact fun _ _ _ _ => True.intro
  | pwkP _ _ => exact fun _ _ _ _ => True.intro
  | pqMethod _ _ => exact fun _ _ _ _ => True.intro
  | hv h => exact fun _ _ _ hs => hs _ (Slot.mem h)
  | hbot _ _ ie _ => exact fun d p w hs => False.elim (ie d p w hs)
  | hinl _ _ ie _ => exact fun d p w hs => Or.inl (ie d p w hs)
  | hinr _ _ _ ie => exact fun d p w hs => Or.inr (ie d p w hs)
  | horE _ _ _ ie iF iG =>
    intro d p w hs
    rcases ie d p w hs with h | h
    · exact iF d p w (satHyp hs h)
    · exact iG d p w (satHyp hs h)
  | habsH _ _ _ ie =>
    exact fun d p w hs v hv hp => ie d p v (satHyp (satFuture hv hs) hp)
  | huseH _ _ ie iF => exact fun d p w hs => ie d p w hs w (reachRefl w) (iF d p w hs)
  | habsP _ ie => exact fun d p w hs x => ie d (put x p) w (satBP hs x)
  | @huseP G P Q e _ _ ie _ => exact fun d p w hs => ie d p w hs (valP Q d p)
  | @habsD G a P e _ ie => exact fun d p w hs x => ie (pushD d a x) p w (satBD hs a x)
  | @huseD G a P e x _ _ ie _ => exact fun d p w hs => ie d p w hs (run x a d)
  | @hexI G a P x e _ _ _ ie => exact fun d p w hs => ⟨run x a d, ie d p w hs⟩
  | @hexE G a P R e k _ _ ie ik =>
    intro d p w hs
    rcases ie d p w hs with ⟨x, hx⟩
    exact ik (pushD d a x) p w (satHyp (satBD hs a x) hx)
  | heqR _ _ => exact fun _ _ _ _ => rfl
  | @heqE G a P x y h e _ _ _ _ ih ie =>
    intro d p w hs
    have he : run x a d = run y a d := ih d p w hs
    have hx : force P (pushD d a (run x a d)) p w := ie d p w hs
    change force P (pushD d a (run y a d)) p w
    rw [← he]
    exact hx
  | hpx _ _ iF iG =>
    exact fun d p w hs v hv => ⟨iF d p w hs v hv, iG d p w hs v hv⟩
  | @hqs G x y h _ _ _ _ _ ih =>
    intro d p w hs
    have hh := ih d p w hs
    have r : Rel (run x .bits d) (run y .bits d) := by
      simpa only [SemTy, force, valP, oc, run, coeSelf, Rel] using hh
    simpa only [SemTy, force, valP, oc, run, coeSelf] using Quot.sound r
  | @hqi G P k q _ _ _ _ ik _ =>
    intro d p w hs
    have hm : ∀ x : Bits, force P (pushD d .quot (Quot.mk Rel x)) p w := ik d p w hs
    exact Quot.ind (motive := fun z => force P (pushD d .quot z) p w) hm (run q .quot d)
  | @conv G e P Q _ _ ie iq =>
    intro d p w hs
    have he : valP P d p = valP Q d p := iq d p w hs
    change (valP Q d p).holds w
    rw [← he]
    exact ie d p w hs
  | @erefl G e A _ ih =>
    intro d p w hs
    cases A with
    | data a => rfl
    | prop => rfl
    | proof P => exact ⟨ih d p w hs, rfl⟩
  | @esym G x y A _ ih =>
    intro d p w hs
    cases A with
    | data a => exact Eq.symm (ih d p w hs)
    | prop => exact Eq.symm (ih d p w hs)
    | proof P => exact ⟨(ih d p w hs).1, rfl⟩
  | @etrans G x y z A _ _ ix iy =>
    intro d p w hs
    cases A with
    | data a => exact Eq.trans (ix d p w hs) (iy d p w hs)
    | prop => exact Eq.trans (ix d p w hs) (iy d p w hs)
    | proof P => exact ⟨(ix d p w hs).1, rfl⟩
  | beta _ _ _ _ =>
    intro d p w hs
    simp only [SemEq, run, coeSelf]
  | iotaDT _ _ _ _ =>
    intro d p w hs
    simp only [SemEq, run, coeSelf]
  | iotaDF _ _ _ _ =>
    intro d p w hs
    simp only [SemEq, run, coeSelf]
  | iotaPT _ _ _ _ =>
    intro d p w hs
    simp only [SemEq, valP, run, coeSelf]
  | iotaPF _ _ _ _ =>
    intro d p w hs
    simp only [SemEq, valP, run, coeSelf]
  | @iotaQ G b f h x _ _ _ _ ih _ =>
    intro d p w hs
    have r := respect_at (b := b) (f := f) (d := d) (p := p) (w := w) (ih d p w hs)
    simp only [SemEq, run, coeSelf]
    exact r ((run x .bits d).1, false) (run x .bits d) rfl
  | irrel _ _ _ _ ix _ => exact fun d p w hs => ⟨ix d p w hs, rfl⟩
  | congAp _ _ iF ix =>
    intro d p w hs
    have hf := iF d p w hs
    have hx := ix d p w hs
    simp only [SemEq] at hf hx
    simp only [SemEq, run, coeSelf]
    rw [hf, hx]
  | congOr _ _ ix iy =>
    intro d p w hs
    have h1 := ix d p w hs
    have h2 := iy d p w hs
    simp only [SemEq] at h1 h2
    simp only [SemEq, valP]
    rw [h1, h2]

theorem hasType_sound {G e A} (h : HasType G e A) :
    ∀ d p w, Sat G d p w → SemTy d p w e A := joint_sound h

theorem defEq_sound {G x y A} (h : DefEq G x y A) :
    ∀ d p w, Sat G d p w → SemEq d p w x y A := joint_sound h

theorem data_graph_sound {G e a} (h : HasType G e (.data a))
    {d p w} (hs : Sat G d p w) : ∃ x, InterpTm e a d x :=
  ⟨run e a d, hasType_sound h d p w hs, rfl⟩

def neg (P : Expr) : Expr := .imp P .bot
def EM : Expr := .allP (.disj (.pv 0) (neg (.pv 0)))
def WLEM : Expr := .allP (.disj (neg (.pv 0)) (neg (neg (.pv 0))))

-- The two proposition binders give the rows at true and false, respectively.
def BoolComp : Expr :=
  .allP (.allP (.exD (.arr .bool .bool) (.allD .bool
    (.eqp (.pif (.v 0) (.pv 1) (.pv 0))
      (.eqd .bool (.ap .bool .bool (.v 1) (.v 0)) .tt)))))

theorem EM_formed : HasType Ctx.empty EM .prop := by
  unfold EM neg
  exact Deriv.pallP (Deriv.por (Deriv.pv (by decide)) (Deriv.pimp (Deriv.pv (by decide)) Deriv.pbot))

theorem WLEM_formed : HasType Ctx.empty WLEM .prop := by
  unfold WLEM neg
  exact Deriv.pallP (Deriv.por (Deriv.pimp (Deriv.pv (by decide)) Deriv.pbot)
    (Deriv.pimp (Deriv.pimp (Deriv.pv (by decide)) Deriv.pbot) Deriv.pbot))

theorem BoolComp_formed : HasType Ctx.empty BoolComp .prop := by
  unfold BoolComp
  exact Deriv.pallP (Deriv.pallP (Deriv.pexD (Deriv.pallD
    (Deriv.peqp (Deriv.pif (Deriv.dv Slot.here) (Deriv.pv (by decide)) (Deriv.pv (by decide)))
      (Deriv.peqd (Deriv.dap (Deriv.dv (Slot.next Slot.here)) (Deriv.dv Slot.here)) Deriv.dt)))))

def splitOpen : Open :=
  ⟨fun w => match w with
    | .left => True
    | _ => False,
   by
     intro u v h k
     cases u <;> cases v <;> simp_all [Reach]⟩

def d0 : DE := fun _ a => zeroD a
def p0 : PE := fun _ => oc False

theorem satEmpty (d : DE) (p : PE) (w : World) : Sat Ctx.empty d p w := by
  intro e he
  cases he

theorem no_EM {t : Expr} (ht : HasType Ctx.empty t (.proof EM)) : False := by
  have h : force EM d0 p0 .root := hasType_sound ht d0 p0 .root (satEmpty _ _ _)
  change ∀ P : Open, P.holds .root ∨ (∀ v, Reach .root v → P.holds v → False) at h
  rcases h splitOpen with hp | hn
  · exact hp
  · exact hn .left True.intro True.intro

theorem no_WLEM {t : Expr} (ht : HasType Ctx.empty t (.proof WLEM)) : False := by
  have h : force WLEM d0 p0 .root := hasType_sound ht d0 p0 .root (satEmpty _ _ _)
  change ∀ P : Open, (∀ v, Reach .root v → P.holds v → False) ∨
    (∀ v, Reach .root v → (∀ u, Reach v u → P.holds u → False) → False) at h
  rcases h splitOpen with hn | hnn
  · exact hn .left True.intro True.intro
  · apply hnn .right True.intro
    intro u hu hp
    cases u <;> simp_all [Reach, splitOpen]

theorem no_BoolComp {t : Expr} (ht : HasType Ctx.empty t (.proof BoolComp)) : False := by
  have h : force BoolComp d0 p0 .root := hasType_sound ht d0 p0 .root (satEmpty _ _ _)
  change ∀ P Q : Open, ∃ f : Bool → Bool, ∀ b : Bool, ∀ v, Reach .root v →
    ((match b with | true => P | false => Q).holds v ↔ f b = true) at h
  rcases h splitOpen splitOpen with ⟨f, hf⟩
  have hr := hf true .root True.intro
  have hl := hf true .left True.intro
  cases he : f true with
  | false =>
    have bad : f true = true := hl.mp True.intro
    rw [he] at bad
    cases bad
  | true => exact hr.mpr he

end ForkPacket

#print axioms ForkPacket.local_propext
#print axioms ForkPacket.rep_lift
#print axioms ForkPacket.quotient_collapses_second_bit
#print axioms ForkPacket.quotient_separates_first_bit
#print axioms ForkPacket.interpTm_unique
#print axioms ForkPacket.interp_lift_is_quot_lift
#print axioms ForkPacket.wfCtx_sound
#print axioms ForkPacket.joint_sound
#print axioms ForkPacket.hasType_sound
#print axioms ForkPacket.defEq_sound
#print axioms ForkPacket.data_graph_sound
#print axioms ForkPacket.no_EM
#print axioms ForkPacket.no_WLEM
#print axioms ForkPacket.no_BoolComp
````

## Host Verifications

- `host_lean4331_receipt.json`: `FAIL`

## Complete Record JSON

<!-- PFP_RECORD_JSON_START -->
````json
{
  "schema_version": "fugu.pfp-combined-record.v1",
  "authority_effect": "None",
  "record_id": "owe200_s1_openai_gpt62_sol",
  "record_kind": "symbol_game_run",
  "generation_id": 0,
  "prompt_id": "OWE200_SEED_01_FORK_DEFEQ_SOUNDNESS",
  "lineage": {
    "family_name": "owe200_fork_soundness_family",
    "generation_id": 0,
    "parents": [],
    "mutation_kind": "root_seed"
  },
  "source_files": [
    "fugu/runs/owe200_s1_openai_gpt62_sol/Candidate.lean",
    "fugu/runs/owe200_s1_openai_gpt62_sol/host_lean4331_receipt.json",
    "fugu/runs/owe200_s1_openai_gpt62_sol/raw_output.txt",
    "fugu/runs/owe200_s1_openai_gpt62_sol/receipt.json",
    "fugu/runs/owe200_s1_openai_gpt62_sol/rendered_prompt.json",
    "fugu/runs/owe200_s1_openai_gpt62_sol/response.json"
  ],
  "operads": {
    "mode": "operad_packet",
    "source_packet_yaml": "fugu/packets/owe200_seed_01_fork_defeq_soundness.yaml",
    "template": "templates/lean_soundness_operad.yaml",
    "licensed_operators": [
      "Op_fork_diagram_carrier: World = root | left | right with root -> left and root -> right; diagrams assign sets X_w and maps along root->left, root->right",
      "Op_relational_or_total_semantics: interpret contexts, types, and terms via total functions or functional relations so mutual induction over HasType and DefEq elaborates cleanly in Lean 4.33.1 without mutual-positivity errors",
      "Op_quot_functional_graph: represent quotient classes as equivalence-closed predicates and quotient lifts via single-valued functional graphs (as in ForkQuotient.lean) or quotient types in the metatheory using Quot.sound + propext only (zero Classical.choice)",
      "Op_defeq_validation: validate beta-conversion, Bool iota-conversion, Quot.lift iota-conversion on Quot.mk, Prop proof irrelevance (p ≡ q : P when P : Prop), congruence, and type conversion (t : A, A ≡ B => t : B)"
    ],
    "operad_layers": {
      "layer_0_environment": {
        "host_compiler": "Lean v4.33.1 (`import Init` only; `#print axioms` audited)",
        "allowed_metatheory_axioms": "At most `propext` and `Quot.sound` (NEVER `Classical.choice`)",
        "semantic_target": "Three-world fork diagram model (World = root | left | right)"
      },
      "layer_1_tree_skeleton": {
        "operators": [
          "s1 := Define raw de Bruijn `Expr` and choice-free typing + typed-equality inductive judgments (`WfCtx`, `HasType`, `DefEq`) covering `Prop`, `Type 0` (with `Prop : Type 0`), `Pi`/functions (with beta), `Bool` (with large elimination + iota), logical connectives (`False`, `Or`, `Exists` with Prop-only elimination, `Eq`), `Quot`/`Quot.mk`/`Quot.lift`/`Quot.ind` (with `Quot.lift` computation on `Quot.mk`), Prop proof irrelevance in `DefEq`, type conversion, and object-level constants `propext` and `Quot.sound`",
          "s2 := Define the three-world fork diagram interpretation of contexts, types (both `Prop` subdiagrams/Heyting truth values and `Type 0` set diagrams), and terms without `Classical.choice`",
          "s3 := Prove the Soundness Theorem in Lean 4.33.1 across `WfCtx`, `HasType`, and `DefEq` — explicitly validating every permitted derivation of typed equality (`DefEq`, including `Quot.lift` computation, beta, proof irrelevance, and substitution/conversion)",
          "s4 := Prove formal unprovability corollaries in Lean 4.33.1: no closed derivation in this choice-free fragment inhabits Excluded Middle (`EM`), Weak Excluded Middle (`WLEM`), or Boolean Comprehension (`BoolComp`), and emit `#print axioms` for each theorem"
        ]
      },
      "layer_2_congruence_ideals": [
        "IDEAL_COMPILES_LEAN_4_33_1: `lean.exe Candidate.lean` exits with code 0 and zero errors.",
        "IDEAL_AXIOM_AUDIT: `#print axioms` on every exported soundness and unprovability theorem lists no `Classical.choice` and no `sorryAx`.",
        "IDEAL_NONTRIVIAL_QUOT_DEFEQ: The object syntax and `DefEq` judgment genuinely include `Quot`, `Quot.mk`, `Quot.lift`, `Quot.sound`, `propext`, quotient computation `Quot.lift f h (Quot.mk r a) ≡ f a`, and `Prop` proof irrelevance — not a toy propositional logic without quotients or conversion."
      ]
    },
    "antibody_injections": [
      {
        "id": "AB_LEAN_01_NO_MATHLIB_ONLY_INIT",
        "rule": "File is compiled standalone with `lean.exe Candidate.lean` on Lean v4.33.1. Use `import Init` ONLY.\n"
      },
      {
        "id": "AB_LEAN_02_ZERO_CHOICE_ZERO_SORRY",
        "rule": "Never use `Classical.choice`, `Classical.choose`, `Classical.em`, `decide` on undecidable Props, `sorry`, or custom `axiom` declarations.\n"
      },
      {
        "id": "AB_LEAN_03_AVOID_DEPENDENT_MOTIVE_HEQ_HELL",
        "rule": "Naive dependent `Interp : HasType Γ t A → ...` defined simultaneously with `HasType`/`DefEq` fails Lean's kernel positivity/termination checker. Define raw de Bruijn syntax `Expr` first, define `HasType` and `DefEq` mutually (or stratified), and define semantics via a relational interpretation `InterpCtx`, `InterpTy`, `InterpTm` (proving functionality/uniqueness and soundness of both `HasType` and `DefEq` by mutual induction on the derivation trees!).\n"
      }
    ],
    "operators_used": [
      "Op_fork_diagram_carrier",
      "Op_relational_or_total_semantics",
      "Op_quot_functional_graph",
      "Op_defeq_validation"
    ],
    "intermediate_bindings": [],
    "congruence_checks": [],
    "invariant_witnesses": [],
    "candidate_antibodies_mined": [
      "Use one induction over tagged typing and equality judgments, with syntax and derivations defined before denotations. Do not recurse into a Type-valued interpretation indexed by a proof of typing.",
      "A total interpreter with fallback values is not enough for quotient soundness. Put the relation-respect condition in the domain of the typed graph and check that evaluation agrees with the metatheoretic quotient lift on that domain.",
      "Interpret propositional equality on the entire future of the current world. Agreement at the current world alone does not support the fork interpretation of propositional extensionality.",
      "Do not use a countervaluation for the restricted proof layer to infer nonderivability after adding a universe, dependent type conversion, or general quotient formation."
    ]
  },
  "prompt": {
    "packet_id": "OWE200_SEED_01_FORK_DEFEQ_SOUNDNESS",
    "system_prompt": "Policy: SPK-001 | AuthorityEffect: None\nYou are a restrained SymSys type-theory and Lean 4 kernel engineer operating under policy SPK-001. Your candidate Lean 4 file will be compiled directly by Lean v4.33.1 (`import Init` only, no Mathlib) and audited via `#print axioms`.\n\nCore Rules:\n1. AuthorityEffect is None: only the host Lean 4.33.1 compiler and axiom audit certify.\n2. Lean 4.33.1 standalone constraint: start with `import Init` ONLY (do NOT import Mathlib, Std, or external packages).\n3. Zero-choice & zero-sorry gate: NO `sorry`, NO `admit`, NO user `axiom` declarations, and NO use of `Classical.choice`, `Classical.em`, `Classical.propDecidable`, or `byContradiction` anywhere in the file. `propext` and `Quot.sound` (and `funext`) in the metatheory are allowed.\n4. End the Lean file with `#print axioms` on every main soundness and unprovability theorem.\n5. Claim discipline: state explicitly what fragment of syntax/conversion is covered and what remains outside the fragment. Avoid hype words (proves, guarantees, mathematically verifies, fundamentally, impossible, universal, flawless, perfectly, clearly, obviously, simply, merely).\n6. Respect every entry in antibody_injections as a hard compiler/soundness failure mode to avoid.\n7. Return ONLY a single JSON object matching the attached JSON schema.\n\nLicensed Operators:\n- Op_fork_diagram_carrier: World = root | left | right with root -> left and root -> right; diagrams assign sets X_w and maps along root->left, root->right\n- Op_relational_or_total_semantics: interpret contexts, types, and terms via total functions or functional relations so mutual induction over HasType and DefEq elaborates cleanly in Lean 4.33.1 without mutual-positivity errors\n- Op_quot_functional_graph: represent quotient classes as equivalence-closed predicates and quotient lifts via single-valued functional graphs (as in ForkQuotient.lean) or quotient types in the metatheory using Quot.sound + propext only (zero Classical.choice)\n- Op_defeq_validation: validate beta-conversion, Bool iota-conversion, Quot.lift iota-conversion on Quot.mk, Prop proof irrelevance (p ≡ q : P when P : Prop), congruence, and type conversion (t : A, A ≡ B => t : B)\n\nAntibody Injections (Forbidden Decoys / Failure Modes):\n- [AB_LEAN_01_NO_MATHLIB_ONLY_INIT] File is compiled standalone with `lean.exe Candidate.lean` on Lean v4.33.1. Use `import Init` ONLY.\n\n- [AB_LEAN_02_ZERO_CHOICE_ZERO_SORRY] Never use `Classical.choice`, `Classical.choose`, `Classical.em`, `decide` on undecidable Props, `sorry`, or custom `axiom` declarations.\n\n- [AB_LEAN_03_AVOID_DEPENDENT_MOTIVE_HEQ_HELL] Naive dependent `Interp : HasType Γ t A → ...` defined simultaneously with `HasType`/`DefEq` fails Lean's kernel positivity/termination checker. Define raw de Bruijn syntax `Expr` first, define `HasType` and `DefEq` mutually (or stratified), and define semantics via a relational interpretation `InterpCtx`, `InterpTy`, `InterpTm` (proving functionality/uniqueness and soundness of both `HasType` and `DefEq` by mutual induction on the derivation trees!).",
    "user_prompt": "Packet ID: OWE200_SEED_01_FORK_DEFEQ_SOUNDNESS\n\nOperad Wireframe Layers:\nlayer_0_environment:\n  host_compiler: Lean v4.33.1 (`import Init` only; `#print axioms` audited)\n  allowed_metatheory_axioms: At most `propext` and `Quot.sound` (NEVER `Classical.choice`)\n  semantic_target: Three-world fork diagram model (World = root | left | right)\nlayer_1_tree_skeleton:\n  operators:\n  - 's1 := Define raw de Bruijn `Expr` and choice-free typing + typed-equality inductive\n    judgments (`WfCtx`, `HasType`, `DefEq`) covering `Prop`, `Type 0` (with `Prop\n    : Type 0`), `Pi`/functions (with beta), `Bool` (with large elimination + iota),\n    logical connectives (`False`, `Or`, `Exists` with Prop-only elimination, `Eq`),\n    `Quot`/`Quot.mk`/`Quot.lift`/`Quot.ind` (with `Quot.lift` computation on `Quot.mk`),\n    Prop proof irrelevance in `DefEq`, type conversion, and object-level constants\n    `propext` and `Quot.sound`'\n  - s2 := Define the three-world fork diagram interpretation of contexts, types (both\n    `Prop` subdiagrams/Heyting truth values and `Type 0` set diagrams), and terms\n    without `Classical.choice`\n  - \"s3 := Prove the Soundness Theorem in Lean 4.33.1 across `WfCtx`, `HasType`, and\\\n    \\ `DefEq` \\u2014 explicitly validating every permitted derivation of typed equality\\\n    \\ (`DefEq`, including `Quot.lift` computation, beta, proof irrelevance, and substitution/conversion)\"\n  - 's4 := Prove formal unprovability corollaries in Lean 4.33.1: no closed derivation\n    in this choice-free fragment inhabits Excluded Middle (`EM`), Weak Excluded Middle\n    (`WLEM`), or Boolean Comprehension (`BoolComp`), and emit `#print axioms` for\n    each theorem'\nlayer_2_congruence_ideals:\n- 'IDEAL_COMPILES_LEAN_4_33_1: `lean.exe Candidate.lean` exits with code 0 and zero\n  errors.'\n- 'IDEAL_AXIOM_AUDIT: `#print axioms` on every exported soundness and unprovability\n  theorem lists no `Classical.choice` and no `sorryAx`.'\n- \"IDEAL_NONTRIVIAL_QUOT_DEFEQ: The object syntax and `DefEq` judgment genuinely include\\\n  \\ `Quot`, `Quot.mk`, `Quot.lift`, `Quot.sound`, `propext`, quotient computation\\\n  \\ `Quot.lift f h (Quot.mk r a) \\u2261 f a`, and `Prop` proof irrelevance \\u2014\\\n  \\ not a toy propositional logic without quotients or conversion.\"\n\nSeed Task:\nIn `dag/derivations/01_pregenesis/owe_200`, `ForkQuotient.lean` already shows that quotient lifting commutes with substitution for split set-valued families over the three-world fork, but OWE-200 still owes a syntactic soundness transfer showing that every permitted derivation of typing and **typed definitional equality** in a precise choice-free Lean fragment (with `propext` and `Quot.sound` included and `Classical.choice` excluded) is valid in the fork model.\n\nWrite one complete, self-contained Lean 4.33.1 file (`import Init` only) in `lean_code` that:\n1. Formalizes a concrete de Bruijn choice-free dependent type theory fragment (`Expr`, `WfCtx`, `HasType`, `DefEq`) containing `Prop`, `Type 0` (`Prop : Type 0`), dependent `Pi` (with beta `DefEq` and substitution), `Bool` (with large elimination into `Type 0` and `Prop` + iota `DefEq`), `False`, `Or`, `Exists` (`Prop`-elimination only), `Eq`, `Quot` / `Quot.mk` / `Quot.lift` / `Quot.ind` (with `Quot.lift` iota `DefEq` on `Quot.mk`), `Prop` proof-irrelevance `DefEq`, conversion rule, and object axioms `propext` and `Quot.sound`.\n2. Interprets contexts, types, and terms in the three-world fork model and proves soundness of **both `HasType` and `DefEq`** (using zero `Classical.choice` in the metatheory).\n3. Proves in Lean that the closed object-language statements of `EM`, `WLEM`, and `BoolComp` (at `X = Unit` or `Bool`) have **no** closed `HasType [] t ...` derivation in this fragment, and prints `#print axioms` for the soundness and unprovability theorems.\n4. Names in `first_omitted_judgment` the first Lean 4.33.1 typing/conversion feature still outside this fragment.",
    "response_schema": {
      "name": "spk001_lean4331_soundness_packet",
      "strict": true,
      "schema": {
        "type": "object",
        "additionalProperties": false,
        "required": [
          "derived_under_policy",
          "authority_effect",
          "prompt_family_id",
          "generation_id",
          "status",
          "operators_used",
          "fragment_covered",
          "first_omitted_judgment",
          "lean_code",
          "expected_theorems",
          "candidate_antibodies_mined",
          "self_grade",
          "best_three_next_moves"
        ],
        "properties": {
          "derived_under_policy": {
            "type": "string",
            "enum": [
              "SPK-001"
            ]
          },
          "authority_effect": {
            "type": "string",
            "enum": [
              "None"
            ]
          },
          "prompt_family_id": {
            "type": "string"
          },
          "generation_id": {
            "type": "integer"
          },
          "status": {
            "type": "string",
            "enum": [
              "DERIVED",
              "OBSTRUCTED",
              "TYPED_REFUSAL"
            ]
          },
          "operators_used": {
            "type": "array",
            "items": {
              "type": "string"
            }
          },
          "fragment_covered": {
            "type": "array",
            "items": {
              "type": "string"
            }
          },
          "first_omitted_judgment": {
            "type": "string"
          },
          "lean_code": {
            "type": "string"
          },
          "expected_theorems": {
            "type": "array",
            "items": {
              "type": "string"
            }
          },
          "candidate_antibodies_mined": {
            "type": "array",
            "items": {
              "type": "string"
            }
          },
          "self_grade": {
            "type": "object",
            "additionalProperties": false,
            "required": [
              "evidence_level",
              "narrowest_defensible_claim",
              "weakest_step",
              "seed_allows_refutation"
            ],
            "properties": {
              "evidence_level": {
                "type": "string",
                "enum": [
                  "F0",
                  "F1",
                  "F2",
                  "F3"
                ]
              },
              "narrowest_defensible_claim": {
                "type": "string"
              },
              "weakest_step": {
                "type": "string"
              },
              "seed_allows_refutation": {
                "type": "boolean"
              }
            }
          },
          "best_three_next_moves": {
            "type": "array",
            "items": {
              "type": "string"
            }
          }
        }
      }
    }
  },
  "response": {
    "status": "completed",
    "parsed": {
      "derived_under_policy": "SPK-001",
      "authority_effect": "None",
      "prompt_family_id": "OWE200_SEED_01_FORK_DEFEQ_SOUNDNESS",
      "generation_id": 1,
      "status": "OBSTRUCTED",
      "operators_used": [
        "Op_fork_diagram_carrier",
        "Op_relational_or_total_semantics",
        "Op_quot_functional_graph",
        "Op_defeq_validation"
      ],
      "fragment_covered": [
        "A standalone candidate for a restricted calculus with separate de Bruijn indices for data, propositions, and hypotheses. The data types are Bool, pairs of Booleans, simple arrows, and a fixed quotient of Boolean pairs by equality of the first component. There is no object universe of data types.",
        "The joint typing and equality induction covers simple-function beta with explicit substitution, Boolean iota at data and proposition types, application and disjunction congruence, quotient-lift iota, proof irrelevance, and conversion between definitionally equal propositions.",
        "The proof layer includes implication, quantification over propositions and data, False, Or, Exists with proposition-only elimination, data equality with proposition-only transport, applied propext, and soundness and proposition-only induction for the fixed quotient.",
        "The fork counterexamples target the closed EM and WLEM formulas and the two-entry presentation of Boolean comprehension on Bool. The three nonderivability statements are scoped to this restricted calculus, not to the requested Lean fragment."
      ],
      "first_omitted_judgment": "HasType [] Prop (Type 0). Prop is a judgmental sort here, not a term inhabiting an object universe. Consequently the candidate does not cover universe-valued motives, general dependent Pi and conversion at dependent types, or Quot formation from a context-dependent carrier and relation.",
      "lean_code": "import Init\n\nnamespace ForkPacket\n\ninductive DT where\n  | bool | bits | quot\n  | arr : DT → DT → DT\n  deriving DecidableEq\n\ninductive Expr where\n  | v : Nat → Expr\n  | tt | ff\n  | pair : Expr → Expr → Expr\n  | fst : Expr → Expr\n  | lam : DT → DT → Expr → Expr\n  | ap : DT → DT → Expr → Expr → Expr\n  | dif : Expr → Expr → Expr → Expr\n  | subD : DT → Expr → Expr → Expr\n  | wkD : Expr → Expr\n  | mk : Expr → Expr\n  | liftQ : DT → Expr → Expr → Expr → Expr\n  | pv : Nat → Expr\n  | bot\n  | disj : Expr → Expr → Expr\n  | imp : Expr → Expr → Expr\n  | allP : Expr → Expr\n  | allD : DT → Expr → Expr\n  | exD : DT → Expr → Expr\n  | eqd : DT → Expr → Expr → Expr\n  | eqp : Expr → Expr → Expr\n  | pif : Expr → Expr → Expr → Expr\n  | subP : Expr → Expr → Expr\n  | wkP : Expr → Expr\n  | qMethod : Expr → Expr\n  | hv : Nat → Expr\n  | absurd : Expr → Expr\n  | inl : Expr → Expr\n  | inr : Expr → Expr\n  | orE : Expr → Expr → Expr → Expr\n  | absH : Expr → Expr\n  | useH : Expr → Expr → Expr\n  | absP : Expr → Expr\n  | useP : Expr → Expr → Expr\n  | absD : DT → Expr → Expr\n  | useD : Expr → Expr → Expr\n  | exI : Expr → Expr → Expr\n  | exE : Expr → Expr → Expr\n  | eqR : Expr → Expr\n  | eqE : Expr → Expr → Expr\n  | px : Expr → Expr → Expr\n  | qs : Expr → Expr → Expr → Expr\n  | qi : Expr → Expr → Expr\n\ninductive Ty where\n  | data : DT → Ty\n  | prop : Ty\n  | proof : Expr → Ty\n\nstructure Ctx where\n  ds : List DT\n  np : Nat\n  hs : List Expr\n\ndef Ctx.empty : Ctx := ⟨[], 0, []⟩\ndef Ctx.bd (G : Ctx) (a : DT) : Ctx := ⟨a :: G.ds, G.np, G.hs.map Expr.wkD⟩\ndef Ctx.bp (G : Ctx) : Ctx := ⟨G.ds, G.np + 1, G.hs.map Expr.wkP⟩\ndef Ctx.hyp (G : Ctx) (P : Expr) : Ctx := ⟨G.ds, G.np, P :: G.hs⟩\n\ninductive Slot {α : Type} : List α → Nat → α → Prop where\n  | here {x xs} : Slot (x :: xs) 0 x\n  | next {y xs i x} : Slot xs i x → Slot (y :: xs) (i + 1) x\n\ntheorem Slot.mem {α : Type} {xs : List α} {i : Nat} {x : α}\n    (h : Slot xs i x) : x ∈ xs := by\n  induction h with\n  | here => simp\n  | next _ ih => exact List.mem_cons.mpr (Or.inr ih)\n\ndef Respect (b : DT) (f : Expr) : Expr :=\n  .allD .bits (.allD .bits\n    (.imp (.eqd .bool (.fst (.v 1)) (.fst (.v 0)))\n      (.eqd b (.ap .bits b (.wkD (.wkD f)) (.v 1))\n              (.ap .bits b (.wkD (.wkD f)) (.v 0)))))\n\ninductive Jud where\n  | ty : Ctx → Expr → Ty → Jud\n  | eq : Ctx → Expr → Expr → Ty → Jud\n\ninductive Deriv : Jud → Prop where\n  | dv {G i a} : Slot G.ds i a → Deriv (.ty G (.v i) (.data a))\n  | dt {G} : Deriv (.ty G .tt (.data .bool))\n  | df {G} : Deriv (.ty G .ff (.data .bool))\n  | dpair {G x y} : Deriv (.ty G x (.data .bool)) → Deriv (.ty G y (.data .bool)) →\n      Deriv (.ty G (.pair x y) (.data .bits))\n  | dfst {G x} : Deriv (.ty G x (.data .bits)) → Deriv (.ty G (.fst x) (.data .bool))\n  | dlam {G a b t} : Deriv (.ty (G.bd a) t (.data b)) →\n      Deriv (.ty G (.lam a b t) (.data (.arr a b)))\n  | dap {G a b f x} : Deriv (.ty G f (.data (.arr a b))) → Deriv (.ty G x (.data a)) →\n      Deriv (.ty G (.ap a b f x) (.data b))\n  | dsub {G a b t x} : Deriv (.ty (G.bd a) t (.data b)) → Deriv (.ty G x (.data a)) →\n      Deriv (.ty G (.subD a t x) (.data b))\n  | dwk {G a b x} : Deriv (.ty G x (.data b)) → Deriv (.ty (G.bd a) (.wkD x) (.data b))\n  | dif {G a c t f} : Deriv (.ty G c (.data .bool)) →\n      Deriv (.ty G t (.data a)) → Deriv (.ty G f (.data a)) →\n      Deriv (.ty G (.dif c t f) (.data a))\n  | dmk {G x} : Deriv (.ty G x (.data .bits)) → Deriv (.ty G (.mk x) (.data .quot))\n  | dlift {G b f h q} : Deriv (.ty G f (.data (.arr .bits b))) →\n      Deriv (.ty G h (.proof (Respect b f))) → Deriv (.ty G q (.data .quot)) →\n      Deriv (.ty G (.liftQ b f h q) (.data b))\n  | pv {G i} : i < G.np → Deriv (.ty G (.pv i) .prop)\n  | pbot {G} : Deriv (.ty G .bot .prop)\n  | por {G P Q} : Deriv (.ty G P .prop) → Deriv (.ty G Q .prop) →\n      Deriv (.ty G (.disj P Q) .prop)\n  | pimp {G P Q} : Deriv (.ty G P .prop) → Deriv (.ty G Q .prop) →\n      Deriv (.ty G (.imp P Q) .prop)\n  | pallP {G P} : Deriv (.ty G.bp P .prop) → Deriv (.ty G (.allP P) .prop)\n  | pallD {G a P} : Deriv (.ty (G.bd a) P .prop) → Deriv (.ty G (.allD a P) .prop)\n  | pexD {G a P} : Deriv (.ty (G.bd a) P .prop) → Deriv (.ty G (.exD a P) .prop)\n  | peqd {G a x y} : Deriv (.ty G x (.data a)) → Deriv (.ty G y (.data a)) →\n      Deriv (.ty G (.eqd a x y) .prop)\n  | peqp {G P Q} : Deriv (.ty G P .prop) → Deriv (.ty G Q .prop) →\n      Deriv (.ty G (.eqp P Q) .prop)\n  | pif {G c P Q} : Deriv (.ty G c (.data .bool)) → Deriv (.ty G P .prop) →\n      Deriv (.ty G Q .prop) → Deriv (.ty G (.pif c P Q) .prop)\n  | psubD {G a P x} : Deriv (.ty (G.bd a) P .prop) → Deriv (.ty G x (.data a)) →\n      Deriv (.ty G (.subD a P x) .prop)\n  | psubP {G P Q} : Deriv (.ty G.bp P .prop) → Deriv (.ty G Q .prop) →\n      Deriv (.ty G (.subP P Q) .prop)\n  | pwkD {G a P} : Deriv (.ty G P .prop) → Deriv (.ty (G.bd a) (.wkD P) .prop)\n  | pwkP {G P} : Deriv (.ty G P .prop) → Deriv (.ty G.bp (.wkP P) .prop)\n  | pqMethod {G P} : Deriv (.ty (G.bd .quot) P .prop) → Deriv (.ty G (.qMethod P) .prop)\n  | hv {G i P} : Slot G.hs i P → Deriv (.ty G (.hv i) (.proof P))\n  | hbot {G e P} : Deriv (.ty G e (.proof .bot)) → Deriv (.ty G P .prop) →\n      Deriv (.ty G (.absurd e) (.proof P))\n  | hinl {G e P Q} : Deriv (.ty G e (.proof P)) → Deriv (.ty G Q .prop) →\n      Deriv (.ty G (.inl e) (.proof (.disj P Q)))\n  | hinr {G e P Q} : Deriv (.ty G P .prop) → Deriv (.ty G e (.proof Q)) →\n      Deriv (.ty G (.inr e) (.proof (.disj P Q)))\n  | horE {G P Q R e f g} : Deriv (.ty G e (.proof (.disj P Q))) →\n      Deriv (.ty (G.hyp P) f (.proof R)) → Deriv (.ty (G.hyp Q) g (.proof R)) →\n      Deriv (.ty G (.orE e f g) (.proof R))\n  | habsH {G P Q e} : Deriv (.ty G P .prop) → Deriv (.ty (G.hyp P) e (.proof Q)) →\n      Deriv (.ty G (.absH e) (.proof (.imp P Q)))\n  | huseH {G P Q e f} : Deriv (.ty G e (.proof (.imp P Q))) → Deriv (.ty G f (.proof P)) →\n      Deriv (.ty G (.useH e f) (.proof Q))\n  | habsP {G P e} : Deriv (.ty G.bp e (.proof P)) → Deriv (.ty G (.absP e) (.proof (.allP P)))\n  | huseP {G P Q e} : Deriv (.ty G e (.proof (.allP P))) → Deriv (.ty G Q .prop) →\n      Deriv (.ty G (.useP e Q) (.proof (.subP P Q)))\n  | habsD {G a P e} : Deriv (.ty (G.bd a) e (.proof P)) →\n      Deriv (.ty G (.absD a e) (.proof (.allD a P)))\n  | huseD {G a P e x} : Deriv (.ty G e (.proof (.allD a P))) → Deriv (.ty G x (.data a)) →\n      Deriv (.ty G (.useD e x) (.proof (.subD a P x)))\n  | hexI {G a P x e} : Deriv (.ty G x (.data a)) → Deriv (.ty G e (.proof (.subD a P x))) →\n      Deriv (.ty G (.exI x e) (.proof (.exD a P)))\n  | hexE {G a P R e k} : Deriv (.ty G e (.proof (.exD a P))) →\n      Deriv (.ty ((G.bd a).hyp P) k (.proof (.wkD R))) →\n      Deriv (.ty G (.exE e k) (.proof R))\n  | heqR {G a x} : Deriv (.ty G x (.data a)) → Deriv (.ty G (.eqR x) (.proof (.eqd a x x)))\n  | heqE {G a P x y h e} : Deriv (.ty (G.bd a) P .prop) →\n      Deriv (.ty G h (.proof (.eqd a x y))) → Deriv (.ty G e (.proof (.subD a P x))) →\n      Deriv (.ty G (.eqE h e) (.proof (.subD a P y)))\n  | hpx {G P Q f g} : Deriv (.ty G f (.proof (.imp P Q))) → Deriv (.ty G g (.proof (.imp Q P))) →\n      Deriv (.ty G (.px f g) (.proof (.eqp P Q)))\n  | hqs {G x y h} : Deriv (.ty G x (.data .bits)) → Deriv (.ty G y (.data .bits)) →\n      Deriv (.ty G h (.proof (.eqd .bool (.fst x) (.fst y)))) →\n      Deriv (.ty G (.qs x y h) (.proof (.eqd .quot (.mk x) (.mk y))))\n  | hqi {G P k q} : Deriv (.ty (G.bd .quot) P .prop) →\n      Deriv (.ty G k (.proof (.qMethod P))) → Deriv (.ty G q (.data .quot)) →\n      Deriv (.ty G (.qi k q) (.proof (.subD .quot P q)))\n  | conv {G e P Q} : Deriv (.ty G e (.proof P)) → Deriv (.eq G P Q .prop) →\n      Deriv (.ty G e (.proof Q))\n  | erefl {G e A} : Deriv (.ty G e A) → Deriv (.eq G e e A)\n  | esym {G x y A} : Deriv (.eq G x y A) → Deriv (.eq G y x A)\n  | etrans {G x y z A} : Deriv (.eq G x y A) → Deriv (.eq G y z A) → Deriv (.eq G x z A)\n  | beta {G a b t x} : Deriv (.ty (G.bd a) t (.data b)) → Deriv (.ty G x (.data a)) →\n      Deriv (.eq G (.ap a b (.lam a b t) x) (.subD a t x) (.data b))\n  | iotaDT {G a t f} : Deriv (.ty G t (.data a)) → Deriv (.ty G f (.data a)) →\n      Deriv (.eq G (.dif .tt t f) t (.data a))\n  | iotaDF {G a t f} : Deriv (.ty G t (.data a)) → Deriv (.ty G f (.data a)) →\n      Deriv (.eq G (.dif .ff t f) f (.data a))\n  | iotaPT {G P Q} : Deriv (.ty G P .prop) → Deriv (.ty G Q .prop) →\n      Deriv (.eq G (.pif .tt P Q) P .prop)\n  | iotaPF {G P Q} : Deriv (.ty G P .prop) → Deriv (.ty G Q .prop) →\n      Deriv (.eq G (.pif .ff P Q) Q .prop)\n  | iotaQ {G b f h x} : Deriv (.ty G f (.data (.arr .bits b))) →\n      Deriv (.ty G h (.proof (Respect b f))) → Deriv (.ty G x (.data .bits)) →\n      Deriv (.eq G (.liftQ b f h (.mk x)) (.ap .bits b f x) (.data b))\n  | irrel {G P x y} : Deriv (.ty G P .prop) → Deriv (.ty G x (.proof P)) →\n      Deriv (.ty G y (.proof P)) → Deriv (.eq G x y (.proof P))\n  | congAp {G a b f g x y} : Deriv (.eq G f g (.data (.arr a b))) →\n      Deriv (.eq G x y (.data a)) → Deriv (.eq G (.ap a b f x) (.ap a b g y) (.data b))\n  | congOr {G P Q R S} : Deriv (.eq G P Q .prop) → Deriv (.eq G R S .prop) →\n      Deriv (.eq G (.disj P R) (.disj Q S) .prop)\n\ndef HasType (G : Ctx) (e : Expr) (A : Ty) : Prop := Deriv (.ty G e A)\ndef DefEq (G : Ctx) (x y : Expr) (A : Ty) : Prop := Deriv (.eq G x y A)\n\ninductive WfCtx : Ctx → Prop where\n  | empty : WfCtx Ctx.empty\n  | bd {G a} : WfCtx G → WfCtx (G.bd a)\n  | bp {G} : WfCtx G → WfCtx G.bp\n  | hyp {G P} : WfCtx G → HasType G P .prop → WfCtx (G.hyp P)\n\ninductive World where\n  | root | left | right\n\ndef Reach : World → World → Prop\n  | .root, _ => True\n  | .left, .left => True\n  | .right, .right => True\n  | _, _ => False\n\ntheorem reachRefl (w : World) : Reach w w := by cases w <;> exact True.intro\n\ntheorem reachTrans {u v w : World} (h : Reach u v) (k : Reach v w) : Reach u w := by\n  cases u <;> cases v <;> cases w <;> simp_all [Reach]\n\nstructure Diagram where\n  X : World → Type\n  toLeft : X .root → X .left\n  toRight : X .root → X .right\n\ndef constantDiagram (A : Type) : Diagram := ⟨fun _ => A, id, id⟩\n\nstructure Open where\n  holds : World → Prop\n  mono : ∀ {u v}, Reach u v → holds u → holds v\n\ndef oc (P : Prop) : Open := ⟨fun _ => P, fun _ h => h⟩\ndef oo (P Q : Open) : Open :=\n  ⟨fun w => P.holds w ∨ Q.holds w, fun h hp => hp.elim (fun p => Or.inl (P.mono h p)) (fun q => Or.inr (Q.mono h q))⟩\ndef oi (P Q : Open) : Open :=\n  ⟨fun w => ∀ v, Reach w v → P.holds v → Q.holds v,\n    fun h hp v k => hp v (reachTrans h k)⟩\ndef oa {α : Type} (F : α → Open) : Open :=\n  ⟨fun w => ∀ a, (F a).holds w, fun h hw a => (F a).mono h (hw a)⟩\ndef oe {α : Type} (F : α → Open) : Open :=\n  ⟨fun w => ∃ a, (F a).holds w, fun h ⟨a, ha⟩ => ⟨a, (F a).mono h ha⟩⟩\ndef oq (P Q : Open) : Open :=\n  ⟨fun w => ∀ v, Reach w v → (P.holds v ↔ Q.holds v),\n    fun h hp v k => hp v (reachTrans h k)⟩\ndef cut (w : World) (P : Open) : Open :=\n  ⟨fun v => Reach w v ∧ P.holds v,\n    fun h hp => ⟨reachTrans hp.1 h, P.mono h hp.2⟩⟩\ndef LocalProp (w : World) := {P : Open // ∀ v, P.holds v → Reach w v}\ndef propDiagram : Diagram :=\n  ⟨LocalProp, fun P => ⟨cut .left P.val, fun _ h => h.1⟩,\n              fun P => ⟨cut .right P.val, fun _ h => h.1⟩⟩\n\ntheorem local_propext {w : World} {P Q : Open} (h : (oq P Q).holds w) :\n    (cut w P).holds = (cut w Q).holds := by\n  funext v\n  exact propext ⟨fun x => ⟨x.1, (h v x.1).mp x.2⟩,\n                 fun x => ⟨x.1, (h v x.1).mpr x.2⟩⟩\n\nabbrev Bits := Bool × Bool\ndef Rel (x y : Bits) : Prop := x.1 = y.1\n\ndef rep : Quot Rel → Bits :=\n  Quot.lift (fun x => (x.1, false)) (fun _ _ h => congrArg (fun b : Bool => (b, false)) h)\n\ntheorem rep_lift {B : Type} (f : Bits → B) (h : ∀ x y, Rel x y → f x = f y) (q : Quot Rel) :\n    f (rep q) = Quot.lift f h q :=\n  Quot.ind (motive := fun z => f (rep z) = Quot.lift f h z)\n    (fun x => h (x.1, false) x rfl) q\n\ntheorem quotient_collapses_second_bit :\n    Quot.mk Rel (true, false) = Quot.mk Rel (true, true) := Quot.sound rfl\n\ntheorem quotient_separates_first_bit\n    (h : Quot.mk Rel (false, false) = Quot.mk Rel (true, false)) : False := by\n  have k : false = true := congrArg (fun q => (rep q).1) h\n  cases k\n\ndef El : DT → Type\n  | .bool => Bool\n  | .bits => Bits\n  | .quot => Quot Rel\n  | .arr a b => El a → El b\n\ndef zeroD : (a : DT) → El a\n  | .bool => false\n  | .bits => (false, false)\n  | .quot => Quot.mk Rel (false, false)\n  | .arr _ b => fun _ => zeroD b\n\ndef coeD (a b : DT) (x : El a) : El b :=\n  if h : a = b then cast (congrArg El h) x else zeroD b\n\n@[simp] theorem coeSelf (a : DT) (x : El a) : coeD a a x = x := by simp [coeD]\n\nabbrev DE := Nat → (a : DT) → El a\nabbrev PE := Nat → Open\n\ndef put {α : Type} (x : α) (s : Nat → α) : Nat → α\n  | 0 => x\n  | n + 1 => s n\n\ndef pop {α : Type} (s : Nat → α) : Nat → α := fun n => s (n + 1)\ndef pushD (d : DE) (a : DT) (x : El a) : DE := put (fun b => coeD a b x) d\n\n-- Incorrect tags have defaults in run. Good is the domain of the typed graph.\ndef run : Expr → (a : DT) → DE → El a\n  | .v i, a, d => d i a\n  | .tt, a, _ => coeD .bool a true\n  | .ff, a, _ => coeD .bool a false\n  | .pair x y, a, d => coeD .bits a (run x .bool d, run y .bool d)\n  | .fst x, a, d => coeD .bool a (run x .bits d).1\n  | .lam b c t, a, d => coeD (.arr b c) a (fun x => run t c (pushD d b x))\n  | .ap b c f x, a, d => coeD c a (run f (.arr b c) d (run x b d))\n  | .subD b t x, a, d => run t a (pushD d b (run x b d))\n  | .wkD t, a, d => run t a (pop d)\n  | .dif c t f, a, d => match run c .bool d with\n      | true => run t a d\n      | false => run f a d\n  | .mk x, a, d => coeD .quot a (Quot.mk Rel (run x .bits d))\n  | .liftQ b f _ q, a, d => coeD b a (run f (.arr .bits b) d (rep (run q .quot d)))\n  | _, a, _ => zeroD a\n\ndef Good : Expr → DT → DE → Prop\n  | .v _, _, _ => True\n  | .tt, a, _ => a = .bool\n  | .ff, a, _ => a = .bool\n  | .pair x y, a, d => a = .bits ∧ Good x .bool d ∧ Good y .bool d\n  | .fst x, a, d => a = .bool ∧ Good x .bits d\n  | .lam b c t, a, d => a = .arr b c ∧ ∀ x, Good t c (pushD d b x)\n  | .ap b c f x, a, d => a = c ∧ Good f (.arr b c) d ∧ Good x b d\n  | .subD b t x, a, d => Good t a (pushD d b (run x b d)) ∧ Good x b d\n  | .wkD t, a, d => Good t a (pop d)\n  | .dif c t f, a, d => Good c .bool d ∧ Good t a d ∧ Good f a d\n  | .mk x, a, d => a = .quot ∧ Good x .bits d\n  | .liftQ b f _ q, a, d =>\n      a = b ∧ Good f (.arr .bits b) d ∧ Good q .quot d ∧\n        ∀ x y, Rel x y → run f (.arr .bits b) d x = run f (.arr .bits b) d y\n  | _, _, _ => False\n\ndef InterpTm (e : Expr) (a : DT) (d : DE) (x : El a) : Prop :=\n  Good e a d ∧ run e a d = x\n\ntheorem interpTm_unique {e a d x y} (hx : InterpTm e a d x) (hy : InterpTm e a d y) : x = y :=\n  hx.2.symm.trans hy.2\n\ntheorem interp_lift_is_quot_lift {b f h q d} (hv : Good (.liftQ b f h q) b d) :\n    ∃ r : ∀ x y, Rel x y → run f (.arr .bits b) d x = run f (.arr .bits b) d y,\n      run (.liftQ b f h q) b d = Quot.lift (run f (.arr .bits b) d) r (run q .quot d) := by\n  have r : ∀ x y, Rel x y → run f (.arr .bits b) d x = run f (.arr .bits b) d y := hv.2.2.2\n  refine ⟨r, ?_⟩\n  simp only [run, coeSelf]\n  exact rep_lift _ r _\n\ndef valP : Expr → DE → PE → Open\n  | .pv i, _, p => p i\n  | .bot, _, _ => oc False\n  | .disj P Q, d, p => oo (valP P d p) (valP Q d p)\n  | .imp P Q, d, p => oi (valP P d p) (valP Q d p)\n  | .allP P, d, p => oa (fun x : Open => valP P d (put x p))\n  | .allD a P, d, p => oa (fun x : El a => valP P (pushD d a x) p)\n  | .exD a P, d, p => oe (fun x : El a => valP P (pushD d a x) p)\n  | .eqd a x y, d, _ => oc (run x a d = run y a d)\n  | .eqp P Q, d, p => oq (valP P d p) (valP Q d p)\n  | .pif c P Q, d, p => match run c .bool d with\n      | true => valP P d p\n      | false => valP Q d p\n  | .subD a P x, d, p => valP P (pushD d a (run x a d)) p\n  | .subP P Q, d, p => valP P d (put (valP Q d p) p)\n  | .wkD P, d, p => valP P (pop d) p\n  | .wkP P, d, p => valP P d (pop p)\n  | .qMethod P, d, p => oa (fun x : Bits => valP P (pushD d .quot (Quot.mk Rel x)) p)\n  | _, _, _ => oc False\n\ndef force (e : Expr) (d : DE) (p : PE) (w : World) : Prop := (valP e d p).holds w\n\ndef Sat (G : Ctx) (d : DE) (p : PE) (w : World) : Prop :=\n  ∀ e, e ∈ G.hs → force e d p w\n\ndef InterpCtx (G : Ctx) (w : World) : Type := {s : DE × PE // Sat G s.1 s.2 w}\n\ntheorem satFuture {G d p u v} (h : Reach u v) (hs : Sat G d p u) : Sat G d p v :=\n  fun e he => (valP e d p).mono h (hs e he)\n\ndef moveCtx {G u v} (h : Reach u v) (s : InterpCtx G u) : InterpCtx G v :=\n  ⟨s.val, satFuture h s.property⟩\n\ndef contextDiagram (G : Ctx) : Diagram :=\n  ⟨InterpCtx G, moveCtx True.intro, moveCtx True.intro⟩\n\ntheorem wfCtx_sound {G : Ctx} (_ : WfCtx G) :\n    ∀ {u v}, Reach u v → InterpCtx G u → InterpCtx G v := fun h s => moveCtx h s\n\ntheorem satHyp {G d p w P} (hs : Sat G d p w) (hp : force P d p w) : Sat (G.hyp P) d p w := by\n  intro e he\n  change e ∈ P :: G.hs at he\n  rcases List.mem_cons.mp he with h | h\n  · cases h\n    exact hp\n  · exact hs e h\n\ntheorem satBD {G d p w} (hs : Sat G d p w) (a : DT) (x : El a) : Sat (G.bd a) (pushD d a x) p w := by\n  intro e he\n  change e ∈ G.hs.map Expr.wkD at he\n  rcases List.mem_map.mp he with ⟨r, hr, h⟩\n  cases h\n  exact hs r hr\n\ntheorem satBP {G d p w} (hs : Sat G d p w) (x : Open) : Sat G.bp d (put x p) w := by\n  intro e he\n  change e ∈ G.hs.map Expr.wkP at he\n  rcases List.mem_map.mp he with ⟨r, hr, h⟩\n  cases h\n  exact hs r hr\n\ntheorem respect_at {b f d p w} (hh : force (Respect b f) d p w) :\n    ∀ x y, Rel x y → run f (.arr .bits b) d x = run f (.arr .bits b) d y := by\n  intro x y hxy\n  let dxy := pushD (pushD d .bits x) .bits y\n  have e : run (.fst (.v 1)) .bool dxy = run (.fst (.v 0)) .bool dxy := by\n    simpa only [dxy, run, pushD, put, coeSelf, Rel] using hxy\n  have k := hh x y w (reachRefl w) e\n  simpa only [force, valP, oc, run, coeSelf, pushD, put, pop] using k\n\ndef interpProof (_ : Expr) : Unit := ()\n\ndef SemTy (d : DE) (p : PE) (w : World) (e : Expr) : Ty → Prop\n  | .data a => Good e a d\n  | .prop => True\n  | .proof P => force P d p w\n\ndef SemEq (d : DE) (p : PE) (w : World) (x y : Expr) : Ty → Prop\n  | .data a => run x a d = run y a d\n  | .prop => valP x d p = valP y d p\n  | .proof P => force P d p w ∧ interpProof x = interpProof y\n\ndef Valid : Jud → Prop\n  | .ty G e A => ∀ d p w, Sat G d p w → SemTy d p w e A\n  | .eq G x y A => ∀ d p w, Sat G d p w → SemEq d p w x y A\n\n-- One induction over the disjoint sum of typing and equality judgments.\ntheorem joint_sound {j : Jud} (h : Deriv j) : Valid j := by\n  induction h with\n  | dv _ => exact fun _ _ _ _ => True.intro\n  | dt => exact fun _ _ _ _ => rfl\n  | df => exact fun _ _ _ _ => rfl\n  | dpair _ _ ix iy => exact fun d p w hs => ⟨rfl, ix d p w hs, iy d p w hs⟩\n  | dfst _ ix => exact fun d p w hs => ⟨rfl, ix d p w hs⟩\n  | @dlam G a b t _ it =>\n    exact fun d p w hs => ⟨rfl, fun x => it (pushD d a x) p w (satBD hs a x)⟩\n  | dap _ _ iF ix => exact fun d p w hs => ⟨rfl, iF d p w hs, ix d p w hs⟩\n  | @dsub G a b t x _ _ it ix =>\n    intro d p w hs\n    exact ⟨it (pushD d a (run x a d)) p w (satBD hs a (run x a d)), ix d p w hs⟩\n  | @dwk G a b x _ ix =>\n    intro d p w hs\n    apply ix (pop d) p w\n    intro e he\n    exact hs (.wkD e) (List.mem_map.mpr ⟨e, he, rfl⟩)\n  | dif _ _ _ ic it iF => exact fun d p w hs => ⟨ic d p w hs, it d p w hs, iF d p w hs⟩\n  | dmk _ ix => exact fun d p w hs => ⟨rfl, ix d p w hs⟩\n  | @dlift G b f h q _ _ _ it ih iq =>\n    intro d p w hs\n    exact ⟨rfl, it d p w hs, iq d p w hs,\n      respect_at (b := b) (f := f) (d := d) (p := p) (w := w) (ih d p w hs)⟩\n  | pv _ => exact fun _ _ _ _ => True.intro\n  | pbot => exact fun _ _ _ _ => True.intro\n  | por _ _ _ _ => exact fun _ _ _ _ => True.intro\n  | pimp _ _ _ _ => exact fun _ _ _ _ => True.intro\n  | pallP _ _ => exact fun _ _ _ _ => True.intro\n  | pallD _ _ => exact fun _ _ _ _ => True.intro\n  | pexD _ _ => exact fun _ _ _ _ => True.intro\n  | peqd _ _ _ _ => exact fun _ _ _ _ => True.intro\n  | peqp _ _ _ _ => exact fun _ _ _ _ => True.intro\n  | pif _ _ _ _ _ _ => exact fun _ _ _ _ => True.intro\n  | psubD _ _ _ _ => exact fun _ _ _ _ => True.intro\n  | psubP _ _ _ _ => exact fun _ _ _ _ => True.intro\n  | pwkD _ _ => exact fun _ _ _ _ => True.intro\n  | pwkP _ _ => exact fun _ _ _ _ => True.intro\n  | pqMethod _ _ => exact fun _ _ _ _ => True.intro\n  | hv h => exact fun _ _ _ hs => hs _ (Slot.mem h)\n  | hbot _ _ ie _ => exact fun d p w hs => False.elim (ie d p w hs)\n  | hinl _ _ ie _ => exact fun d p w hs => Or.inl (ie d p w hs)\n  | hinr _ _ _ ie => exact fun d p w hs => Or.inr (ie d p w hs)\n  | horE _ _ _ ie iF iG =>\n    intro d p w hs\n    rcases ie d p w hs with h | h\n    · exact iF d p w (satHyp hs h)\n    · exact iG d p w (satHyp hs h)\n  | habsH _ _ _ ie =>\n    exact fun d p w hs v hv hp => ie d p v (satHyp (satFuture hv hs) hp)\n  | huseH _ _ ie iF => exact fun d p w hs => ie d p w hs w (reachRefl w) (iF d p w hs)\n  | habsP _ ie => exact fun d p w hs x => ie d (put x p) w (satBP hs x)\n  | @huseP G P Q e _ _ ie _ => exact fun d p w hs => ie d p w hs (valP Q d p)\n  | @habsD G a P e _ ie => exact fun d p w hs x => ie (pushD d a x) p w (satBD hs a x)\n  | @huseD G a P e x _ _ ie _ => exact fun d p w hs => ie d p w hs (run x a d)\n  | @hexI G a P x e _ _ _ ie => exact fun d p w hs => ⟨run x a d, ie d p w hs⟩\n  | @hexE G a P R e k _ _ ie ik =>\n    intro d p w hs\n    rcases ie d p w hs with ⟨x, hx⟩\n    exact ik (pushD d a x) p w (satHyp (satBD hs a x) hx)\n  | heqR _ _ => exact fun _ _ _ _ => rfl\n  | @heqE G a P x y h e _ _ _ _ ih ie =>\n    intro d p w hs\n    have he : run x a d = run y a d := ih d p w hs\n    have hx : force P (pushD d a (run x a d)) p w := ie d p w hs\n    change force P (pushD d a (run y a d)) p w\n    rw [← he]\n    exact hx\n  | hpx _ _ iF iG =>\n    exact fun d p w hs v hv => ⟨iF d p w hs v hv, iG d p w hs v hv⟩\n  | @hqs G x y h _ _ _ _ _ ih =>\n    intro d p w hs\n    have hh := ih d p w hs\n    have r : Rel (run x .bits d) (run y .bits d) := by\n      simpa only [SemTy, force, valP, oc, run, coeSelf, Rel] using hh\n    simpa only [SemTy, force, valP, oc, run, coeSelf] using Quot.sound r\n  | @hqi G P k q _ _ _ _ ik _ =>\n    intro d p w hs\n    have hm : ∀ x : Bits, force P (pushD d .quot (Quot.mk Rel x)) p w := ik d p w hs\n    exact Quot.ind (motive := fun z => force P (pushD d .quot z) p w) hm (run q .quot d)\n  | @conv G e P Q _ _ ie iq =>\n    intro d p w hs\n    have he : valP P d p = valP Q d p := iq d p w hs\n    change (valP Q d p).holds w\n    rw [← he]\n    exact ie d p w hs\n  | @erefl G e A _ ih =>\n    intro d p w hs\n    cases A with\n    | data a => rfl\n    | prop => rfl\n    | proof P => exact ⟨ih d p w hs, rfl⟩\n  | @esym G x y A _ ih =>\n    intro d p w hs\n    cases A with\n    | data a => exact Eq.symm (ih d p w hs)\n    | prop => exact Eq.symm (ih d p w hs)\n    | proof P => exact ⟨(ih d p w hs).1, rfl⟩\n  | @etrans G x y z A _ _ ix iy =>\n    intro d p w hs\n    cases A with\n    | data a => exact Eq.trans (ix d p w hs) (iy d p w hs)\n    | prop => exact Eq.trans (ix d p w hs) (iy d p w hs)\n    | proof P => exact ⟨(ix d p w hs).1, rfl⟩\n  | beta _ _ _ _ =>\n    intro d p w hs\n    simp only [SemEq, run, coeSelf]\n  | iotaDT _ _ _ _ =>\n    intro d p w hs\n    simp only [SemEq, run, coeSelf]\n  | iotaDF _ _ _ _ =>\n    intro d p w hs\n    simp only [SemEq, run, coeSelf]\n  | iotaPT _ _ _ _ =>\n    intro d p w hs\n    simp only [SemEq, valP, run, coeSelf]\n  | iotaPF _ _ _ _ =>\n    intro d p w hs\n    simp only [SemEq, valP, run, coeSelf]\n  | @iotaQ G b f h x _ _ _ _ ih _ =>\n    intro d p w hs\n    have r := respect_at (b := b) (f := f) (d := d) (p := p) (w := w) (ih d p w hs)\n    simp only [SemEq, run, coeSelf]\n    exact r ((run x .bits d).1, false) (run x .bits d) rfl\n  | irrel _ _ _ _ ix _ => exact fun d p w hs => ⟨ix d p w hs, rfl⟩\n  | congAp _ _ iF ix =>\n    intro d p w hs\n    have hf := iF d p w hs\n    have hx := ix d p w hs\n    simp only [SemEq] at hf hx\n    simp only [SemEq, run, coeSelf]\n    rw [hf, hx]\n  | congOr _ _ ix iy =>\n    intro d p w hs\n    have h1 := ix d p w hs\n    have h2 := iy d p w hs\n    simp only [SemEq] at h1 h2\n    simp only [SemEq, valP]\n    rw [h1, h2]\n\ntheorem hasType_sound {G e A} (h : HasType G e A) :\n    ∀ d p w, Sat G d p w → SemTy d p w e A := joint_sound h\n\ntheorem defEq_sound {G x y A} (h : DefEq G x y A) :\n    ∀ d p w, Sat G d p w → SemEq d p w x y A := joint_sound h\n\ntheorem data_graph_sound {G e a} (h : HasType G e (.data a))\n    {d p w} (hs : Sat G d p w) : ∃ x, InterpTm e a d x :=\n  ⟨run e a d, hasType_sound h d p w hs, rfl⟩\n\ndef neg (P : Expr) : Expr := .imp P .bot\ndef EM : Expr := .allP (.disj (.pv 0) (neg (.pv 0)))\ndef WLEM : Expr := .allP (.disj (neg (.pv 0)) (neg (neg (.pv 0))))\n\n-- The two proposition binders give the rows at true and false, respectively.\ndef BoolComp : Expr :=\n  .allP (.allP (.exD (.arr .bool .bool) (.allD .bool\n    (.eqp (.pif (.v 0) (.pv 1) (.pv 0))\n      (.eqd .bool (.ap .bool .bool (.v 1) (.v 0)) .tt)))))\n\ntheorem EM_formed : HasType Ctx.empty EM .prop := by\n  unfold EM neg\n  exact Deriv.pallP (Deriv.por (Deriv.pv (by decide)) (Deriv.pimp (Deriv.pv (by decide)) Deriv.pbot))\n\ntheorem WLEM_formed : HasType Ctx.empty WLEM .prop := by\n  unfold WLEM neg\n  exact Deriv.pallP (Deriv.por (Deriv.pimp (Deriv.pv (by decide)) Deriv.pbot)\n    (Deriv.pimp (Deriv.pimp (Deriv.pv (by decide)) Deriv.pbot) Deriv.pbot))\n\ntheorem BoolComp_formed : HasType Ctx.empty BoolComp .prop := by\n  unfold BoolComp\n  exact Deriv.pallP (Deriv.pallP (Deriv.pexD (Deriv.pallD\n    (Deriv.peqp (Deriv.pif (Deriv.dv Slot.here) (Deriv.pv (by decide)) (Deriv.pv (by decide)))\n      (Deriv.peqd (Deriv.dap (Deriv.dv (Slot.next Slot.here)) (Deriv.dv Slot.here)) Deriv.dt)))))\n\ndef splitOpen : Open :=\n  ⟨fun w => match w with\n    | .left => True\n    | _ => False,\n   by\n     intro u v h k\n     cases u <;> cases v <;> simp_all [Reach]⟩\n\ndef d0 : DE := fun _ a => zeroD a\ndef p0 : PE := fun _ => oc False\n\ntheorem satEmpty (d : DE) (p : PE) (w : World) : Sat Ctx.empty d p w := by\n  intro e he\n  cases he\n\ntheorem no_EM {t : Expr} (ht : HasType Ctx.empty t (.proof EM)) : False := by\n  have h : force EM d0 p0 .root := hasType_sound ht d0 p0 .root (satEmpty _ _ _)\n  change ∀ P : Open, P.holds .root ∨ (∀ v, Reach .root v → P.holds v → False) at h\n  rcases h splitOpen with hp | hn\n  · exact hp\n  · exact hn .left True.intro True.intro\n\ntheorem no_WLEM {t : Expr} (ht : HasType Ctx.empty t (.proof WLEM)) : False := by\n  have h : force WLEM d0 p0 .root := hasType_sound ht d0 p0 .root (satEmpty _ _ _)\n  change ∀ P : Open, (∀ v, Reach .root v → P.holds v → False) ∨\n    (∀ v, Reach .root v → (∀ u, Reach v u → P.holds u → False) → False) at h\n  rcases h splitOpen with hn | hnn\n  · exact hn .left True.intro True.intro\n  · apply hnn .right True.intro\n    intro u hu hp\n    cases u <;> simp_all [Reach, splitOpen]\n\ntheorem no_BoolComp {t : Expr} (ht : HasType Ctx.empty t (.proof BoolComp)) : False := by\n  have h : force BoolComp d0 p0 .root := hasType_sound ht d0 p0 .root (satEmpty _ _ _)\n  change ∀ P Q : Open, ∃ f : Bool → Bool, ∀ b : Bool, ∀ v, Reach .root v →\n    ((match b with | true => P | false => Q).holds v ↔ f b = true) at h\n  rcases h splitOpen splitOpen with ⟨f, hf⟩\n  have hr := hf true .root True.intro\n  have hl := hf true .left True.intro\n  cases he : f true with\n  | false =>\n    have bad : f true = true := hl.mp True.intro\n    rw [he] at bad\n    cases bad\n  | true => exact hr.mpr he\n\nend ForkPacket\n\n#print axioms ForkPacket.local_propext\n#print axioms ForkPacket.rep_lift\n#print axioms ForkPacket.quotient_collapses_second_bit\n#print axioms ForkPacket.quotient_separates_first_bit\n#print axioms ForkPacket.interpTm_unique\n#print axioms ForkPacket.interp_lift_is_quot_lift\n#print axioms ForkPacket.wfCtx_sound\n#print axioms ForkPacket.joint_sound\n#print axioms ForkPacket.hasType_sound\n#print axioms ForkPacket.defEq_sound\n#print axioms ForkPacket.data_graph_sound\n#print axioms ForkPacket.no_EM\n#print axioms ForkPacket.no_WLEM\n#print axioms ForkPacket.no_BoolComp\n",
      "expected_theorems": [
        "ForkPacket.local_propext",
        "ForkPacket.rep_lift",
        "ForkPacket.interp_lift_is_quot_lift",
        "ForkPacket.wfCtx_sound",
        "ForkPacket.joint_sound",
        "ForkPacket.hasType_sound",
        "ForkPacket.defEq_sound",
        "ForkPacket.data_graph_sound",
        "ForkPacket.EM_formed",
        "ForkPacket.WLEM_formed",
        "ForkPacket.BoolComp_formed",
        "ForkPacket.no_EM",
        "ForkPacket.no_WLEM",
        "ForkPacket.no_BoolComp"
      ],
      "candidate_antibodies_mined": [
        "Use one induction over tagged typing and equality judgments, with syntax and derivations defined before denotations. Do not recurse into a Type-valued interpretation indexed by a proof of typing.",
        "A total interpreter with fallback values is not enough for quotient soundness. Put the relation-respect condition in the domain of the typed graph and check that evaluation agrees with the metatheoretic quotient lift on that domain.",
        "Interpret propositional equality on the entire future of the current world. Agreement at the current world alone does not support the fork interpretation of propositional extensionality.",
        "Do not use a countervaluation for the restricted proof layer to infer nonderivability after adding a universe, dependent type conversion, or general quotient formation."
      ],
      "self_grade": {
        "evidence_level": "F0",
        "narrowest_defensible_claim": "An uncompiled, self-contained candidate for a restricted fork soundness transfer with an actual quotient and typed conversion. Neither a Lean 4.33.1 build nor an axiom audit was observed. The full OWE-200 transfer remains open in this packet.",
        "weakest_step": "The file does not interpret an object universe or dependent data families. Within the candidate, the definitional reductions used for explicit substitution and the generated induction cases are the first places to check on the target compiler.",
        "seed_allows_refutation": true
      },
      "best_three_next_moves": [
        "Compile the exact file with Lean 4.33.1 and record the first diagnostic or the complete axiom audit before treating any candidate theorem as checked.",
        "Introduce a universe of small fork families with explicit reindexing and a decoding operation, then validate Prop : Type 0 and dependent Pi substitution and conversion before extending the nonderivability claims.",
        "Replace the fixed quotient with relation-indexed quotient families; connect the existing semantic substitution result to the syntactic lift and induction judgments and rerun the soundness induction and audits."
      ]
    },
    "raw_output": "{\n  \"derived_under_policy\": \"SPK-001\",\n  \"authority_effect\": \"None\",\n  \"prompt_family_id\": \"OWE200_SEED_01_FORK_DEFEQ_SOUNDNESS\",\n  \"generation_id\": 1,\n  \"status\": \"OBSTRUCTED\",\n  \"operators_used\": [\n    \"Op_fork_diagram_carrier\",\n    \"Op_relational_or_total_semantics\",\n    \"Op_quot_functional_graph\",\n    \"Op_defeq_validation\"\n  ],\n  \"fragment_covered\": [\n    \"A standalone candidate for a restricted calculus with separate de Bruijn indices for data, propositions, and hypotheses. The data types are Bool, pairs of Booleans, simple arrows, and a fixed quotient of Boolean pairs by equality of the first component. There is no object universe of data types.\",\n    \"The joint typing and equality induction covers simple-function beta with explicit substitution, Boolean iota at data and proposition types, application and disjunction congruence, quotient-lift iota, proof irrelevance, and conversion between definitionally equal propositions.\",\n    \"The proof layer includes implication, quantification over propositions and data, False, Or, Exists with proposition-only elimination, data equality with proposition-only transport, applied propext, and soundness and proposition-only induction for the fixed quotient.\",\n    \"The fork counterexamples target the closed EM and WLEM formulas and the two-entry presentation of Boolean comprehension on Bool. The three nonderivability statements are scoped to this restricted calculus, not to the requested Lean fragment.\"\n  ],\n  \"first_omitted_judgment\": \"HasType [] Prop (Type 0). Prop is a judgmental sort here, not a term inhabiting an object universe. Consequently the candidate does not cover universe-valued motives, general dependent Pi and conversion at dependent types, or Quot formation from a context-dependent carrier and relation.\",\n  \"lean_code\": \"import Init\\n\\nnamespace ForkPacket\\n\\ninductive DT where\\n  | bool | bits | quot\\n  | arr : DT → DT → DT\\n  deriving DecidableEq\\n\\ninductive Expr where\\n  | v : Nat → Expr\\n  | tt | ff\\n  | pair : Expr → Expr → Expr\\n  | fst : Expr → Expr\\n  | lam : DT → DT → Expr → Expr\\n  | ap : DT → DT → Expr → Expr → Expr\\n  | dif : Expr → Expr → Expr → Expr\\n  | subD : DT → Expr → Expr → Expr\\n  | wkD : Expr → Expr\\n  | mk : Expr → Expr\\n  | liftQ : DT → Expr → Expr → Expr → Expr\\n  | pv : Nat → Expr\\n  | bot\\n  | disj : Expr → Expr → Expr\\n  | imp : Expr → Expr → Expr\\n  | allP : Expr → Expr\\n  | allD : DT → Expr → Expr\\n  | exD : DT → Expr → Expr\\n  | eqd : DT → Expr → Expr → Expr\\n  | eqp : Expr → Expr → Expr\\n  | pif : Expr → Expr → Expr → Expr\\n  | subP : Expr → Expr → Expr\\n  | wkP : Expr → Expr\\n  | qMethod : Expr → Expr\\n  | hv : Nat → Expr\\n  | absurd : Expr → Expr\\n  | inl : Expr → Expr\\n  | inr : Expr → Expr\\n  | orE : Expr → Expr → Expr → Expr\\n  | absH : Expr → Expr\\n  | useH : Expr → Expr → Expr\\n  | absP : Expr → Expr\\n  | useP : Expr → Expr → Expr\\n  | absD : DT → Expr → Expr\\n  | useD : Expr → Expr → Expr\\n  | exI : Expr → Expr → Expr\\n  | exE : Expr → Expr → Expr\\n  | eqR : Expr → Expr\\n  | eqE : Expr → Expr → Expr\\n  | px : Expr → Expr → Expr\\n  | qs : Expr → Expr → Expr → Expr\\n  | qi : Expr → Expr → Expr\\n\\ninductive Ty where\\n  | data : DT → Ty\\n  | prop : Ty\\n  | proof : Expr → Ty\\n\\nstructure Ctx where\\n  ds : List DT\\n  np : Nat\\n  hs : List Expr\\n\\ndef Ctx.empty : Ctx := ⟨[], 0, []⟩\\ndef Ctx.bd (G : Ctx) (a : DT) : Ctx := ⟨a :: G.ds, G.np, G.hs.map Expr.wkD⟩\\ndef Ctx.bp (G : Ctx) : Ctx := ⟨G.ds, G.np + 1, G.hs.map Expr.wkP⟩\\ndef Ctx.hyp (G : Ctx) (P : Expr) : Ctx := ⟨G.ds, G.np, P :: G.hs⟩\\n\\ninductive Slot {α : Type} : List α → Nat → α → Prop where\\n  | here {x xs} : Slot (x :: xs) 0 x\\n  | next {y xs i x} : Slot xs i x → Slot (y :: xs) (i + 1) x\\n\\ntheorem Slot.mem {α : Type} {xs : List α} {i : Nat} {x : α}\\n    (h : Slot xs i x) : x ∈ xs := by\\n  induction h with\\n  | here => simp\\n  | next _ ih => exact List.mem_cons.mpr (Or.inr ih)\\n\\ndef Respect (b : DT) (f : Expr) : Expr :=\\n  .allD .bits (.allD .bits\\n    (.imp (.eqd .bool (.fst (.v 1)) (.fst (.v 0)))\\n      (.eqd b (.ap .bits b (.wkD (.wkD f)) (.v 1))\\n              (.ap .bits b (.wkD (.wkD f)) (.v 0)))))\\n\\ninductive Jud where\\n  | ty : Ctx → Expr → Ty → Jud\\n  | eq : Ctx → Expr → Expr → Ty → Jud\\n\\ninductive Deriv : Jud → Prop where\\n  | dv {G i a} : Slot G.ds i a → Deriv (.ty G (.v i) (.data a))\\n  | dt {G} : Deriv (.ty G .tt (.data .bool))\\n  | df {G} : Deriv (.ty G .ff (.data .bool))\\n  | dpair {G x y} : Deriv (.ty G x (.data .bool)) → Deriv (.ty G y (.data .bool)) →\\n      Deriv (.ty G (.pair x y) (.data .bits))\\n  | dfst {G x} : Deriv (.ty G x (.data .bits)) → Deriv (.ty G (.fst x) (.data .bool))\\n  | dlam {G a b t} : Deriv (.ty (G.bd a) t (.data b)) →\\n      Deriv (.ty G (.lam a b t) (.data (.arr a b)))\\n  | dap {G a b f x} : Deriv (.ty G f (.data (.arr a b))) → Deriv (.ty G x (.data a)) →\\n      Deriv (.ty G (.ap a b f x) (.data b))\\n  | dsub {G a b t x} : Deriv (.ty (G.bd a) t (.data b)) → Deriv (.ty G x (.data a)) →\\n      Deriv (.ty G (.subD a t x) (.data b))\\n  | dwk {G a b x} : Deriv (.ty G x (.data b)) → Deriv (.ty (G.bd a) (.wkD x) (.data b))\\n  | dif {G a c t f} : Deriv (.ty G c (.data .bool)) →\\n      Deriv (.ty G t (.data a)) → Deriv (.ty G f (.data a)) →\\n      Deriv (.ty G (.dif c t f) (.data a))\\n  | dmk {G x} : Deriv (.ty G x (.data .bits)) → Deriv (.ty G (.mk x) (.data .quot))\\n  | dlift {G b f h q} : Deriv (.ty G f (.data (.arr .bits b))) →\\n      Deriv (.ty G h (.proof (Respect b f))) → Deriv (.ty G q (.data .quot)) →\\n      Deriv (.ty G (.liftQ b f h q) (.data b))\\n  | pv {G i} : i < G.np → Deriv (.ty G (.pv i) .prop)\\n  | pbot {G} : Deriv (.ty G .bot .prop)\\n  | por {G P Q} : Deriv (.ty G P .prop) → Deriv (.ty G Q .prop) →\\n      Deriv (.ty G (.disj P Q) .prop)\\n  | pimp {G P Q} : Deriv (.ty G P .prop) → Deriv (.ty G Q .prop) →\\n      Deriv (.ty G (.imp P Q) .prop)\\n  | pallP {G P} : Deriv (.ty G.bp P .prop) → Deriv (.ty G (.allP P) .prop)\\n  | pallD {G a P} : Deriv (.ty (G.bd a) P .prop) → Deriv (.ty G (.allD a P) .prop)\\n  | pexD {G a P} : Deriv (.ty (G.bd a) P .prop) → Deriv (.ty G (.exD a P) .prop)\\n  | peqd {G a x y} : Deriv (.ty G x (.data a)) → Deriv (.ty G y (.data a)) →\\n      Deriv (.ty G (.eqd a x y) .prop)\\n  | peqp {G P Q} : Deriv (.ty G P .prop) → Deriv (.ty G Q .prop) →\\n      Deriv (.ty G (.eqp P Q) .prop)\\n  | pif {G c P Q} : Deriv (.ty G c (.data .bool)) → Deriv (.ty G P .prop) →\\n      Deriv (.ty G Q .prop) → Deriv (.ty G (.pif c P Q) .prop)\\n  | psubD {G a P x} : Deriv (.ty (G.bd a) P .prop) → Deriv (.ty G x (.data a)) →\\n      Deriv (.ty G (.subD a P x) .prop)\\n  | psubP {G P Q} : Deriv (.ty G.bp P .prop) → Deriv (.ty G Q .prop) →\\n      Deriv (.ty G (.subP P Q) .prop)\\n  | pwkD {G a P} : Deriv (.ty G P .prop) → Deriv (.ty (G.bd a) (.wkD P) .prop)\\n  | pwkP {G P} : Deriv (.ty G P .prop) → Deriv (.ty G.bp (.wkP P) .prop)\\n  | pqMethod {G P} : Deriv (.ty (G.bd .quot) P .prop) → Deriv (.ty G (.qMethod P) .prop)\\n  | hv {G i P} : Slot G.hs i P → Deriv (.ty G (.hv i) (.proof P))\\n  | hbot {G e P} : Deriv (.ty G e (.proof .bot)) → Deriv (.ty G P .prop) →\\n      Deriv (.ty G (.absurd e) (.proof P))\\n  | hinl {G e P Q} : Deriv (.ty G e (.proof P)) → Deriv (.ty G Q .prop) →\\n      Deriv (.ty G (.inl e) (.proof (.disj P Q)))\\n  | hinr {G e P Q} : Deriv (.ty G P .prop) → Deriv (.ty G e (.proof Q)) →\\n      Deriv (.ty G (.inr e) (.proof (.disj P Q)))\\n  | horE {G P Q R e f g} : Deriv (.ty G e (.proof (.disj P Q))) →\\n      Deriv (.ty (G.hyp P) f (.proof R)) → Deriv (.ty (G.hyp Q) g (.proof R)) →\\n      Deriv (.ty G (.orE e f g) (.proof R))\\n  | habsH {G P Q e} : Deriv (.ty G P .prop) → Deriv (.ty (G.hyp P) e (.proof Q)) →\\n      Deriv (.ty G (.absH e) (.proof (.imp P Q)))\\n  | huseH {G P Q e f} : Deriv (.ty G e (.proof (.imp P Q))) → Deriv (.ty G f (.proof P)) →\\n      Deriv (.ty G (.useH e f) (.proof Q))\\n  | habsP {G P e} : Deriv (.ty G.bp e (.proof P)) → Deriv (.ty G (.absP e) (.proof (.allP P)))\\n  | huseP {G P Q e} : Deriv (.ty G e (.proof (.allP P))) → Deriv (.ty G Q .prop) →\\n      Deriv (.ty G (.useP e Q) (.proof (.subP P Q)))\\n  | habsD {G a P e} : Deriv (.ty (G.bd a) e (.proof P)) →\\n      Deriv (.ty G (.absD a e) (.proof (.allD a P)))\\n  | huseD {G a P e x} : Deriv (.ty G e (.proof (.allD a P))) → Deriv (.ty G x (.data a)) →\\n      Deriv (.ty G (.useD e x) (.proof (.subD a P x)))\\n  | hexI {G a P x e} : Deriv (.ty G x (.data a)) → Deriv (.ty G e (.proof (.subD a P x))) →\\n      Deriv (.ty G (.exI x e) (.proof (.exD a P)))\\n  | hexE {G a P R e k} : Deriv (.ty G e (.proof (.exD a P))) →\\n      Deriv (.ty ((G.bd a).hyp P) k (.proof (.wkD R))) →\\n      Deriv (.ty G (.exE e k) (.proof R))\\n  | heqR {G a x} : Deriv (.ty G x (.data a)) → Deriv (.ty G (.eqR x) (.proof (.eqd a x x)))\\n  | heqE {G a P x y h e} : Deriv (.ty (G.bd a) P .prop) →\\n      Deriv (.ty G h (.proof (.eqd a x y))) → Deriv (.ty G e (.proof (.subD a P x))) →\\n      Deriv (.ty G (.eqE h e) (.proof (.subD a P y)))\\n  | hpx {G P Q f g} : Deriv (.ty G f (.proof (.imp P Q))) → Deriv (.ty G g (.proof (.imp Q P))) →\\n      Deriv (.ty G (.px f g) (.proof (.eqp P Q)))\\n  | hqs {G x y h} : Deriv (.ty G x (.data .bits)) → Deriv (.ty G y (.data .bits)) →\\n      Deriv (.ty G h (.proof (.eqd .bool (.fst x) (.fst y)))) →\\n      Deriv (.ty G (.qs x y h) (.proof (.eqd .quot (.mk x) (.mk y))))\\n  | hqi {G P k q} : Deriv (.ty (G.bd .quot) P .prop) →\\n      Deriv (.ty G k (.proof (.qMethod P))) → Deriv (.ty G q (.data .quot)) →\\n      Deriv (.ty G (.qi k q) (.proof (.subD .quot P q)))\\n  | conv {G e P Q} : Deriv (.ty G e (.proof P)) → Deriv (.eq G P Q .prop) →\\n      Deriv (.ty G e (.proof Q))\\n  | erefl {G e A} : Deriv (.ty G e A) → Deriv (.eq G e e A)\\n  | esym {G x y A} : Deriv (.eq G x y A) → Deriv (.eq G y x A)\\n  | etrans {G x y z A} : Deriv (.eq G x y A) → Deriv (.eq G y z A) → Deriv (.eq G x z A)\\n  | beta {G a b t x} : Deriv (.ty (G.bd a) t (.data b)) → Deriv (.ty G x (.data a)) →\\n      Deriv (.eq G (.ap a b (.lam a b t) x) (.subD a t x) (.data b))\\n  | iotaDT {G a t f} : Deriv (.ty G t (.data a)) → Deriv (.ty G f (.data a)) →\\n      Deriv (.eq G (.dif .tt t f) t (.data a))\\n  | iotaDF {G a t f} : Deriv (.ty G t (.data a)) → Deriv (.ty G f (.data a)) →\\n      Deriv (.eq G (.dif .ff t f) f (.data a))\\n  | iotaPT {G P Q} : Deriv (.ty G P .prop) → Deriv (.ty G Q .prop) →\\n      Deriv (.eq G (.pif .tt P Q) P .prop)\\n  | iotaPF {G P Q} : Deriv (.ty G P .prop) → Deriv (.ty G Q .prop) →\\n      Deriv (.eq G (.pif .ff P Q) Q .prop)\\n  | iotaQ {G b f h x} : Deriv (.ty G f (.data (.arr .bits b))) →\\n      Deriv (.ty G h (.proof (Respect b f))) → Deriv (.ty G x (.data .bits)) →\\n      Deriv (.eq G (.liftQ b f h (.mk x)) (.ap .bits b f x) (.data b))\\n  | irrel {G P x y} : Deriv (.ty G P .prop) → Deriv (.ty G x (.proof P)) →\\n      Deriv (.ty G y (.proof P)) → Deriv (.eq G x y (.proof P))\\n  | congAp {G a b f g x y} : Deriv (.eq G f g (.data (.arr a b))) →\\n      Deriv (.eq G x y (.data a)) → Deriv (.eq G (.ap a b f x) (.ap a b g y) (.data b))\\n  | congOr {G P Q R S} : Deriv (.eq G P Q .prop) → Deriv (.eq G R S .prop) →\\n      Deriv (.eq G (.disj P R) (.disj Q S) .prop)\\n\\ndef HasType (G : Ctx) (e : Expr) (A : Ty) : Prop := Deriv (.ty G e A)\\ndef DefEq (G : Ctx) (x y : Expr) (A : Ty) : Prop := Deriv (.eq G x y A)\\n\\ninductive WfCtx : Ctx → Prop where\\n  | empty : WfCtx Ctx.empty\\n  | bd {G a} : WfCtx G → WfCtx (G.bd a)\\n  | bp {G} : WfCtx G → WfCtx G.bp\\n  | hyp {G P} : WfCtx G → HasType G P .prop → WfCtx (G.hyp P)\\n\\ninductive World where\\n  | root | left | right\\n\\ndef Reach : World → World → Prop\\n  | .root, _ => True\\n  | .left, .left => True\\n  | .right, .right => True\\n  | _, _ => False\\n\\ntheorem reachRefl (w : World) : Reach w w := by cases w <;> exact True.intro\\n\\ntheorem reachTrans {u v w : World} (h : Reach u v) (k : Reach v w) : Reach u w := by\\n  cases u <;> cases v <;> cases w <;> simp_all [Reach]\\n\\nstructure Diagram where\\n  X : World → Type\\n  toLeft : X .root → X .left\\n  toRight : X .root → X .right\\n\\ndef constantDiagram (A : Type) : Diagram := ⟨fun _ => A, id, id⟩\\n\\nstructure Open where\\n  holds : World → Prop\\n  mono : ∀ {u v}, Reach u v → holds u → holds v\\n\\ndef oc (P : Prop) : Open := ⟨fun _ => P, fun _ h => h⟩\\ndef oo (P Q : Open) : Open :=\\n  ⟨fun w => P.holds w ∨ Q.holds w, fun h hp => hp.elim (fun p => Or.inl (P.mono h p)) (fun q => Or.inr (Q.mono h q))⟩\\ndef oi (P Q : Open) : Open :=\\n  ⟨fun w => ∀ v, Reach w v → P.holds v → Q.holds v,\\n    fun h hp v k => hp v (reachTrans h k)⟩\\ndef oa {α : Type} (F : α → Open) : Open :=\\n  ⟨fun w => ∀ a, (F a).holds w, fun h hw a => (F a).mono h (hw a)⟩\\ndef oe {α : Type} (F : α → Open) : Open :=\\n  ⟨fun w => ∃ a, (F a).holds w, fun h ⟨a, ha⟩ => ⟨a, (F a).mono h ha⟩⟩\\ndef oq (P Q : Open) : Open :=\\n  ⟨fun w => ∀ v, Reach w v → (P.holds v ↔ Q.holds v),\\n    fun h hp v k => hp v (reachTrans h k)⟩\\ndef cut (w : World) (P : Open) : Open :=\\n  ⟨fun v => Reach w v ∧ P.holds v,\\n    fun h hp => ⟨reachTrans hp.1 h, P.mono h hp.2⟩⟩\\ndef LocalProp (w : World) := {P : Open // ∀ v, P.holds v → Reach w v}\\ndef propDiagram : Diagram :=\\n  ⟨LocalProp, fun P => ⟨cut .left P.val, fun _ h => h.1⟩,\\n              fun P => ⟨cut .right P.val, fun _ h => h.1⟩⟩\\n\\ntheorem local_propext {w : World} {P Q : Open} (h : (oq P Q).holds w) :\\n    (cut w P).holds = (cut w Q).holds := by\\n  funext v\\n  exact propext ⟨fun x => ⟨x.1, (h v x.1).mp x.2⟩,\\n                 fun x => ⟨x.1, (h v x.1).mpr x.2⟩⟩\\n\\nabbrev Bits := Bool × Bool\\ndef Rel (x y : Bits) : Prop := x.1 = y.1\\n\\ndef rep : Quot Rel → Bits :=\\n  Quot.lift (fun x => (x.1, false)) (fun _ _ h => congrArg (fun b : Bool => (b, false)) h)\\n\\ntheorem rep_lift {B : Type} (f : Bits → B) (h : ∀ x y, Rel x y → f x = f y) (q : Quot Rel) :\\n    f (rep q) = Quot.lift f h q :=\\n  Quot.ind (motive := fun z => f (rep z) = Quot.lift f h z)\\n    (fun x => h (x.1, false) x rfl) q\\n\\ntheorem quotient_collapses_second_bit :\\n    Quot.mk Rel (true, false) = Quot.mk Rel (true, true) := Quot.sound rfl\\n\\ntheorem quotient_separates_first_bit\\n    (h : Quot.mk Rel (false, false) = Quot.mk Rel (true, false)) : False := by\\n  have k : false = true := congrArg (fun q => (rep q).1) h\\n  cases k\\n\\ndef El : DT → Type\\n  | .bool => Bool\\n  | .bits => Bits\\n  | .quot => Quot Rel\\n  | .arr a b => El a → El b\\n\\ndef zeroD : (a : DT) → El a\\n  | .bool => false\\n  | .bits => (false, false)\\n  | .quot => Quot.mk Rel (false, false)\\n  | .arr _ b => fun _ => zeroD b\\n\\ndef coeD (a b : DT) (x : El a) : El b :=\\n  if h : a = b then cast (congrArg El h) x else zeroD b\\n\\n@[simp] theorem coeSelf (a : DT) (x : El a) : coeD a a x = x := by simp [coeD]\\n\\nabbrev DE := Nat → (a : DT) → El a\\nabbrev PE := Nat → Open\\n\\ndef put {α : Type} (x : α) (s : Nat → α) : Nat → α\\n  | 0 => x\\n  | n + 1 => s n\\n\\ndef pop {α : Type} (s : Nat → α) : Nat → α := fun n => s (n + 1)\\ndef pushD (d : DE) (a : DT) (x : El a) : DE := put (fun b => coeD a b x) d\\n\\n-- Incorrect tags have defaults in run. Good is the domain of the typed graph.\\ndef run : Expr → (a : DT) → DE → El a\\n  | .v i, a, d => d i a\\n  | .tt, a, _ => coeD .bool a true\\n  | .ff, a, _ => coeD .bool a false\\n  | .pair x y, a, d => coeD .bits a (run x .bool d, run y .bool d)\\n  | .fst x, a, d => coeD .bool a (run x .bits d).1\\n  | .lam b c t, a, d => coeD (.arr b c) a (fun x => run t c (pushD d b x))\\n  | .ap b c f x, a, d => coeD c a (run f (.arr b c) d (run x b d))\\n  | .subD b t x, a, d => run t a (pushD d b (run x b d))\\n  | .wkD t, a, d => run t a (pop d)\\n  | .dif c t f, a, d => match run c .bool d with\\n      | true => run t a d\\n      | false => run f a d\\n  | .mk x, a, d => coeD .quot a (Quot.mk Rel (run x .bits d))\\n  | .liftQ b f _ q, a, d => coeD b a (run f (.arr .bits b) d (rep (run q .quot d)))\\n  | _, a, _ => zeroD a\\n\\ndef Good : Expr → DT → DE → Prop\\n  | .v _, _, _ => True\\n  | .tt, a, _ => a = .bool\\n  | .ff, a, _ => a = .bool\\n  | .pair x y, a, d => a = .bits ∧ Good x .bool d ∧ Good y .bool d\\n  | .fst x, a, d => a = .bool ∧ Good x .bits d\\n  | .lam b c t, a, d => a = .arr b c ∧ ∀ x, Good t c (pushD d b x)\\n  | .ap b c f x, a, d => a = c ∧ Good f (.arr b c) d ∧ Good x b d\\n  | .subD b t x, a, d => Good t a (pushD d b (run x b d)) ∧ Good x b d\\n  | .wkD t, a, d => Good t a (pop d)\\n  | .dif c t f, a, d => Good c .bool d ∧ Good t a d ∧ Good f a d\\n  | .mk x, a, d => a = .quot ∧ Good x .bits d\\n  | .liftQ b f _ q, a, d =>\\n      a = b ∧ Good f (.arr .bits b) d ∧ Good q .quot d ∧\\n        ∀ x y, Rel x y → run f (.arr .bits b) d x = run f (.arr .bits b) d y\\n  | _, _, _ => False\\n\\ndef InterpTm (e : Expr) (a : DT) (d : DE) (x : El a) : Prop :=\\n  Good e a d ∧ run e a d = x\\n\\ntheorem interpTm_unique {e a d x y} (hx : InterpTm e a d x) (hy : InterpTm e a d y) : x = y :=\\n  hx.2.symm.trans hy.2\\n\\ntheorem interp_lift_is_quot_lift {b f h q d} (hv : Good (.liftQ b f h q) b d) :\\n    ∃ r : ∀ x y, Rel x y → run f (.arr .bits b) d x = run f (.arr .bits b) d y,\\n      run (.liftQ b f h q) b d = Quot.lift (run f (.arr .bits b) d) r (run q .quot d) := by\\n  have r : ∀ x y, Rel x y → run f (.arr .bits b) d x = run f (.arr .bits b) d y := hv.2.2.2\\n  refine ⟨r, ?_⟩\\n  simp only [run, coeSelf]\\n  exact rep_lift _ r _\\n\\ndef valP : Expr → DE → PE → Open\\n  | .pv i, _, p => p i\\n  | .bot, _, _ => oc False\\n  | .disj P Q, d, p => oo (valP P d p) (valP Q d p)\\n  | .imp P Q, d, p => oi (valP P d p) (valP Q d p)\\n  | .allP P, d, p => oa (fun x : Open => valP P d (put x p))\\n  | .allD a P, d, p => oa (fun x : El a => valP P (pushD d a x) p)\\n  | .exD a P, d, p => oe (fun x : El a => valP P (pushD d a x) p)\\n  | .eqd a x y, d, _ => oc (run x a d = run y a d)\\n  | .eqp P Q, d, p => oq (valP P d p) (valP Q d p)\\n  | .pif c P Q, d, p => match run c .bool d with\\n      | true => valP P d p\\n      | false => valP Q d p\\n  | .subD a P x, d, p => valP P (pushD d a (run x a d)) p\\n  | .subP P Q, d, p => valP P d (put (valP Q d p) p)\\n  | .wkD P, d, p => valP P (pop d) p\\n  | .wkP P, d, p => valP P d (pop p)\\n  | .qMethod P, d, p => oa (fun x : Bits => valP P (pushD d .quot (Quot.mk Rel x)) p)\\n  | _, _, _ => oc False\\n\\ndef force (e : Expr) (d : DE) (p : PE) (w : World) : Prop := (valP e d p).holds w\\n\\ndef Sat (G : Ctx) (d : DE) (p : PE) (w : World) : Prop :=\\n  ∀ e, e ∈ G.hs → force e d p w\\n\\ndef InterpCtx (G : Ctx) (w : World) : Type := {s : DE × PE // Sat G s.1 s.2 w}\\n\\ntheorem satFuture {G d p u v} (h : Reach u v) (hs : Sat G d p u) : Sat G d p v :=\\n  fun e he => (valP e d p).mono h (hs e he)\\n\\ndef moveCtx {G u v} (h : Reach u v) (s : InterpCtx G u) : InterpCtx G v :=\\n  ⟨s.val, satFuture h s.property⟩\\n\\ndef contextDiagram (G : Ctx) : Diagram :=\\n  ⟨InterpCtx G, moveCtx True.intro, moveCtx True.intro⟩\\n\\ntheorem wfCtx_sound {G : Ctx} (_ : WfCtx G) :\\n    ∀ {u v}, Reach u v → InterpCtx G u → InterpCtx G v := fun h s => moveCtx h s\\n\\ntheorem satHyp {G d p w P} (hs : Sat G d p w) (hp : force P d p w) : Sat (G.hyp P) d p w := by\\n  intro e he\\n  change e ∈ P :: G.hs at he\\n  rcases List.mem_cons.mp he with h | h\\n  · cases h\\n    exact hp\\n  · exact hs e h\\n\\ntheorem satBD {G d p w} (hs : Sat G d p w) (a : DT) (x : El a) : Sat (G.bd a) (pushD d a x) p w := by\\n  intro e he\\n  change e ∈ G.hs.map Expr.wkD at he\\n  rcases List.mem_map.mp he with ⟨r, hr, h⟩\\n  cases h\\n  exact hs r hr\\n\\ntheorem satBP {G d p w} (hs : Sat G d p w) (x : Open) : Sat G.bp d (put x p) w := by\\n  intro e he\\n  change e ∈ G.hs.map Expr.wkP at he\\n  rcases List.mem_map.mp he with ⟨r, hr, h⟩\\n  cases h\\n  exact hs r hr\\n\\ntheorem respect_at {b f d p w} (hh : force (Respect b f) d p w) :\\n    ∀ x y, Rel x y → run f (.arr .bits b) d x = run f (.arr .bits b) d y := by\\n  intro x y hxy\\n  let dxy := pushD (pushD d .bits x) .bits y\\n  have e : run (.fst (.v 1)) .bool dxy = run (.fst (.v 0)) .bool dxy := by\\n    simpa only [dxy, run, pushD, put, coeSelf, Rel] using hxy\\n  have k := hh x y w (reachRefl w) e\\n  simpa only [force, valP, oc, run, coeSelf, pushD, put, pop] using k\\n\\ndef interpProof (_ : Expr) : Unit := ()\\n\\ndef SemTy (d : DE) (p : PE) (w : World) (e : Expr) : Ty → Prop\\n  | .data a => Good e a d\\n  | .prop => True\\n  | .proof P => force P d p w\\n\\ndef SemEq (d : DE) (p : PE) (w : World) (x y : Expr) : Ty → Prop\\n  | .data a => run x a d = run y a d\\n  | .prop => valP x d p = valP y d p\\n  | .proof P => force P d p w ∧ interpProof x = interpProof y\\n\\ndef Valid : Jud → Prop\\n  | .ty G e A => ∀ d p w, Sat G d p w → SemTy d p w e A\\n  | .eq G x y A => ∀ d p w, Sat G d p w → SemEq d p w x y A\\n\\n-- One induction over the disjoint sum of typing and equality judgments.\\ntheorem joint_sound {j : Jud} (h : Deriv j) : Valid j := by\\n  induction h with\\n  | dv _ => exact fun _ _ _ _ => True.intro\\n  | dt => exact fun _ _ _ _ => rfl\\n  | df => exact fun _ _ _ _ => rfl\\n  | dpair _ _ ix iy => exact fun d p w hs => ⟨rfl, ix d p w hs, iy d p w hs⟩\\n  | dfst _ ix => exact fun d p w hs => ⟨rfl, ix d p w hs⟩\\n  | @dlam G a b t _ it =>\\n    exact fun d p w hs => ⟨rfl, fun x => it (pushD d a x) p w (satBD hs a x)⟩\\n  | dap _ _ iF ix => exact fun d p w hs => ⟨rfl, iF d p w hs, ix d p w hs⟩\\n  | @dsub G a b t x _ _ it ix =>\\n    intro d p w hs\\n    exact ⟨it (pushD d a (run x a d)) p w (satBD hs a (run x a d)), ix d p w hs⟩\\n  | @dwk G a b x _ ix =>\\n    intro d p w hs\\n    apply ix (pop d) p w\\n    intro e he\\n    exact hs (.wkD e) (List.mem_map.mpr ⟨e, he, rfl⟩)\\n  | dif _ _ _ ic it iF => exact fun d p w hs => ⟨ic d p w hs, it d p w hs, iF d p w hs⟩\\n  | dmk _ ix => exact fun d p w hs => ⟨rfl, ix d p w hs⟩\\n  | @dlift G b f h q _ _ _ it ih iq =>\\n    intro d p w hs\\n    exact ⟨rfl, it d p w hs, iq d p w hs,\\n      respect_at (b := b) (f := f) (d := d) (p := p) (w := w) (ih d p w hs)⟩\\n  | pv _ => exact fun _ _ _ _ => True.intro\\n  | pbot => exact fun _ _ _ _ => True.intro\\n  | por _ _ _ _ => exact fun _ _ _ _ => True.intro\\n  | pimp _ _ _ _ => exact fun _ _ _ _ => True.intro\\n  | pallP _ _ => exact fun _ _ _ _ => True.intro\\n  | pallD _ _ => exact fun _ _ _ _ => True.intro\\n  | pexD _ _ => exact fun _ _ _ _ => True.intro\\n  | peqd _ _ _ _ => exact fun _ _ _ _ => True.intro\\n  | peqp _ _ _ _ => exact fun _ _ _ _ => True.intro\\n  | pif _ _ _ _ _ _ => exact fun _ _ _ _ => True.intro\\n  | psubD _ _ _ _ => exact fun _ _ _ _ => True.intro\\n  | psubP _ _ _ _ => exact fun _ _ _ _ => True.intro\\n  | pwkD _ _ => exact fun _ _ _ _ => True.intro\\n  | pwkP _ _ => exact fun _ _ _ _ => True.intro\\n  | pqMethod _ _ => exact fun _ _ _ _ => True.intro\\n  | hv h => exact fun _ _ _ hs => hs _ (Slot.mem h)\\n  | hbot _ _ ie _ => exact fun d p w hs => False.elim (ie d p w hs)\\n  | hinl _ _ ie _ => exact fun d p w hs => Or.inl (ie d p w hs)\\n  | hinr _ _ _ ie => exact fun d p w hs => Or.inr (ie d p w hs)\\n  | horE _ _ _ ie iF iG =>\\n    intro d p w hs\\n    rcases ie d p w hs with h | h\\n    · exact iF d p w (satHyp hs h)\\n    · exact iG d p w (satHyp hs h)\\n  | habsH _ _ _ ie =>\\n    exact fun d p w hs v hv hp => ie d p v (satHyp (satFuture hv hs) hp)\\n  | huseH _ _ ie iF => exact fun d p w hs => ie d p w hs w (reachRefl w) (iF d p w hs)\\n  | habsP _ ie => exact fun d p w hs x => ie d (put x p) w (satBP hs x)\\n  | @huseP G P Q e _ _ ie _ => exact fun d p w hs => ie d p w hs (valP Q d p)\\n  | @habsD G a P e _ ie => exact fun d p w hs x => ie (pushD d a x) p w (satBD hs a x)\\n  | @huseD G a P e x _ _ ie _ => exact fun d p w hs => ie d p w hs (run x a d)\\n  | @hexI G a P x e _ _ _ ie => exact fun d p w hs => ⟨run x a d, ie d p w hs⟩\\n  | @hexE G a P R e k _ _ ie ik =>\\n    intro d p w hs\\n    rcases ie d p w hs with ⟨x, hx⟩\\n    exact ik (pushD d a x) p w (satHyp (satBD hs a x) hx)\\n  | heqR _ _ => exact fun _ _ _ _ => rfl\\n  | @heqE G a P x y h e _ _ _ _ ih ie =>\\n    intro d p w hs\\n    have he : run x a d = run y a d := ih d p w hs\\n    have hx : force P (pushD d a (run x a d)) p w := ie d p w hs\\n    change force P (pushD d a (run y a d)) p w\\n    rw [← he]\\n    exact hx\\n  | hpx _ _ iF iG =>\\n    exact fun d p w hs v hv => ⟨iF d p w hs v hv, iG d p w hs v hv⟩\\n  | @hqs G x y h _ _ _ _ _ ih =>\\n    intro d p w hs\\n    have hh := ih d p w hs\\n    have r : Rel (run x .bits d) (run y .bits d) := by\\n      simpa only [SemTy, force, valP, oc, run, coeSelf, Rel] using hh\\n    simpa only [SemTy, force, valP, oc, run, coeSelf] using Quot.sound r\\n  | @hqi G P k q _ _ _ _ ik _ =>\\n    intro d p w hs\\n    have hm : ∀ x : Bits, force P (pushD d .quot (Quot.mk Rel x)) p w := ik d p w hs\\n    exact Quot.ind (motive := fun z => force P (pushD d .quot z) p w) hm (run q .quot d)\\n  | @conv G e P Q _ _ ie iq =>\\n    intro d p w hs\\n    have he : valP P d p = valP Q d p := iq d p w hs\\n    change (valP Q d p).holds w\\n    rw [← he]\\n    exact ie d p w hs\\n  | @erefl G e A _ ih =>\\n    intro d p w hs\\n    cases A with\\n    | data a => rfl\\n    | prop => rfl\\n    | proof P => exact ⟨ih d p w hs, rfl⟩\\n  | @esym G x y A _ ih =>\\n    intro d p w hs\\n    cases A with\\n    | data a => exact Eq.symm (ih d p w hs)\\n    | prop => exact Eq.symm (ih d p w hs)\\n    | proof P => exact ⟨(ih d p w hs).1, rfl⟩\\n  | @etrans G x y z A _ _ ix iy =>\\n    intro d p w hs\\n    cases A with\\n    | data a => exact Eq.trans (ix d p w hs) (iy d p w hs)\\n    | prop => exact Eq.trans (ix d p w hs) (iy d p w hs)\\n    | proof P => exact ⟨(ix d p w hs).1, rfl⟩\\n  | beta _ _ _ _ =>\\n    intro d p w hs\\n    simp only [SemEq, run, coeSelf]\\n  | iotaDT _ _ _ _ =>\\n    intro d p w hs\\n    simp only [SemEq, run, coeSelf]\\n  | iotaDF _ _ _ _ =>\\n    intro d p w hs\\n    simp only [SemEq, run, coeSelf]\\n  | iotaPT _ _ _ _ =>\\n    intro d p w hs\\n    simp only [SemEq, valP, run, coeSelf]\\n  | iotaPF _ _ _ _ =>\\n    intro d p w hs\\n    simp only [SemEq, valP, run, coeSelf]\\n  | @iotaQ G b f h x _ _ _ _ ih _ =>\\n    intro d p w hs\\n    have r := respect_at (b := b) (f := f) (d := d) (p := p) (w := w) (ih d p w hs)\\n    simp only [SemEq, run, coeSelf]\\n    exact r ((run x .bits d).1, false) (run x .bits d) rfl\\n  | irrel _ _ _ _ ix _ => exact fun d p w hs => ⟨ix d p w hs, rfl⟩\\n  | congAp _ _ iF ix =>\\n    intro d p w hs\\n    have hf := iF d p w hs\\n    have hx := ix d p w hs\\n    simp only [SemEq] at hf hx\\n    simp only [SemEq, run, coeSelf]\\n    rw [hf, hx]\\n  | congOr _ _ ix iy =>\\n    intro d p w hs\\n    have h1 := ix d p w hs\\n    have h2 := iy d p w hs\\n    simp only [SemEq] at h1 h2\\n    simp only [SemEq, valP]\\n    rw [h1, h2]\\n\\ntheorem hasType_sound {G e A} (h : HasType G e A) :\\n    ∀ d p w, Sat G d p w → SemTy d p w e A := joint_sound h\\n\\ntheorem defEq_sound {G x y A} (h : DefEq G x y A) :\\n    ∀ d p w, Sat G d p w → SemEq d p w x y A := joint_sound h\\n\\ntheorem data_graph_sound {G e a} (h : HasType G e (.data a))\\n    {d p w} (hs : Sat G d p w) : ∃ x, InterpTm e a d x :=\\n  ⟨run e a d, hasType_sound h d p w hs, rfl⟩\\n\\ndef neg (P : Expr) : Expr := .imp P .bot\\ndef EM : Expr := .allP (.disj (.pv 0) (neg (.pv 0)))\\ndef WLEM : Expr := .allP (.disj (neg (.pv 0)) (neg (neg (.pv 0))))\\n\\n-- The two proposition binders give the rows at true and false, respectively.\\ndef BoolComp : Expr :=\\n  .allP (.allP (.exD (.arr .bool .bool) (.allD .bool\\n    (.eqp (.pif (.v 0) (.pv 1) (.pv 0))\\n      (.eqd .bool (.ap .bool .bool (.v 1) (.v 0)) .tt)))))\\n\\ntheorem EM_formed : HasType Ctx.empty EM .prop := by\\n  unfold EM neg\\n  exact Deriv.pallP (Deriv.por (Deriv.pv (by decide)) (Deriv.pimp (Deriv.pv (by decide)) Deriv.pbot))\\n\\ntheorem WLEM_formed : HasType Ctx.empty WLEM .prop := by\\n  unfold WLEM neg\\n  exact Deriv.pallP (Deriv.por (Deriv.pimp (Deriv.pv (by decide)) Deriv.pbot)\\n    (Deriv.pimp (Deriv.pimp (Deriv.pv (by decide)) Deriv.pbot) Deriv.pbot))\\n\\ntheorem BoolComp_formed : HasType Ctx.empty BoolComp .prop := by\\n  unfold BoolComp\\n  exact Deriv.pallP (Deriv.pallP (Deriv.pexD (Deriv.pallD\\n    (Deriv.peqp (Deriv.pif (Deriv.dv Slot.here) (Deriv.pv (by decide)) (Deriv.pv (by decide)))\\n      (Deriv.peqd (Deriv.dap (Deriv.dv (Slot.next Slot.here)) (Deriv.dv Slot.here)) Deriv.dt)))))\\n\\ndef splitOpen : Open :=\\n  ⟨fun w => match w with\\n    | .left => True\\n    | _ => False,\\n   by\\n     intro u v h k\\n     cases u <;> cases v <;> simp_all [Reach]⟩\\n\\ndef d0 : DE := fun _ a => zeroD a\\ndef p0 : PE := fun _ => oc False\\n\\ntheorem satEmpty (d : DE) (p : PE) (w : World) : Sat Ctx.empty d p w := by\\n  intro e he\\n  cases he\\n\\ntheorem no_EM {t : Expr} (ht : HasType Ctx.empty t (.proof EM)) : False := by\\n  have h : force EM d0 p0 .root := hasType_sound ht d0 p0 .root (satEmpty _ _ _)\\n  change ∀ P : Open, P.holds .root ∨ (∀ v, Reach .root v → P.holds v → False) at h\\n  rcases h splitOpen with hp | hn\\n  · exact hp\\n  · exact hn .left True.intro True.intro\\n\\ntheorem no_WLEM {t : Expr} (ht : HasType Ctx.empty t (.proof WLEM)) : False := by\\n  have h : force WLEM d0 p0 .root := hasType_sound ht d0 p0 .root (satEmpty _ _ _)\\n  change ∀ P : Open, (∀ v, Reach .root v → P.holds v → False) ∨\\n    (∀ v, Reach .root v → (∀ u, Reach v u → P.holds u → False) → False) at h\\n  rcases h splitOpen with hn | hnn\\n  · exact hn .left True.intro True.intro\\n  · apply hnn .right True.intro\\n    intro u hu hp\\n    cases u <;> simp_all [Reach, splitOpen]\\n\\ntheorem no_BoolComp {t : Expr} (ht : HasType Ctx.empty t (.proof BoolComp)) : False := by\\n  have h : force BoolComp d0 p0 .root := hasType_sound ht d0 p0 .root (satEmpty _ _ _)\\n  change ∀ P Q : Open, ∃ f : Bool → Bool, ∀ b : Bool, ∀ v, Reach .root v →\\n    ((match b with | true => P | false => Q).holds v ↔ f b = true) at h\\n  rcases h splitOpen splitOpen with ⟨f, hf⟩\\n  have hr := hf true .root True.intro\\n  have hl := hf true .left True.intro\\n  cases he : f true with\\n  | false =>\\n    have bad : f true = true := hl.mp True.intro\\n    rw [he] at bad\\n    cases bad\\n  | true => exact hr.mpr he\\n\\nend ForkPacket\\n\\n#print axioms ForkPacket.local_propext\\n#print axioms ForkPacket.rep_lift\\n#print axioms ForkPacket.quotient_collapses_second_bit\\n#print axioms ForkPacket.quotient_separates_first_bit\\n#print axioms ForkPacket.interpTm_unique\\n#print axioms ForkPacket.interp_lift_is_quot_lift\\n#print axioms ForkPacket.wfCtx_sound\\n#print axioms ForkPacket.joint_sound\\n#print axioms ForkPacket.hasType_sound\\n#print axioms ForkPacket.defEq_sound\\n#print axioms ForkPacket.data_graph_sound\\n#print axioms ForkPacket.no_EM\\n#print axioms ForkPacket.no_WLEM\\n#print axioms ForkPacket.no_BoolComp\\n\",\n  \"expected_theorems\": [\n    \"ForkPacket.local_propext\",\n    \"ForkPacket.rep_lift\",\n    \"ForkPacket.interp_lift_is_quot_lift\",\n    \"ForkPacket.wfCtx_sound\",\n    \"ForkPacket.joint_sound\",\n    \"ForkPacket.hasType_sound\",\n    \"ForkPacket.defEq_sound\",\n    \"ForkPacket.data_graph_sound\",\n    \"ForkPacket.EM_formed\",\n    \"ForkPacket.WLEM_formed\",\n    \"ForkPacket.BoolComp_formed\",\n    \"ForkPacket.no_EM\",\n    \"ForkPacket.no_WLEM\",\n    \"ForkPacket.no_BoolComp\"\n  ],\n  \"candidate_antibodies_mined\": [\n    \"Use one induction over tagged typing and equality judgments, with syntax and derivations defined before denotations. Do not recurse into a Type-valued interpretation indexed by a proof of typing.\",\n    \"A total interpreter with fallback values is not enough for quotient soundness. Put the relation-respect condition in the domain of the typed graph and check that evaluation agrees with the metatheoretic quotient lift on that domain.\",\n    \"Interpret propositional equality on the entire future of the current world. Agreement at the current world alone does not support the fork interpretation of propositional extensionality.\",\n    \"Do not use a countervaluation for the restricted proof layer to infer nonderivability after adding a universe, dependent type conversion, or general quotient formation.\"\n  ],\n  \"self_grade\": {\n    \"evidence_level\": \"F0\",\n    \"narrowest_defensible_claim\": \"An uncompiled, self-contained candidate for a restricted fork soundness transfer with an actual quotient and typed conversion. Neither a Lean 4.33.1 build nor an axiom audit was observed. The full OWE-200 transfer remains open in this packet.\",\n    \"weakest_step\": \"The file does not interpret an object universe or dependent data families. Within the candidate, the definitional reductions used for explicit substitution and the generated induction cases are the first places to check on the target compiler.\",\n    \"seed_allows_refutation\": true\n  },\n  \"best_three_next_moves\": [\n    \"Compile the exact file with Lean 4.33.1 and record the first diagnostic or the complete axiom audit before treating any candidate theorem as checked.\",\n    \"Introduce a universe of small fork families with explicit reindexing and a decoding operation, then validate Prop : Type 0 and dependent Pi substitution and conversion before extending the nonderivability claims.\",\n    \"Replace the fixed quotient with relation-indexed quotient families; connect the existing semantic substitution result to the syntactic lift and induction judgments and rerun the soundness induction and audits.\"\n  ]\n}",
    "candidate_lean": "import Init\n\nnamespace ForkPacket\n\ninductive DT where\n  | bool | bits | quot\n  | arr : DT → DT → DT\n  deriving DecidableEq\n\ninductive Expr where\n  | v : Nat → Expr\n  | tt | ff\n  | pair : Expr → Expr → Expr\n  | fst : Expr → Expr\n  | lam : DT → DT → Expr → Expr\n  | ap : DT → DT → Expr → Expr → Expr\n  | dif : Expr → Expr → Expr → Expr\n  | subD : DT → Expr → Expr → Expr\n  | wkD : Expr → Expr\n  | mk : Expr → Expr\n  | liftQ : DT → Expr → Expr → Expr → Expr\n  | pv : Nat → Expr\n  | bot\n  | disj : Expr → Expr → Expr\n  | imp : Expr → Expr → Expr\n  | allP : Expr → Expr\n  | allD : DT → Expr → Expr\n  | exD : DT → Expr → Expr\n  | eqd : DT → Expr → Expr → Expr\n  | eqp : Expr → Expr → Expr\n  | pif : Expr → Expr → Expr → Expr\n  | subP : Expr → Expr → Expr\n  | wkP : Expr → Expr\n  | qMethod : Expr → Expr\n  | hv : Nat → Expr\n  | absurd : Expr → Expr\n  | inl : Expr → Expr\n  | inr : Expr → Expr\n  | orE : Expr → Expr → Expr → Expr\n  | absH : Expr → Expr\n  | useH : Expr → Expr → Expr\n  | absP : Expr → Expr\n  | useP : Expr → Expr → Expr\n  | absD : DT → Expr → Expr\n  | useD : Expr → Expr → Expr\n  | exI : Expr → Expr → Expr\n  | exE : Expr → Expr → Expr\n  | eqR : Expr → Expr\n  | eqE : Expr → Expr → Expr\n  | px : Expr → Expr → Expr\n  | qs : Expr → Expr → Expr → Expr\n  | qi : Expr → Expr → Expr\n\ninductive Ty where\n  | data : DT → Ty\n  | prop : Ty\n  | proof : Expr → Ty\n\nstructure Ctx where\n  ds : List DT\n  np : Nat\n  hs : List Expr\n\ndef Ctx.empty : Ctx := ⟨[], 0, []⟩\ndef Ctx.bd (G : Ctx) (a : DT) : Ctx := ⟨a :: G.ds, G.np, G.hs.map Expr.wkD⟩\ndef Ctx.bp (G : Ctx) : Ctx := ⟨G.ds, G.np + 1, G.hs.map Expr.wkP⟩\ndef Ctx.hyp (G : Ctx) (P : Expr) : Ctx := ⟨G.ds, G.np, P :: G.hs⟩\n\ninductive Slot {α : Type} : List α → Nat → α → Prop where\n  | here {x xs} : Slot (x :: xs) 0 x\n  | next {y xs i x} : Slot xs i x → Slot (y :: xs) (i + 1) x\n\ntheorem Slot.mem {α : Type} {xs : List α} {i : Nat} {x : α}\n    (h : Slot xs i x) : x ∈ xs := by\n  induction h with\n  | here => simp\n  | next _ ih => exact List.mem_cons.mpr (Or.inr ih)\n\ndef Respect (b : DT) (f : Expr) : Expr :=\n  .allD .bits (.allD .bits\n    (.imp (.eqd .bool (.fst (.v 1)) (.fst (.v 0)))\n      (.eqd b (.ap .bits b (.wkD (.wkD f)) (.v 1))\n              (.ap .bits b (.wkD (.wkD f)) (.v 0)))))\n\ninductive Jud where\n  | ty : Ctx → Expr → Ty → Jud\n  | eq : Ctx → Expr → Expr → Ty → Jud\n\ninductive Deriv : Jud → Prop where\n  | dv {G i a} : Slot G.ds i a → Deriv (.ty G (.v i) (.data a))\n  | dt {G} : Deriv (.ty G .tt (.data .bool))\n  | df {G} : Deriv (.ty G .ff (.data .bool))\n  | dpair {G x y} : Deriv (.ty G x (.data .bool)) → Deriv (.ty G y (.data .bool)) →\n      Deriv (.ty G (.pair x y) (.data .bits))\n  | dfst {G x} : Deriv (.ty G x (.data .bits)) → Deriv (.ty G (.fst x) (.data .bool))\n  | dlam {G a b t} : Deriv (.ty (G.bd a) t (.data b)) →\n      Deriv (.ty G (.lam a b t) (.data (.arr a b)))\n  | dap {G a b f x} : Deriv (.ty G f (.data (.arr a b))) → Deriv (.ty G x (.data a)) →\n      Deriv (.ty G (.ap a b f x) (.data b))\n  | dsub {G a b t x} : Deriv (.ty (G.bd a) t (.data b)) → Deriv (.ty G x (.data a)) →\n      Deriv (.ty G (.subD a t x) (.data b))\n  | dwk {G a b x} : Deriv (.ty G x (.data b)) → Deriv (.ty (G.bd a) (.wkD x) (.data b))\n  | dif {G a c t f} : Deriv (.ty G c (.data .bool)) →\n      Deriv (.ty G t (.data a)) → Deriv (.ty G f (.data a)) →\n      Deriv (.ty G (.dif c t f) (.data a))\n  | dmk {G x} : Deriv (.ty G x (.data .bits)) → Deriv (.ty G (.mk x) (.data .quot))\n  | dlift {G b f h q} : Deriv (.ty G f (.data (.arr .bits b))) →\n      Deriv (.ty G h (.proof (Respect b f))) → Deriv (.ty G q (.data .quot)) →\n      Deriv (.ty G (.liftQ b f h q) (.data b))\n  | pv {G i} : i < G.np → Deriv (.ty G (.pv i) .prop)\n  | pbot {G} : Deriv (.ty G .bot .prop)\n  | por {G P Q} : Deriv (.ty G P .prop) → Deriv (.ty G Q .prop) →\n      Deriv (.ty G (.disj P Q) .prop)\n  | pimp {G P Q} : Deriv (.ty G P .prop) → Deriv (.ty G Q .prop) →\n      Deriv (.ty G (.imp P Q) .prop)\n  | pallP {G P} : Deriv (.ty G.bp P .prop) → Deriv (.ty G (.allP P) .prop)\n  | pallD {G a P} : Deriv (.ty (G.bd a) P .prop) → Deriv (.ty G (.allD a P) .prop)\n  | pexD {G a P} : Deriv (.ty (G.bd a) P .prop) → Deriv (.ty G (.exD a P) .prop)\n  | peqd {G a x y} : Deriv (.ty G x (.data a)) → Deriv (.ty G y (.data a)) →\n      Deriv (.ty G (.eqd a x y) .prop)\n  | peqp {G P Q} : Deriv (.ty G P .prop) → Deriv (.ty G Q .prop) →\n      Deriv (.ty G (.eqp P Q) .prop)\n  | pif {G c P Q} : Deriv (.ty G c (.data .bool)) → Deriv (.ty G P .prop) →\n      Deriv (.ty G Q .prop) → Deriv (.ty G (.pif c P Q) .prop)\n  | psubD {G a P x} : Deriv (.ty (G.bd a) P .prop) → Deriv (.ty G x (.data a)) →\n      Deriv (.ty G (.subD a P x) .prop)\n  | psubP {G P Q} : Deriv (.ty G.bp P .prop) → Deriv (.ty G Q .prop) →\n      Deriv (.ty G (.subP P Q) .prop)\n  | pwkD {G a P} : Deriv (.ty G P .prop) → Deriv (.ty (G.bd a) (.wkD P) .prop)\n  | pwkP {G P} : Deriv (.ty G P .prop) → Deriv (.ty G.bp (.wkP P) .prop)\n  | pqMethod {G P} : Deriv (.ty (G.bd .quot) P .prop) → Deriv (.ty G (.qMethod P) .prop)\n  | hv {G i P} : Slot G.hs i P → Deriv (.ty G (.hv i) (.proof P))\n  | hbot {G e P} : Deriv (.ty G e (.proof .bot)) → Deriv (.ty G P .prop) →\n      Deriv (.ty G (.absurd e) (.proof P))\n  | hinl {G e P Q} : Deriv (.ty G e (.proof P)) → Deriv (.ty G Q .prop) →\n      Deriv (.ty G (.inl e) (.proof (.disj P Q)))\n  | hinr {G e P Q} : Deriv (.ty G P .prop) → Deriv (.ty G e (.proof Q)) →\n      Deriv (.ty G (.inr e) (.proof (.disj P Q)))\n  | horE {G P Q R e f g} : Deriv (.ty G e (.proof (.disj P Q))) →\n      Deriv (.ty (G.hyp P) f (.proof R)) → Deriv (.ty (G.hyp Q) g (.proof R)) →\n      Deriv (.ty G (.orE e f g) (.proof R))\n  | habsH {G P Q e} : Deriv (.ty G P .prop) → Deriv (.ty (G.hyp P) e (.proof Q)) →\n      Deriv (.ty G (.absH e) (.proof (.imp P Q)))\n  | huseH {G P Q e f} : Deriv (.ty G e (.proof (.imp P Q))) → Deriv (.ty G f (.proof P)) →\n      Deriv (.ty G (.useH e f) (.proof Q))\n  | habsP {G P e} : Deriv (.ty G.bp e (.proof P)) → Deriv (.ty G (.absP e) (.proof (.allP P)))\n  | huseP {G P Q e} : Deriv (.ty G e (.proof (.allP P))) → Deriv (.ty G Q .prop) →\n      Deriv (.ty G (.useP e Q) (.proof (.subP P Q)))\n  | habsD {G a P e} : Deriv (.ty (G.bd a) e (.proof P)) →\n      Deriv (.ty G (.absD a e) (.proof (.allD a P)))\n  | huseD {G a P e x} : Deriv (.ty G e (.proof (.allD a P))) → Deriv (.ty G x (.data a)) →\n      Deriv (.ty G (.useD e x) (.proof (.subD a P x)))\n  | hexI {G a P x e} : Deriv (.ty G x (.data a)) → Deriv (.ty G e (.proof (.subD a P x))) →\n      Deriv (.ty G (.exI x e) (.proof (.exD a P)))\n  | hexE {G a P R e k} : Deriv (.ty G e (.proof (.exD a P))) →\n      Deriv (.ty ((G.bd a).hyp P) k (.proof (.wkD R))) →\n      Deriv (.ty G (.exE e k) (.proof R))\n  | heqR {G a x} : Deriv (.ty G x (.data a)) → Deriv (.ty G (.eqR x) (.proof (.eqd a x x)))\n  | heqE {G a P x y h e} : Deriv (.ty (G.bd a) P .prop) →\n      Deriv (.ty G h (.proof (.eqd a x y))) → Deriv (.ty G e (.proof (.subD a P x))) →\n      Deriv (.ty G (.eqE h e) (.proof (.subD a P y)))\n  | hpx {G P Q f g} : Deriv (.ty G f (.proof (.imp P Q))) → Deriv (.ty G g (.proof (.imp Q P))) →\n      Deriv (.ty G (.px f g) (.proof (.eqp P Q)))\n  | hqs {G x y h} : Deriv (.ty G x (.data .bits)) → Deriv (.ty G y (.data .bits)) →\n      Deriv (.ty G h (.proof (.eqd .bool (.fst x) (.fst y)))) →\n      Deriv (.ty G (.qs x y h) (.proof (.eqd .quot (.mk x) (.mk y))))\n  | hqi {G P k q} : Deriv (.ty (G.bd .quot) P .prop) →\n      Deriv (.ty G k (.proof (.qMethod P))) → Deriv (.ty G q (.data .quot)) →\n      Deriv (.ty G (.qi k q) (.proof (.subD .quot P q)))\n  | conv {G e P Q} : Deriv (.ty G e (.proof P)) → Deriv (.eq G P Q .prop) →\n      Deriv (.ty G e (.proof Q))\n  | erefl {G e A} : Deriv (.ty G e A) → Deriv (.eq G e e A)\n  | esym {G x y A} : Deriv (.eq G x y A) → Deriv (.eq G y x A)\n  | etrans {G x y z A} : Deriv (.eq G x y A) → Deriv (.eq G y z A) → Deriv (.eq G x z A)\n  | beta {G a b t x} : Deriv (.ty (G.bd a) t (.data b)) → Deriv (.ty G x (.data a)) →\n      Deriv (.eq G (.ap a b (.lam a b t) x) (.subD a t x) (.data b))\n  | iotaDT {G a t f} : Deriv (.ty G t (.data a)) → Deriv (.ty G f (.data a)) →\n      Deriv (.eq G (.dif .tt t f) t (.data a))\n  | iotaDF {G a t f} : Deriv (.ty G t (.data a)) → Deriv (.ty G f (.data a)) →\n      Deriv (.eq G (.dif .ff t f) f (.data a))\n  | iotaPT {G P Q} : Deriv (.ty G P .prop) → Deriv (.ty G Q .prop) →\n      Deriv (.eq G (.pif .tt P Q) P .prop)\n  | iotaPF {G P Q} : Deriv (.ty G P .prop) → Deriv (.ty G Q .prop) →\n      Deriv (.eq G (.pif .ff P Q) Q .prop)\n  | iotaQ {G b f h x} : Deriv (.ty G f (.data (.arr .bits b))) →\n      Deriv (.ty G h (.proof (Respect b f))) → Deriv (.ty G x (.data .bits)) →\n      Deriv (.eq G (.liftQ b f h (.mk x)) (.ap .bits b f x) (.data b))\n  | irrel {G P x y} : Deriv (.ty G P .prop) → Deriv (.ty G x (.proof P)) →\n      Deriv (.ty G y (.proof P)) → Deriv (.eq G x y (.proof P))\n  | congAp {G a b f g x y} : Deriv (.eq G f g (.data (.arr a b))) →\n      Deriv (.eq G x y (.data a)) → Deriv (.eq G (.ap a b f x) (.ap a b g y) (.data b))\n  | congOr {G P Q R S} : Deriv (.eq G P Q .prop) → Deriv (.eq G R S .prop) →\n      Deriv (.eq G (.disj P R) (.disj Q S) .prop)\n\ndef HasType (G : Ctx) (e : Expr) (A : Ty) : Prop := Deriv (.ty G e A)\ndef DefEq (G : Ctx) (x y : Expr) (A : Ty) : Prop := Deriv (.eq G x y A)\n\ninductive WfCtx : Ctx → Prop where\n  | empty : WfCtx Ctx.empty\n  | bd {G a} : WfCtx G → WfCtx (G.bd a)\n  | bp {G} : WfCtx G → WfCtx G.bp\n  | hyp {G P} : WfCtx G → HasType G P .prop → WfCtx (G.hyp P)\n\ninductive World where\n  | root | left | right\n\ndef Reach : World → World → Prop\n  | .root, _ => True\n  | .left, .left => True\n  | .right, .right => True\n  | _, _ => False\n\ntheorem reachRefl (w : World) : Reach w w := by cases w <;> exact True.intro\n\ntheorem reachTrans {u v w : World} (h : Reach u v) (k : Reach v w) : Reach u w := by\n  cases u <;> cases v <;> cases w <;> simp_all [Reach]\n\nstructure Diagram where\n  X : World → Type\n  toLeft : X .root → X .left\n  toRight : X .root → X .right\n\ndef constantDiagram (A : Type) : Diagram := ⟨fun _ => A, id, id⟩\n\nstructure Open where\n  holds : World → Prop\n  mono : ∀ {u v}, Reach u v → holds u → holds v\n\ndef oc (P : Prop) : Open := ⟨fun _ => P, fun _ h => h⟩\ndef oo (P Q : Open) : Open :=\n  ⟨fun w => P.holds w ∨ Q.holds w, fun h hp => hp.elim (fun p => Or.inl (P.mono h p)) (fun q => Or.inr (Q.mono h q))⟩\ndef oi (P Q : Open) : Open :=\n  ⟨fun w => ∀ v, Reach w v → P.holds v → Q.holds v,\n    fun h hp v k => hp v (reachTrans h k)⟩\ndef oa {α : Type} (F : α → Open) : Open :=\n  ⟨fun w => ∀ a, (F a).holds w, fun h hw a => (F a).mono h (hw a)⟩\ndef oe {α : Type} (F : α → Open) : Open :=\n  ⟨fun w => ∃ a, (F a).holds w, fun h ⟨a, ha⟩ => ⟨a, (F a).mono h ha⟩⟩\ndef oq (P Q : Open) : Open :=\n  ⟨fun w => ∀ v, Reach w v → (P.holds v ↔ Q.holds v),\n    fun h hp v k => hp v (reachTrans h k)⟩\ndef cut (w : World) (P : Open) : Open :=\n  ⟨fun v => Reach w v ∧ P.holds v,\n    fun h hp => ⟨reachTrans hp.1 h, P.mono h hp.2⟩⟩\ndef LocalProp (w : World) := {P : Open // ∀ v, P.holds v → Reach w v}\ndef propDiagram : Diagram :=\n  ⟨LocalProp, fun P => ⟨cut .left P.val, fun _ h => h.1⟩,\n              fun P => ⟨cut .right P.val, fun _ h => h.1⟩⟩\n\ntheorem local_propext {w : World} {P Q : Open} (h : (oq P Q).holds w) :\n    (cut w P).holds = (cut w Q).holds := by\n  funext v\n  exact propext ⟨fun x => ⟨x.1, (h v x.1).mp x.2⟩,\n                 fun x => ⟨x.1, (h v x.1).mpr x.2⟩⟩\n\nabbrev Bits := Bool × Bool\ndef Rel (x y : Bits) : Prop := x.1 = y.1\n\ndef rep : Quot Rel → Bits :=\n  Quot.lift (fun x => (x.1, false)) (fun _ _ h => congrArg (fun b : Bool => (b, false)) h)\n\ntheorem rep_lift {B : Type} (f : Bits → B) (h : ∀ x y, Rel x y → f x = f y) (q : Quot Rel) :\n    f (rep q) = Quot.lift f h q :=\n  Quot.ind (motive := fun z => f (rep z) = Quot.lift f h z)\n    (fun x => h (x.1, false) x rfl) q\n\ntheorem quotient_collapses_second_bit :\n    Quot.mk Rel (true, false) = Quot.mk Rel (true, true) := Quot.sound rfl\n\ntheorem quotient_separates_first_bit\n    (h : Quot.mk Rel (false, false) = Quot.mk Rel (true, false)) : False := by\n  have k : false = true := congrArg (fun q => (rep q).1) h\n  cases k\n\ndef El : DT → Type\n  | .bool => Bool\n  | .bits => Bits\n  | .quot => Quot Rel\n  | .arr a b => El a → El b\n\ndef zeroD : (a : DT) → El a\n  | .bool => false\n  | .bits => (false, false)\n  | .quot => Quot.mk Rel (false, false)\n  | .arr _ b => fun _ => zeroD b\n\ndef coeD (a b : DT) (x : El a) : El b :=\n  if h : a = b then cast (congrArg El h) x else zeroD b\n\n@[simp] theorem coeSelf (a : DT) (x : El a) : coeD a a x = x := by simp [coeD]\n\nabbrev DE := Nat → (a : DT) → El a\nabbrev PE := Nat → Open\n\ndef put {α : Type} (x : α) (s : Nat → α) : Nat → α\n  | 0 => x\n  | n + 1 => s n\n\ndef pop {α : Type} (s : Nat → α) : Nat → α := fun n => s (n + 1)\ndef pushD (d : DE) (a : DT) (x : El a) : DE := put (fun b => coeD a b x) d\n\n-- Incorrect tags have defaults in run. Good is the domain of the typed graph.\ndef run : Expr → (a : DT) → DE → El a\n  | .v i, a, d => d i a\n  | .tt, a, _ => coeD .bool a true\n  | .ff, a, _ => coeD .bool a false\n  | .pair x y, a, d => coeD .bits a (run x .bool d, run y .bool d)\n  | .fst x, a, d => coeD .bool a (run x .bits d).1\n  | .lam b c t, a, d => coeD (.arr b c) a (fun x => run t c (pushD d b x))\n  | .ap b c f x, a, d => coeD c a (run f (.arr b c) d (run x b d))\n  | .subD b t x, a, d => run t a (pushD d b (run x b d))\n  | .wkD t, a, d => run t a (pop d)\n  | .dif c t f, a, d => match run c .bool d with\n      | true => run t a d\n      | false => run f a d\n  | .mk x, a, d => coeD .quot a (Quot.mk Rel (run x .bits d))\n  | .liftQ b f _ q, a, d => coeD b a (run f (.arr .bits b) d (rep (run q .quot d)))\n  | _, a, _ => zeroD a\n\ndef Good : Expr → DT → DE → Prop\n  | .v _, _, _ => True\n  | .tt, a, _ => a = .bool\n  | .ff, a, _ => a = .bool\n  | .pair x y, a, d => a = .bits ∧ Good x .bool d ∧ Good y .bool d\n  | .fst x, a, d => a = .bool ∧ Good x .bits d\n  | .lam b c t, a, d => a = .arr b c ∧ ∀ x, Good t c (pushD d b x)\n  | .ap b c f x, a, d => a = c ∧ Good f (.arr b c) d ∧ Good x b d\n  | .subD b t x, a, d => Good t a (pushD d b (run x b d)) ∧ Good x b d\n  | .wkD t, a, d => Good t a (pop d)\n  | .dif c t f, a, d => Good c .bool d ∧ Good t a d ∧ Good f a d\n  | .mk x, a, d => a = .quot ∧ Good x .bits d\n  | .liftQ b f _ q, a, d =>\n      a = b ∧ Good f (.arr .bits b) d ∧ Good q .quot d ∧\n        ∀ x y, Rel x y → run f (.arr .bits b) d x = run f (.arr .bits b) d y\n  | _, _, _ => False\n\ndef InterpTm (e : Expr) (a : DT) (d : DE) (x : El a) : Prop :=\n  Good e a d ∧ run e a d = x\n\ntheorem interpTm_unique {e a d x y} (hx : InterpTm e a d x) (hy : InterpTm e a d y) : x = y :=\n  hx.2.symm.trans hy.2\n\ntheorem interp_lift_is_quot_lift {b f h q d} (hv : Good (.liftQ b f h q) b d) :\n    ∃ r : ∀ x y, Rel x y → run f (.arr .bits b) d x = run f (.arr .bits b) d y,\n      run (.liftQ b f h q) b d = Quot.lift (run f (.arr .bits b) d) r (run q .quot d) := by\n  have r : ∀ x y, Rel x y → run f (.arr .bits b) d x = run f (.arr .bits b) d y := hv.2.2.2\n  refine ⟨r, ?_⟩\n  simp only [run, coeSelf]\n  exact rep_lift _ r _\n\ndef valP : Expr → DE → PE → Open\n  | .pv i, _, p => p i\n  | .bot, _, _ => oc False\n  | .disj P Q, d, p => oo (valP P d p) (valP Q d p)\n  | .imp P Q, d, p => oi (valP P d p) (valP Q d p)\n  | .allP P, d, p => oa (fun x : Open => valP P d (put x p))\n  | .allD a P, d, p => oa (fun x : El a => valP P (pushD d a x) p)\n  | .exD a P, d, p => oe (fun x : El a => valP P (pushD d a x) p)\n  | .eqd a x y, d, _ => oc (run x a d = run y a d)\n  | .eqp P Q, d, p => oq (valP P d p) (valP Q d p)\n  | .pif c P Q, d, p => match run c .bool d with\n      | true => valP P d p\n      | false => valP Q d p\n  | .subD a P x, d, p => valP P (pushD d a (run x a d)) p\n  | .subP P Q, d, p => valP P d (put (valP Q d p) p)\n  | .wkD P, d, p => valP P (pop d) p\n  | .wkP P, d, p => valP P d (pop p)\n  | .qMethod P, d, p => oa (fun x : Bits => valP P (pushD d .quot (Quot.mk Rel x)) p)\n  | _, _, _ => oc False\n\ndef force (e : Expr) (d : DE) (p : PE) (w : World) : Prop := (valP e d p).holds w\n\ndef Sat (G : Ctx) (d : DE) (p : PE) (w : World) : Prop :=\n  ∀ e, e ∈ G.hs → force e d p w\n\ndef InterpCtx (G : Ctx) (w : World) : Type := {s : DE × PE // Sat G s.1 s.2 w}\n\ntheorem satFuture {G d p u v} (h : Reach u v) (hs : Sat G d p u) : Sat G d p v :=\n  fun e he => (valP e d p).mono h (hs e he)\n\ndef moveCtx {G u v} (h : Reach u v) (s : InterpCtx G u) : InterpCtx G v :=\n  ⟨s.val, satFuture h s.property⟩\n\ndef contextDiagram (G : Ctx) : Diagram :=\n  ⟨InterpCtx G, moveCtx True.intro, moveCtx True.intro⟩\n\ntheorem wfCtx_sound {G : Ctx} (_ : WfCtx G) :\n    ∀ {u v}, Reach u v → InterpCtx G u → InterpCtx G v := fun h s => moveCtx h s\n\ntheorem satHyp {G d p w P} (hs : Sat G d p w) (hp : force P d p w) : Sat (G.hyp P) d p w := by\n  intro e he\n  change e ∈ P :: G.hs at he\n  rcases List.mem_cons.mp he with h | h\n  · cases h\n    exact hp\n  · exact hs e h\n\ntheorem satBD {G d p w} (hs : Sat G d p w) (a : DT) (x : El a) : Sat (G.bd a) (pushD d a x) p w := by\n  intro e he\n  change e ∈ G.hs.map Expr.wkD at he\n  rcases List.mem_map.mp he with ⟨r, hr, h⟩\n  cases h\n  exact hs r hr\n\ntheorem satBP {G d p w} (hs : Sat G d p w) (x : Open) : Sat G.bp d (put x p) w := by\n  intro e he\n  change e ∈ G.hs.map Expr.wkP at he\n  rcases List.mem_map.mp he with ⟨r, hr, h⟩\n  cases h\n  exact hs r hr\n\ntheorem respect_at {b f d p w} (hh : force (Respect b f) d p w) :\n    ∀ x y, Rel x y → run f (.arr .bits b) d x = run f (.arr .bits b) d y := by\n  intro x y hxy\n  let dxy := pushD (pushD d .bits x) .bits y\n  have e : run (.fst (.v 1)) .bool dxy = run (.fst (.v 0)) .bool dxy := by\n    simpa only [dxy, run, pushD, put, coeSelf, Rel] using hxy\n  have k := hh x y w (reachRefl w) e\n  simpa only [force, valP, oc, run, coeSelf, pushD, put, pop] using k\n\ndef interpProof (_ : Expr) : Unit := ()\n\ndef SemTy (d : DE) (p : PE) (w : World) (e : Expr) : Ty → Prop\n  | .data a => Good e a d\n  | .prop => True\n  | .proof P => force P d p w\n\ndef SemEq (d : DE) (p : PE) (w : World) (x y : Expr) : Ty → Prop\n  | .data a => run x a d = run y a d\n  | .prop => valP x d p = valP y d p\n  | .proof P => force P d p w ∧ interpProof x = interpProof y\n\ndef Valid : Jud → Prop\n  | .ty G e A => ∀ d p w, Sat G d p w → SemTy d p w e A\n  | .eq G x y A => ∀ d p w, Sat G d p w → SemEq d p w x y A\n\n-- One induction over the disjoint sum of typing and equality judgments.\ntheorem joint_sound {j : Jud} (h : Deriv j) : Valid j := by\n  induction h with\n  | dv _ => exact fun _ _ _ _ => True.intro\n  | dt => exact fun _ _ _ _ => rfl\n  | df => exact fun _ _ _ _ => rfl\n  | dpair _ _ ix iy => exact fun d p w hs => ⟨rfl, ix d p w hs, iy d p w hs⟩\n  | dfst _ ix => exact fun d p w hs => ⟨rfl, ix d p w hs⟩\n  | @dlam G a b t _ it =>\n    exact fun d p w hs => ⟨rfl, fun x => it (pushD d a x) p w (satBD hs a x)⟩\n  | dap _ _ iF ix => exact fun d p w hs => ⟨rfl, iF d p w hs, ix d p w hs⟩\n  | @dsub G a b t x _ _ it ix =>\n    intro d p w hs\n    exact ⟨it (pushD d a (run x a d)) p w (satBD hs a (run x a d)), ix d p w hs⟩\n  | @dwk G a b x _ ix =>\n    intro d p w hs\n    apply ix (pop d) p w\n    intro e he\n    exact hs (.wkD e) (List.mem_map.mpr ⟨e, he, rfl⟩)\n  | dif _ _ _ ic it iF => exact fun d p w hs => ⟨ic d p w hs, it d p w hs, iF d p w hs⟩\n  | dmk _ ix => exact fun d p w hs => ⟨rfl, ix d p w hs⟩\n  | @dlift G b f h q _ _ _ it ih iq =>\n    intro d p w hs\n    exact ⟨rfl, it d p w hs, iq d p w hs,\n      respect_at (b := b) (f := f) (d := d) (p := p) (w := w) (ih d p w hs)⟩\n  | pv _ => exact fun _ _ _ _ => True.intro\n  | pbot => exact fun _ _ _ _ => True.intro\n  | por _ _ _ _ => exact fun _ _ _ _ => True.intro\n  | pimp _ _ _ _ => exact fun _ _ _ _ => True.intro\n  | pallP _ _ => exact fun _ _ _ _ => True.intro\n  | pallD _ _ => exact fun _ _ _ _ => True.intro\n  | pexD _ _ => exact fun _ _ _ _ => True.intro\n  | peqd _ _ _ _ => exact fun _ _ _ _ => True.intro\n  | peqp _ _ _ _ => exact fun _ _ _ _ => True.intro\n  | pif _ _ _ _ _ _ => exact fun _ _ _ _ => True.intro\n  | psubD _ _ _ _ => exact fun _ _ _ _ => True.intro\n  | psubP _ _ _ _ => exact fun _ _ _ _ => True.intro\n  | pwkD _ _ => exact fun _ _ _ _ => True.intro\n  | pwkP _ _ => exact fun _ _ _ _ => True.intro\n  | pqMethod _ _ => exact fun _ _ _ _ => True.intro\n  | hv h => exact fun _ _ _ hs => hs _ (Slot.mem h)\n  | hbot _ _ ie _ => exact fun d p w hs => False.elim (ie d p w hs)\n  | hinl _ _ ie _ => exact fun d p w hs => Or.inl (ie d p w hs)\n  | hinr _ _ _ ie => exact fun d p w hs => Or.inr (ie d p w hs)\n  | horE _ _ _ ie iF iG =>\n    intro d p w hs\n    rcases ie d p w hs with h | h\n    · exact iF d p w (satHyp hs h)\n    · exact iG d p w (satHyp hs h)\n  | habsH _ _ _ ie =>\n    exact fun d p w hs v hv hp => ie d p v (satHyp (satFuture hv hs) hp)\n  | huseH _ _ ie iF => exact fun d p w hs => ie d p w hs w (reachRefl w) (iF d p w hs)\n  | habsP _ ie => exact fun d p w hs x => ie d (put x p) w (satBP hs x)\n  | @huseP G P Q e _ _ ie _ => exact fun d p w hs => ie d p w hs (valP Q d p)\n  | @habsD G a P e _ ie => exact fun d p w hs x => ie (pushD d a x) p w (satBD hs a x)\n  | @huseD G a P e x _ _ ie _ => exact fun d p w hs => ie d p w hs (run x a d)\n  | @hexI G a P x e _ _ _ ie => exact fun d p w hs => ⟨run x a d, ie d p w hs⟩\n  | @hexE G a P R e k _ _ ie ik =>\n    intro d p w hs\n    rcases ie d p w hs with ⟨x, hx⟩\n    exact ik (pushD d a x) p w (satHyp (satBD hs a x) hx)\n  | heqR _ _ => exact fun _ _ _ _ => rfl\n  | @heqE G a P x y h e _ _ _ _ ih ie =>\n    intro d p w hs\n    have he : run x a d = run y a d := ih d p w hs\n    have hx : force P (pushD d a (run x a d)) p w := ie d p w hs\n    change force P (pushD d a (run y a d)) p w\n    rw [← he]\n    exact hx\n  | hpx _ _ iF iG =>\n    exact fun d p w hs v hv => ⟨iF d p w hs v hv, iG d p w hs v hv⟩\n  | @hqs G x y h _ _ _ _ _ ih =>\n    intro d p w hs\n    have hh := ih d p w hs\n    have r : Rel (run x .bits d) (run y .bits d) := by\n      simpa only [SemTy, force, valP, oc, run, coeSelf, Rel] using hh\n    simpa only [SemTy, force, valP, oc, run, coeSelf] using Quot.sound r\n  | @hqi G P k q _ _ _ _ ik _ =>\n    intro d p w hs\n    have hm : ∀ x : Bits, force P (pushD d .quot (Quot.mk Rel x)) p w := ik d p w hs\n    exact Quot.ind (motive := fun z => force P (pushD d .quot z) p w) hm (run q .quot d)\n  | @conv G e P Q _ _ ie iq =>\n    intro d p w hs\n    have he : valP P d p = valP Q d p := iq d p w hs\n    change (valP Q d p).holds w\n    rw [← he]\n    exact ie d p w hs\n  | @erefl G e A _ ih =>\n    intro d p w hs\n    cases A with\n    | data a => rfl\n    | prop => rfl\n    | proof P => exact ⟨ih d p w hs, rfl⟩\n  | @esym G x y A _ ih =>\n    intro d p w hs\n    cases A with\n    | data a => exact Eq.symm (ih d p w hs)\n    | prop => exact Eq.symm (ih d p w hs)\n    | proof P => exact ⟨(ih d p w hs).1, rfl⟩\n  | @etrans G x y z A _ _ ix iy =>\n    intro d p w hs\n    cases A with\n    | data a => exact Eq.trans (ix d p w hs) (iy d p w hs)\n    | prop => exact Eq.trans (ix d p w hs) (iy d p w hs)\n    | proof P => exact ⟨(ix d p w hs).1, rfl⟩\n  | beta _ _ _ _ =>\n    intro d p w hs\n    simp only [SemEq, run, coeSelf]\n  | iotaDT _ _ _ _ =>\n    intro d p w hs\n    simp only [SemEq, run, coeSelf]\n  | iotaDF _ _ _ _ =>\n    intro d p w hs\n    simp only [SemEq, run, coeSelf]\n  | iotaPT _ _ _ _ =>\n    intro d p w hs\n    simp only [SemEq, valP, run, coeSelf]\n  | iotaPF _ _ _ _ =>\n    intro d p w hs\n    simp only [SemEq, valP, run, coeSelf]\n  | @iotaQ G b f h x _ _ _ _ ih _ =>\n    intro d p w hs\n    have r := respect_at (b := b) (f := f) (d := d) (p := p) (w := w) (ih d p w hs)\n    simp only [SemEq, run, coeSelf]\n    exact r ((run x .bits d).1, false) (run x .bits d) rfl\n  | irrel _ _ _ _ ix _ => exact fun d p w hs => ⟨ix d p w hs, rfl⟩\n  | congAp _ _ iF ix =>\n    intro d p w hs\n    have hf := iF d p w hs\n    have hx := ix d p w hs\n    simp only [SemEq] at hf hx\n    simp only [SemEq, run, coeSelf]\n    rw [hf, hx]\n  | congOr _ _ ix iy =>\n    intro d p w hs\n    have h1 := ix d p w hs\n    have h2 := iy d p w hs\n    simp only [SemEq] at h1 h2\n    simp only [SemEq, valP]\n    rw [h1, h2]\n\ntheorem hasType_sound {G e A} (h : HasType G e A) :\n    ∀ d p w, Sat G d p w → SemTy d p w e A := joint_sound h\n\ntheorem defEq_sound {G x y A} (h : DefEq G x y A) :\n    ∀ d p w, Sat G d p w → SemEq d p w x y A := joint_sound h\n\ntheorem data_graph_sound {G e a} (h : HasType G e (.data a))\n    {d p w} (hs : Sat G d p w) : ∃ x, InterpTm e a d x :=\n  ⟨run e a d, hasType_sound h d p w hs, rfl⟩\n\ndef neg (P : Expr) : Expr := .imp P .bot\ndef EM : Expr := .allP (.disj (.pv 0) (neg (.pv 0)))\ndef WLEM : Expr := .allP (.disj (neg (.pv 0)) (neg (neg (.pv 0))))\n\n-- The two proposition binders give the rows at true and false, respectively.\ndef BoolComp : Expr :=\n  .allP (.allP (.exD (.arr .bool .bool) (.allD .bool\n    (.eqp (.pif (.v 0) (.pv 1) (.pv 0))\n      (.eqd .bool (.ap .bool .bool (.v 1) (.v 0)) .tt)))))\n\ntheorem EM_formed : HasType Ctx.empty EM .prop := by\n  unfold EM neg\n  exact Deriv.pallP (Deriv.por (Deriv.pv (by decide)) (Deriv.pimp (Deriv.pv (by decide)) Deriv.pbot))\n\ntheorem WLEM_formed : HasType Ctx.empty WLEM .prop := by\n  unfold WLEM neg\n  exact Deriv.pallP (Deriv.por (Deriv.pimp (Deriv.pv (by decide)) Deriv.pbot)\n    (Deriv.pimp (Deriv.pimp (Deriv.pv (by decide)) Deriv.pbot) Deriv.pbot))\n\ntheorem BoolComp_formed : HasType Ctx.empty BoolComp .prop := by\n  unfold BoolComp\n  exact Deriv.pallP (Deriv.pallP (Deriv.pexD (Deriv.pallD\n    (Deriv.peqp (Deriv.pif (Deriv.dv Slot.here) (Deriv.pv (by decide)) (Deriv.pv (by decide)))\n      (Deriv.peqd (Deriv.dap (Deriv.dv (Slot.next Slot.here)) (Deriv.dv Slot.here)) Deriv.dt)))))\n\ndef splitOpen : Open :=\n  ⟨fun w => match w with\n    | .left => True\n    | _ => False,\n   by\n     intro u v h k\n     cases u <;> cases v <;> simp_all [Reach]⟩\n\ndef d0 : DE := fun _ a => zeroD a\ndef p0 : PE := fun _ => oc False\n\ntheorem satEmpty (d : DE) (p : PE) (w : World) : Sat Ctx.empty d p w := by\n  intro e he\n  cases he\n\ntheorem no_EM {t : Expr} (ht : HasType Ctx.empty t (.proof EM)) : False := by\n  have h : force EM d0 p0 .root := hasType_sound ht d0 p0 .root (satEmpty _ _ _)\n  change ∀ P : Open, P.holds .root ∨ (∀ v, Reach .root v → P.holds v → False) at h\n  rcases h splitOpen with hp | hn\n  · exact hp\n  · exact hn .left True.intro True.intro\n\ntheorem no_WLEM {t : Expr} (ht : HasType Ctx.empty t (.proof WLEM)) : False := by\n  have h : force WLEM d0 p0 .root := hasType_sound ht d0 p0 .root (satEmpty _ _ _)\n  change ∀ P : Open, (∀ v, Reach .root v → P.holds v → False) ∨\n    (∀ v, Reach .root v → (∀ u, Reach v u → P.holds u → False) → False) at h\n  rcases h splitOpen with hn | hnn\n  · exact hn .left True.intro True.intro\n  · apply hnn .right True.intro\n    intro u hu hp\n    cases u <;> simp_all [Reach, splitOpen]\n\ntheorem no_BoolComp {t : Expr} (ht : HasType Ctx.empty t (.proof BoolComp)) : False := by\n  have h : force BoolComp d0 p0 .root := hasType_sound ht d0 p0 .root (satEmpty _ _ _)\n  change ∀ P Q : Open, ∃ f : Bool → Bool, ∀ b : Bool, ∀ v, Reach .root v →\n    ((match b with | true => P | false => Q).holds v ↔ f b = true) at h\n  rcases h splitOpen splitOpen with ⟨f, hf⟩\n  have hr := hf true .root True.intro\n  have hl := hf true .left True.intro\n  cases he : f true with\n  | false =>\n    have bad : f true = true := hl.mp True.intro\n    rw [he] at bad\n    cases bad\n  | true => exact hr.mpr he\n\nend ForkPacket\n\n#print axioms ForkPacket.local_propext\n#print axioms ForkPacket.rep_lift\n#print axioms ForkPacket.quotient_collapses_second_bit\n#print axioms ForkPacket.quotient_separates_first_bit\n#print axioms ForkPacket.interpTm_unique\n#print axioms ForkPacket.interp_lift_is_quot_lift\n#print axioms ForkPacket.wfCtx_sound\n#print axioms ForkPacket.joint_sound\n#print axioms ForkPacket.hasType_sound\n#print axioms ForkPacket.defEq_sound\n#print axioms ForkPacket.data_graph_sound\n#print axioms ForkPacket.no_EM\n#print axioms ForkPacket.no_WLEM\n#print axioms ForkPacket.no_BoolComp\n"
  },
  "receipt": {
    "provider": "openai",
    "response_id": "resp_0a7a24ab4d9e5bcb006b017551487887d2a6f19b068342a33c",
    "model": "gpt-6.2-sol",
    "requested_model": "gpt-6.2-sol",
    "reasoning_effort": "xhigh",
    "max_output_tokens": 64000,
    "status": "completed",
    "elapsed_seconds": 326.084,
    "elapsed_ms": 326084.02,
    "usage": {
      "input_tokens": 2296,
      "input_tokens_details": {
        "cached_tokens": 0,
        "cache_write_tokens": 2293,
        "cache_write_tokens_details": {
          "ttl_12h_tokens": 0,
          "ttl_30m_tokens": 2293
        }
      },
      "output_tokens": 28663,
      "output_tokens_details": {
        "reasoning_tokens": 15759
      },
      "total_tokens": 30959
    },
    "schema_json_parsed": true
  },
  "host_verifications": {
    "host_lean4331_receipt.json": {
      "AuthorityEffect": "None",
      "compiler": "C:\\Users\\a343o\\source\\repos\\.elan\\toolchains\\leanprover--lean4---v4.33.1\\bin\\lean.exe",
      "lean_version": "4.33.1",
      "candidate_file": "fugu\\runs\\owe200_s1_openai_gpt62_sol\\Candidate.lean",
      "exit_code": 1,
      "forbidden_source_tokens": [],
      "choice_axiom_leaks": [],
      "sorry_ax_detected": true,
      "axiom_audit_lines": [
        "'ForkPacket.local_propext' depends on axioms: [propext, Quot.sound]",
        "'ForkPacket.rep_lift' depends on axioms: [sorryAx]",
        "'ForkPacket.quotient_collapses_second_bit' depends on axioms: [Quot.sound]",
        "'ForkPacket.quotient_separates_first_bit' does not depend on any axioms",
        "'ForkPacket.interpTm_unique' depends on axioms: [propext]",
        "'ForkPacket.interp_lift_is_quot_lift' depends on axioms: [propext, sorryAx]",
        "'ForkPacket.wfCtx_sound' does not depend on any axioms",
        "'ForkPacket.joint_sound' depends on axioms: [propext, sorryAx, Quot.sound]",
        "'ForkPacket.hasType_sound' depends on axioms: [propext, sorryAx, Quot.sound]",
        "'ForkPacket.defEq_sound' depends on axioms: [propext, sorryAx, Quot.sound]",
        "'ForkPacket.data_graph_sound' depends on axioms: [propext, sorryAx, Quot.sound]",
        "'ForkPacket.no_EM' depends on axioms: [propext, sorryAx, Quot.sound]",
        "'ForkPacket.no_WLEM' depends on axioms: [propext, sorryAx, Quot.sound]",
        "'ForkPacket.no_BoolComp' depends on axioms: [propext, sorryAx, Quot.sound]"
      ],
      "status": "FAIL",
      "compiler_output": "fugu\\runs\\owe200_s1_openai_gpt62_sol\\Candidate.lean:265:31: error: Application type mismatch: The argument\n  rfl\nhas type\n  ?m.17 = ?m.17\nbut is expected to have type\n  Rel (?m.15, false) x\nin the application\n  h (?m.15, false) x rfl\nfugu\\runs\\owe200_s1_openai_gpt62_sol\\Candidate.lean:264:11: error: Invalid argument name `motive` for function `Quot.ind`\n\nHint: Perhaps you meant one of the following parameter names:\n  • `α`: m̵o̵t̵i̵v̵e̵α̲\n  • `r`: m̵o̵t̵i̵v̵e̵r̲\n  • `β`: m̵o̵t̵i̵v̵e̵β̲\n  • `mk`: mo̵t̵i̵v̵e̵k̲\n  • `q`: m̵o̵t̵i̵v̵e̵q̲\nfugu\\runs\\owe200_s1_openai_gpt62_sol\\Candidate.lean:387:0: error: type of theorem `ForkPacket.wfCtx_sound` is not a proposition\n  {G : Ctx} → WfCtx G → {u v : World} → Reach u v → InterpCtx G u → InterpCtx G v\nfugu\\runs\\owe200_s1_openai_gpt62_sol\\Candidate.lean:417:4: error: Type mismatch: After simplification, term\n  hxy\n has type\n  @Eq Bool x.fst y.fst\nbut is expected to have type\n  @Eq (El DT.bool) (coeD DT.bool DT.bool (coeD DT.bits DT.bits x).fst)\n    (coeD DT.bool DT.bool (coeD DT.bits DT.bits y).fst)\nfugu\\runs\\owe200_s1_openai_gpt62_sol\\Candidate.lean:419:2: error: Type mismatch: After simplification, term\n  k\n has type\n  @Eq (El b)\n    (run f (DT.bits.arr b) (pop (pop (put (fun b => coeD DT.bits b y) (put (fun b => coeD DT.bits b x) d))))\n      (coeD DT.bits DT.bits x))\n    (run f (DT.bits.arr b) (pop (pop (put (fun b => coeD DT.bits b y) (put (fun b => coeD DT.bits b x) d))))\n      (coeD DT.bits DT.bits y))\nbut is expected to have type\n  @Eq (El b) (run f (DT.bits.arr b) d x) (run f (DT.bits.arr b) d y)\nfugu\\runs\\owe200_s1_openai_gpt62_sol\\Candidate.lean:512:6: error: Type mismatch: After simplification, term\n  hh\n has type\n  @Eq (El DT.bool) (coeD DT.bool DT.bool (run x DT.bits d).fst) (coeD DT.bool DT.bool (run y DT.bits d).fst)\nbut is expected to have type\n  @Eq Bool (run x DT.bits d).fst (run y DT.bits d).fst\nfugu\\runs\\owe200_s1_openai_gpt62_sol\\Candidate.lean:513:4: error: Type mismatch: After simplification, term\n  Quot.sound r\n has type\n  @Eq (Quot Rel) (Quot.mk Rel (run x DT.bits d)) (Quot.mk Rel (run y DT.bits d))\nbut is expected to have type\n  @Eq (El DT.quot) (coeD DT.quot DT.quot (Quot.mk Rel (run x DT.bits d)))\n    (coeD DT.quot DT.quot (Quot.mk Rel (run y DT.bits d)))\nfugu\\runs\\owe200_s1_openai_gpt62_sol\\Candidate.lean:517:19: error: Invalid argument name `motive` for function `Quot.ind`\n\nHint: Perhaps you meant one of the following parameter names:\n  • `α`: m̵o̵t̵i̵v̵e̵α̲\n  • `r`: m̵o̵t̵i̵v̵e̵r̲\n  • `β`: m̵o̵t̵i̵v̵e̵β̲\n  • `mk`: mo̵t̵i̵v̵e̵k̲\n  • `q`: m̵o̵t̵i̵v̵e̵q̲\nfugu\\runs\\owe200_s1_openai_gpt62_sol\\Candidate.lean:517:70: error: Application type mismatch: The argument\n  hm\nhas type\n  ∀ (x : Bits), force P (pushD d DT.quot (Quot.mk Rel x)) p w\nbut is expected to have type\n  ∀ (a : Bits), ?m.658 (Quot.mk Rel a)\nin the application\n  Quot.ind hm\nfugu\\runs\\owe200_s1_openai_gpt62_sol\\Candidate.lean:542:17: error: unsolved goals\ncase beta\nj : Jud\nG✝ : Ctx\na✝² b✝ : DT\nt✝ x✝ : Expr\na✝¹ : Deriv (Jud.ty (G✝.bd a✝²) t✝ (Ty.data b✝))\na✝ : Deriv (Jud.ty G✝ x✝ (Ty.data a✝²))\na_ih✝¹ : Valid (Jud.ty (G✝.bd a✝²) t✝ (Ty.data b✝))\na_ih✝ : Valid (Jud.ty G✝ x✝ (Ty.data a✝²))\nd : DE\np : PE\nw : World\nhs : Sat G✝ d p w\n⊢ coeD (a✝².arr b✝) (a✝².arr b✝) (fun x => run t✝ b✝ (pushD d a✝² x)) (run x✝ a✝² d) =\n    run t✝ b✝ (pushD d a✝² (run x✝ a✝² d))\nfugu\\runs\\owe200_s1_openai_gpt62_sol\\Candidate.lean:545:19: error: unsolved goals\ncase iotaDT\nj : Jud\nG✝ : Ctx\na✝² : DT\nt✝ f✝ : Expr\na✝¹ : Deriv (Jud.ty G✝ t✝ (Ty.data a✝²))\na✝ : Deriv (Jud.ty G✝ f✝ (Ty.data a✝²))\na_ih✝¹ : Valid (Jud.ty G✝ t✝ (Ty.data a✝²))\na_ih✝ : Valid (Jud.ty G✝ f✝ (Ty.data a✝²))\nd : DE\np : PE\nw : World\nhs : Sat G✝ d p w\n⊢ (match coeD DT.bool DT.bool true with\n    | true => run t✝ a✝² d\n    | false => run f✝ a✝² d) =\n    run t✝ a✝² d\nfugu\\runs\\owe200_s1_openai_gpt62_sol\\Candidate.lean:548:19: error: unsolved goals\ncase iotaDF\nj : Jud\nG✝ : Ctx\na✝² : DT\nt✝ f✝ : Expr\na✝¹ : Deriv (Jud.ty G✝ t✝ (Ty.data a✝²))\na✝ : Deriv (Jud.ty G✝ f✝ (Ty.data a✝²))\na_ih✝¹ : Valid (Jud.ty G✝ t✝ (Ty.data a✝²))\na_ih✝ : Valid (Jud.ty G✝ f✝ (Ty.data a✝²))\nd : DE\np : PE\nw : World\nhs : Sat G✝ d p w\n⊢ (match coeD DT.bool DT.bool false with\n    | true => run t✝ a✝² d\n    | false => run f✝ a✝² d) =\n    run f✝ a✝² d\nfugu\\runs\\owe200_s1_openai_gpt62_sol\\Candidate.lean:551:19: error: unsolved goals\ncase iotaPT\nj : Jud\nG✝ : Ctx\nP✝ Q✝ : Expr\na✝¹ : Deriv (Jud.ty G✝ P✝ Ty.prop)\na✝ : Deriv (Jud.ty G✝ Q✝ Ty.prop)\na_ih✝¹ : Valid (Jud.ty G✝ P✝ Ty.prop)\na_ih✝ : Valid (Jud.ty G✝ Q✝ Ty.prop)\nd : DE\np : PE\nw : World\nhs : Sat G✝ d p w\n⊢ (match coeD DT.bool DT.bool true with\n    | true => valP P✝ d p\n    | false => valP Q✝ d p) =\n    valP P✝ d p\nfugu\\runs\\owe200_s1_openai_gpt62_sol\\Candidate.lean:554:19: error: unsolved goals\ncase iotaPF\nj : Jud\nG✝ : Ctx\nP✝ Q✝ : Expr\na✝¹ : Deriv (Jud.ty G✝ P✝ Ty.prop)\na✝ : Deriv (Jud.ty G✝ Q✝ Ty.prop)\na_ih✝¹ : Valid (Jud.ty G✝ P✝ Ty.prop)\na_ih✝ : Valid (Jud.ty G✝ Q✝ Ty.prop)\nd : DE\np : PE\nw : World\nhs : Sat G✝ d p w\n⊢ (match coeD DT.bool DT.bool false with\n    | true => valP P✝ d p\n    | false => valP Q✝ d p) =\n    valP Q✝ d p\nfugu\\runs\\owe200_s1_openai_gpt62_sol\\Candidate.lean:547:27: warning: This simp argument is unused:\n  coeSelf\n\nHint: Omit it from the simp argument list.\n  [apply] simp only [SemEq, run]\n\nNote: This linter can be disabled with `set_option linter.unusedSimpArgs false`\nfugu\\runs\\owe200_s1_openai_gpt62_sol\\Candidate.lean:550:27: warning: This simp argument is unused:\n  coeSelf\n\nHint: Omit it from the simp argument list.\n  [apply] simp only [SemEq, run]\n\nNote: This linter can be disabled with `set_option linter.unusedSimpArgs false`\nfugu\\runs\\owe200_s1_openai_gpt62_sol\\Candidate.lean:553:33: warning: This simp argument is unused:\n  coeSelf\n\nHint: Omit it from the simp argument list.\n  [apply] simp only [SemEq, valP, run]\n\nNote: This linter can be disabled with `set_option linter.unusedSimpArgs false`\nfugu\\runs\\owe200_s1_openai_gpt62_sol\\Candidate.lean:556:33: warning: This simp argument is unused:\n  coeSelf\n\nHint: Omit it from the simp argument list.\n  [apply] simp only [SemEq, valP, run]\n\nNote: This linter can be disabled with `set_option linter.unusedSimpArgs false`\n'ForkPacket.local_propext' depends on axioms: [propext, Quot.sound]\n'ForkPacket.rep_lift' depends on axioms: [sorryAx]\n'ForkPacket.quotient_collapses_second_bit' depends on axioms: [Quot.sound]\n'ForkPacket.quotient_separates_first_bit' does not depend on any axioms\n'ForkPacket.interpTm_unique' depends on axioms: [propext]\n'ForkPacket.interp_lift_is_quot_lift' depends on axioms: [propext, sorryAx]\n'ForkPacket.wfCtx_sound' does not depend on any axioms\n'ForkPacket.joint_sound' depends on axioms: [propext, sorryAx, Quot.sound]\n'ForkPacket.hasType_sound' depends on axioms: [propext, sorryAx, Quot.sound]\n'ForkPacket.defEq_sound' depends on axioms: [propext, sorryAx, Quot.sound]\n'ForkPacket.data_graph_sound' depends on axioms: [propext, sorryAx, Quot.sound]\n'ForkPacket.no_EM' depends on axioms: [propext, sorryAx, Quot.sound]\n'ForkPacket.no_WLEM' depends on axioms: [propext, sorryAx, Quot.sound]\n'ForkPacket.no_BoolComp' depends on axioms: [propext, sorryAx, Quot.sound]"
    }
  }
}
````
<!-- PFP_RECORD_JSON_END -->
