---
schema_version: fugu.pfp-combined-record.v1
authority_effect: None
record_id: owe200_s2_openai_gpt62_sol
record_kind: symbol_game_run
prompt_id: OWE200_SEED_02_DIACONESCU_FORK_SOUNDNESS
generation_id: 1
family_name: owe200_fork_soundness_family
parents:
- OWE200_SEED_01_FORK_DEFEQ_SOUNDNESS
provider: openai
model: gpt-6.2-sol
status: completed
---

# owe200_s2_openai_gpt62_sol

| Field | Value |
|---|---|
| `generation_id` | `1` |
| `prompt_id` | `OWE200_SEED_02_DIACONESCU_FORK_SOUNDNESS` |
| `family_name` | `owe200_fork_soundness_family` |
| `parents` | `['OWE200_SEED_01_FORK_DEFEQ_SOUNDNESS']` |
| `record_kind` | `symbol_game_run` |
| `provider` | `openai` |
| `model` | `gpt-6.2-sol` |
| `status` | `completed` |
| `source_files` | `fugu/runs/owe200_s2_openai_gpt62_sol/Candidate.lean, fugu/runs/owe200_s2_openai_gpt62_sol/host_lean4331_receipt.json, fugu/runs/owe200_s2_openai_gpt62_sol/raw_output.txt, fugu/runs/owe200_s2_openai_gpt62_sol/receipt.json, fugu/runs/owe200_s2_openai_gpt62_sol/rendered_prompt.json, fugu/runs/owe200_s2_openai_gpt62_sol/response.json` |

## Operads

- **Mode:** `operad_packet`
- **Source Packet:** `fugu/packets/owe200_seed_02_diaconescu_fork_soundness.yaml`
- **Template:** `templates/lean_soundness_operad.yaml`

### Licensed Operators

- Op_world_indexed_diagram: each data type denotes a genuine Diagram (X : World → Type, toLeft : X .root → X .left, toRight : X .root → X .right) and each data term denotes a natural family (w : World) → Env G w → X w commuting with toLeft and toRight
- Op_metatheory_quot_lift: for `DT.quot A R` where `R` is ANY well-typed object relation on `A` in context, define `(X_quot w γ) := Quot (fun x y : X_A w γ => force R ... w)`. Monotonicity of `force R` along `root -> left/right` induces `toLeft_Q` and `toRight_Q` via Lean's `Quot.lift` + `Quot.sound` with ZERO section `rep` and ZERO `Classical.choice`, and `Quot.lift` on `Quot.mk` computes by `rfl`!
- Op_diaconescu_positive_control: prove inside the Lean file that Diaconescu's quotient `Quot Bool (fun x y => x = y ∨ P)` and its surjectivity `∀ q, ∃ b : Bool, mk b = q` ARE derivable in `HasType`, while `EM`, `WLEM`, and `BoolComp` remain unprovable!

### Operad Wireframe Layers

```yaml
layer_0_environment:
  host_compiler: Lean v4.33.1 (`import Init` only)
  allowed_axioms: Only `propext` and `Quot.sound` (zero `Classical.choice`, zero `sorryAx`)
  semantic_carrier: 'Genuine Fork Diagrams (X : World → Type with natural transition
    maps along root → left and root → right)'
layer_1_tree_skeleton:
  operators:
  - g1 := Syntax & Judgments (`HasType`, `DefEq`) with `Prop`, data types including
    `Bool`, arrows `A → B`, and general `Quot A R` parameterized by an object-language
    formula `R` (capable of referencing proposition variables `pv i`, so Diaconescu's
    relation `x = y ∨ P` is included!), with beta, Bool iota, `Quot.lift` iota (`liftQ
    f h (mk x) ≡ ap f x`), proof irrelevance, congruence, and conversion
  - 'g2 := World-indexed Fork Diagram semantics where `El (quot A R) p w = Quot (fun
    x y => ...)` varies with world `w` and proposition valuation `p : PE`, with transition
    maps `toLeft`, `toRight` defined via Lean''s `Quot.lift` + `Quot.sound` (no `rep`
    section!) and naturality proved via `@Quot.ind`'
  - g3 := Joint Soundness Theorem (`hasType_sound` and `defEq_sound`) validating both
    typing (including naturality along `Reach u v`!) and **every permitted derivation
    of typed equality (`DefEq`)** in the fork model
  - 'g4 := Positive & Negative Controls: (a) `diaconescu_surj_derivable` showing `∀
    P : Prop, ∀ q : Quot Bool (x = y ∨ P), ∃ b : Bool, mk b = q` IS derivable in `HasType`,
    and (b) `no_EM`, `no_WLEM`, `no_BoolComp` showing `EM`, `WLEM`, and `BoolComp`
    have NO closed proof in `HasType`, followed by `#print axioms` on all exported
    theorems'
layer_2_congruence_ideals:
- 'IDEAL_ZERO_ERRORS_LEAN_4_33_1: `lean.exe Candidate.lean` exits with code 0, zero
  errors, zero `sorryAx`.'
- 'IDEAL_CHOICE_FREE_AXIOMS: `#print axioms` lists at most `[propext, Quot.sound]`.'
- 'IDEAL_DIACONESCU_QUOT_INCLUDED: `Quot` takes an object-language relation `R` that
  can depend on `Prop` variables, so Diaconescu''s quotient collapses at `.left` and
  separates at `.right` for `splitOpen`.'
```

### Antibody Injections

- `[AB_LEAN_01_NO_MATHLIB_ONLY_INIT]` Standalone `lean.exe Candidate.lean` on Lean v4.33.1: `import Init` ONLY.
- `[AB_LEAN_02_ZERO_CHOICE_ZERO_SORRY]` Zero `Classical.choice`, zero `sorry`, zero `admit`, zero user `axiom`.
- `[AB_MINED_COMPILER_01_QUOT_IND_NAMED_ARG]` Host Lean 4.33.1 compiler error from Gen 0: `Quot.ind` does NOT have a parameter named `motive`! Its signature is `@Quot.ind : ∀ {α : Sort u} {r : α → α → Prop} {β : Quot r → Prop}, (∀ a, β (Quot.mk r a)) → ∀ q, β q`. Pass `(β := fun z => ...)` or `@Quot.ind _ _ (fun z => ...)`, NEVER `(motive := ...)`.

- `[AB_MINED_COMPILER_02_THEOREM_VS_DEF]` Host Lean 4.33.1 compiler error from Gen 0: Never declare `theorem foo : NonPropType` when the return type lies in `Type`! Use `def` for `Type`-valued functions and `theorem` strictly for `Prop`!

- `[AB_MINED_COMPILER_03_CAST_AND_MATCH_SIMP]` Host Lean 4.33.1 compiler error from Gen 0: Avoid `coeD a b x := if h : a = b then cast ...` inside `match` expressions, which blocks `simp` in `beta`/`iota` cases and weakenings (`pop (pushD ...)`). Either use intrinsic/well-typed indices OR prove explicit `@[simp]` lemmas for `coeD a a x = x` and `wkD`/`subD` environment shifting (`run (.wkD e) a (pushD d b x) = run e a d`) BEFORE `joint_sound` and rewrite with `rw [coeSelf]` before matching!

- `[AB_MINED_COMPILER_04_NO_DOC_COMMENT_BEFORE_NAMESPACE]` Host Lean 4.33.1 compiler error from Gen 0 (`gpt-5.4-mini`): Never place a `/-- ... -/` doc-comment immediately before `namespace` or `end`; use `/- ... -/` for module comments.

- `[AB_MINED_SEMANTIC_05_NO_FIXED_BITS_TOY_QUOTIENT]` Adversarial scope rejection from Gen 0: Hardcoding `DT.quot` to a single decidable relation `Rel (x y : Bool × Bool) := x.1 = y.1` with a computable representative `rep` is a TOY that cannot even express Diaconescu's quotient `Quot Bool (fun x y => x = y ∨ P)`! Your `Quot` constructor MUST accept an arbitrary object-language relation `R` (at minimum any closed or proposition-parameterized relation `R` on `Bool`, so `P : Prop ⊢ Quot Bool (fun x y => x = y ∨ P)` is in the fragment!), interpreted as a genuine world-varying fork diagram `w ↦ Quot (R_w)` where `.left` can collapse `true` and `false` while `.root` and `.right` keep them distinct!


### Operators Used

- `Op_world_indexed_diagram`
- `Op_metatheory_quot_lift`
- `Op_diaconescu_positive_control`

### Candidate Antibodies Mined

- Interpret root-world arrows as triples of functions with two commutation laws, not as root functions alone.
- Keep the quotient-lift semantic compatibility witness subordinate to a derivation of the object respect formula; the witness is not a typing rule by itself.
- For quotient transition naturality, use the native quotient induction motive at a fixed root environment, then check each branch on a constructor.
- Keep casts for general reindexing separate from computation rules; projection reindexing has reflexive transition equalities.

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
- Op_world_indexed_diagram: each data type denotes a genuine Diagram (X : World → Type, toLeft : X .root → X .left, toRight : X .root → X .right) and each data term denotes a natural family (w : World) → Env G w → X w commuting with toLeft and toRight
- Op_metatheory_quot_lift: for `DT.quot A R` where `R` is ANY well-typed object relation on `A` in context, define `(X_quot w γ) := Quot (fun x y : X_A w γ => force R ... w)`. Monotonicity of `force R` along `root -> left/right` induces `toLeft_Q` and `toRight_Q` via Lean's `Quot.lift` + `Quot.sound` with ZERO section `rep` and ZERO `Classical.choice`, and `Quot.lift` on `Quot.mk` computes by `rfl`!
- Op_diaconescu_positive_control: prove inside the Lean file that Diaconescu's quotient `Quot Bool (fun x y => x = y ∨ P)` and its surjectivity `∀ q, ∃ b : Bool, mk b = q` ARE derivable in `HasType`, while `EM`, `WLEM`, and `BoolComp` remain unprovable!

Antibody Injections (Forbidden Decoys / Failure Modes):
- [AB_LEAN_01_NO_MATHLIB_ONLY_INIT] Standalone `lean.exe Candidate.lean` on Lean v4.33.1: `import Init` ONLY.
- [AB_LEAN_02_ZERO_CHOICE_ZERO_SORRY] Zero `Classical.choice`, zero `sorry`, zero `admit`, zero user `axiom`.
- [AB_MINED_COMPILER_01_QUOT_IND_NAMED_ARG] Host Lean 4.33.1 compiler error from Gen 0: `Quot.ind` does NOT have a parameter named `motive`! Its signature is `@Quot.ind : ∀ {α : Sort u} {r : α → α → Prop} {β : Quot r → Prop}, (∀ a, β (Quot.mk r a)) → ∀ q, β q`. Pass `(β := fun z => ...)` or `@Quot.ind _ _ (fun z => ...)`, NEVER `(motive := ...)`.

- [AB_MINED_COMPILER_02_THEOREM_VS_DEF] Host Lean 4.33.1 compiler error from Gen 0: Never declare `theorem foo : NonPropType` when the return type lies in `Type`! Use `def` for `Type`-valued functions and `theorem` strictly for `Prop`!

- [AB_MINED_COMPILER_03_CAST_AND_MATCH_SIMP] Host Lean 4.33.1 compiler error from Gen 0: Avoid `coeD a b x := if h : a = b then cast ...` inside `match` expressions, which blocks `simp` in `beta`/`iota` cases and weakenings (`pop (pushD ...)`). Either use intrinsic/well-typed indices OR prove explicit `@[simp]` lemmas for `coeD a a x = x` and `wkD`/`subD` environment shifting (`run (.wkD e) a (pushD d b x) = run e a d`) BEFORE `joint_sound` and rewrite with `rw [coeSelf]` before matching!

- [AB_MINED_COMPILER_04_NO_DOC_COMMENT_BEFORE_NAMESPACE] Host Lean 4.33.1 compiler error from Gen 0 (`gpt-5.4-mini`): Never place a `/-- ... -/` doc-comment immediately before `namespace` or `end`; use `/- ... -/` for module comments.

- [AB_MINED_SEMANTIC_05_NO_FIXED_BITS_TOY_QUOTIENT] Adversarial scope rejection from Gen 0: Hardcoding `DT.quot` to a single decidable relation `Rel (x y : Bool × Bool) := x.1 = y.1` with a computable representative `rep` is a TOY that cannot even express Diaconescu's quotient `Quot Bool (fun x y => x = y ∨ P)`! Your `Quot` constructor MUST accept an arbitrary object-language relation `R` (at minimum any closed or proposition-parameterized relation `R` on `Bool`, so `P : Prop ⊢ Quot Bool (fun x y => x = y ∨ P)` is in the fragment!), interpreted as a genuine world-varying fork diagram `w ↦ Quot (R_w)` where `.left` can collapse `true` and `false` while `.root` and `.right` keep them distinct!
````

### User Prompt

````text
Packet ID: OWE200_SEED_02_DIACONESCU_FORK_SOUNDNESS

Operad Wireframe Layers:
layer_0_environment:
  host_compiler: Lean v4.33.1 (`import Init` only)
  allowed_axioms: Only `propext` and `Quot.sound` (zero `Classical.choice`, zero `sorryAx`)
  semantic_carrier: "Genuine Fork Diagrams (X : World \u2192 Type with natural transition\
    \ maps along root \u2192 left and root \u2192 right)"
layer_1_tree_skeleton:
  operators:
  - "g1 := Syntax & Judgments (`HasType`, `DefEq`) with `Prop`, data types including\
    \ `Bool`, arrows `A \u2192 B`, and general `Quot A R` parameterized by an object-language\
    \ formula `R` (capable of referencing proposition variables `pv i`, so Diaconescu's\
    \ relation `x = y \u2228 P` is included!), with beta, Bool iota, `Quot.lift` iota\
    \ (`liftQ f h (mk x) \u2261 ap f x`), proof irrelevance, congruence, and conversion"
  - 'g2 := World-indexed Fork Diagram semantics where `El (quot A R) p w = Quot (fun
    x y => ...)` varies with world `w` and proposition valuation `p : PE`, with transition
    maps `toLeft`, `toRight` defined via Lean''s `Quot.lift` + `Quot.sound` (no `rep`
    section!) and naturality proved via `@Quot.ind`'
  - g3 := Joint Soundness Theorem (`hasType_sound` and `defEq_sound`) validating both
    typing (including naturality along `Reach u v`!) and **every permitted derivation
    of typed equality (`DefEq`)** in the fork model
  - "g4 := Positive & Negative Controls: (a) `diaconescu_surj_derivable` showing `\u2200\
    \ P : Prop, \u2200 q : Quot Bool (x = y \u2228 P), \u2203 b : Bool, mk b = q`\
    \ IS derivable in `HasType`, and (b) `no_EM`, `no_WLEM`, `no_BoolComp` showing\
    \ `EM`, `WLEM`, and `BoolComp` have NO closed proof in `HasType`, followed by\
    \ `#print axioms` on all exported theorems"
layer_2_congruence_ideals:
- 'IDEAL_ZERO_ERRORS_LEAN_4_33_1: `lean.exe Candidate.lean` exits with code 0, zero
  errors, zero `sorryAx`.'
- 'IDEAL_CHOICE_FREE_AXIOMS: `#print axioms` lists at most `[propext, Quot.sound]`.'
- 'IDEAL_DIACONESCU_QUOT_INCLUDED: `Quot` takes an object-language relation `R` that
  can depend on `Prop` variables, so Diaconescu''s quotient collapses at `.left` and
  separates at `.right` for `splitOpen`.'

Seed Task:
Produce a complete, clean, zero-error, zero-sorry Lean 4.33.1 file (`import Init` only) in `lean_code` that resolves all Generation-0 compiler and anti-toy defects:
1. Formalize the choice-free calculus (`HasType` and `DefEq`, including beta, Bool iota, `Quot.lift` iota on `Quot.mk`, `Prop` proof irrelevance, congruence, and conversion) where `Quot` is parameterized by an object-language relation formula `R` (allowing `Prop` variables `pv i`, so Diaconescu's quotient `Quot Bool (fun x y => x = y ∨ P)` is genuinely inside the fragment).
2. Interpret data types as world-varying Fork Diagrams (`w ↦ Type` with natural restriction maps along `Reach u v`) using Lean's native `Quot` + `Quot.sound` + `propext` at each world `w` (no computable section `rep`, no `Classical.choice`). Keep the representation clean (e.g. intrinsic well-typed terms or clean explicit weakening/substitution lemmas proved before `joint_sound`) so every `beta`, `iota`, `Quot.ind`, and naturality proof compiles on Lean 4.33.1 without a single error.
3. Prove `hasType_sound` and `defEq_sound` (establishing that every permitted derivation of typed equality holds in the fork model), prove the positive control `diaconescu_surj_derivable` (or well-typedness of Diaconescu's quotient), and prove `no_EM`, `no_WLEM`, and `no_BoolComp`.
4. End with `#print axioms` for `hasType_sound`, `defEq_sound`, `no_EM`, `no_WLEM`, and `no_BoolComp`.
````

## Response

- **Status:** `completed`

- **Verdict Status:** `DERIVED`
- **Evidence Level:** `F1`
- **Narrowest Defensible Claim:** A standalone candidate for the stated model-indexed fragment. The host compiler and axiom audit have not been run here.

- **First Omitted Judgment:** Conversion of Quot A R along a change of base type A with transport of the dependent relation R. Quotient congruence here changes R at fixed A. There is no raw-syntax elaborator, general dependent function type, or data-valued dependent quotient eliminator.

### Lean Code

````lean
import Init

/- Model-indexed rule trees. Semantic indices supply the operations of the
   fork model; the constructors of HasType specify the permitted derivations. -/
namespace ForkPacket

inductive World where
  | root | left | right

inductive Reach : World → World → Type where
  | refl (w : World) : Reach w w
  | goL : Reach .root .left
  | goR : Reach .root .right

structure Diagram where
  X : World → Type
  l : X .root → X .left
  r : X .root → X .right

variable {G H K : Diagram}

def resD (G : Diagram) {u v : World} (k : Reach u v) : G.X u → G.X v :=
  match k with
  | .refl _ => fun x => x
  | .goL => G.l
  | .goR => G.r

structure Mor (H G : Diagram) where
  run : (w : World) → H.X w → G.X w
  nl : ∀ g, G.l (run .root g) = run .left (H.l g)
  nr : ∀ g, G.r (run .root g) = run .right (H.r g)

def ident (G : Diagram) : Mor G G := ⟨fun _ g => g, fun _ => rfl, fun _ => rfl⟩

def comp (s : Mor H G) (t : Mor K H) : Mor K G where
  run w g := s.run w (t.run w g)
  nl g := (s.nl _).trans (congrArg (s.run .left) (t.nl g))
  nr g := (s.nr _).trans (congrArg (s.run .right) (t.nr g))

structure Fam (G : Diagram) where
  X : (w : World) → G.X w → Type
  l : (g : G.X .root) → X .root g → X .left (G.l g)
  r : (g : G.X .root) → X .root g → X .right (G.r g)

variable {A B : Fam G}

def fiber (A : Fam G) (g : G.X .root) : Diagram where
  X w := match w with
    | .root => A.X .root g
    | .left => A.X .left (G.l g)
    | .right => A.X .right (G.r g)
  l := A.l g
  r := A.r g

def resF (A : Fam G) {u v : World} (k : Reach u v) :
    (g : G.X u) → A.X u g → A.X v (resD G k g) :=
  match k with
  | .refl _ => fun _ x => x
  | .goL => A.l
  | .goR => A.r

structure Sec {G : Diagram} (A : Fam G) where
  run : (w : World) → (g : G.X w) → A.X w g
  nl : ∀ g, A.l g (run .root g) = run .left (G.l g)
  nr : ∀ g, A.r g (run .root g) = run .right (G.r g)

theorem secNat (t : Sec A) {u v : World} (k : Reach u v) (g : G.X u) :
    resF A k g (t.run u g) = t.run v (resD G k g) := by
  cases k with
  | refl => rfl
  | goL => exact t.nl g
  | goR => exact t.nr g

theorem secExt {s t : Sec A} (e : ∀ w g, s.run w g = t.run w g) : s = t := by
  cases s with
  | mk f fl fr =>
    cases t with
    | mk g gl gr =>
      have h : f = g := funext (fun w => funext (fun a => e w a))
      cases h
      rfl

def extend (A : Fam G) : Diagram where
  X w := Sigma (A.X w)
  l z := ⟨G.l z.1, A.l z.1 z.2⟩
  r z := ⟨G.r z.1, A.r z.1 z.2⟩

def drop (A : Fam G) : Mor (extend A) G :=
  ⟨fun _ z => z.1, fun _ => rfl, fun _ => rfl⟩

def pull (A : Fam G) (s : Mor H G) : Fam H where
  X w g := A.X w (s.run w g)
  l g x := cast (congrArg (A.X .left) (s.nl g)) (A.l (s.run .root g) x)
  r g x := cast (congrArg (A.X .right) (s.nr g)) (A.r (s.run .root g) x)

private theorem moveVal {I : Type} {F : I → Type} (f : (i : I) → F i)
    {i j : I} (h : i = j) : cast (congrArg F h) (f i) = f j := by
  cases h
  rfl

def subT (t : Sec A) (s : Mor H G) : Sec (pull A s) where
  run w g := t.run w (s.run w g)
  nl g := (congrArg (cast (congrArg (A.X .left) (s.nl g))) (t.nl (s.run .root g))).trans
    (moveVal (t.run .left) (s.nl g))
  nr g := (congrArg (cast (congrArg (A.X .right) (s.nr g))) (t.nr (s.run .root g))).trans
    (moveVal (t.run .right) (s.nr g))

def vz (A : Fam G) : Sec (pull A (drop A)) :=
  ⟨fun _ z => z.2, fun _ => rfl, fun _ => rfl⟩

private theorem sigmaPath {I : Type} {F : I → Type} {i j : I}
    {a : F i} {b : F j} (h : i = j) (e : cast (congrArg F h) a = b) :
    (Sigma.mk i a : Sigma F) = Sigma.mk j b := by
  cases h
  cases e
  rfl

def snoc (s : Mor H G) (t : Sec (pull A s)) : Mor H (extend A) where
  run w g := ⟨s.run w g, t.run w g⟩
  nl g := sigmaPath (F := A.X .left) (s.nl g) (t.nl g)
  nr g := sigmaPath (F := A.X .right) (s.nr g) (t.nr g)

def ins (t : Sec A) : Mor G (extend A) where
  run w g := ⟨g, t.run w g⟩
  nl g := congrArg (fun a => (⟨G.l g, a⟩ : (extend A).X .left)) (t.nl g)
  nr g := congrArg (fun a => (⟨G.r g, a⟩ : (extend A).X .right)) (t.nr g)

structure Pred (G : Diagram) where
  run : (w : World) → G.X w → Prop
  nl : ∀ g, run .root g → run .left (G.l g)
  nr : ∀ g, run .root g → run .right (G.r g)

theorem predNat (P : Pred G) {u v : World} (k : Reach u v) (g : G.X u)
    (h : P.run u g) : P.run v (resD G k g) := by
  cases k with
  | refl => exact h
  | goL => exact P.nl g h
  | goR => exact P.nr g h

def pullP (P : Pred G) (s : Mor H G) : Pred H where
  run w g := P.run w (s.run w g)
  nl g h := cast (congrArg (P.run .left) (s.nl g)) (P.nl _ h)
  nr g h := cast (congrArg (P.run .right) (s.nr g)) (P.nr _ h)

def topF : Pred G := ⟨fun _ _ => True, fun _ h => h, fun _ h => h⟩
def botF : Pred G := ⟨fun _ _ => False, fun _ h => h, fun _ h => h⟩

def andF (P Q : Pred G) : Pred G where
  run w g := P.run w g ∧ Q.run w g
  nl g h := ⟨P.nl g h.1, Q.nl g h.2⟩
  nr g h := ⟨P.nr g h.1, Q.nr g h.2⟩

def orF (P Q : Pred G) : Pred G where
  run w g := P.run w g ∨ Q.run w g
  nl g h := Or.elim h (fun p => Or.inl (P.nl g p)) (fun q => Or.inr (Q.nl g q))
  nr g h := Or.elim h (fun p => Or.inl (P.nr g p)) (fun q => Or.inr (Q.nr g q))

def impF (P Q : Pred G) : Pred G where
  run w g := ∀ v (k : Reach w v), P.run v (resD G k g) → Q.run v (resD G k g)
  nl g h := by
    intro v k
    cases k
    exact h .left .goL
  nr g h := by
    intro v k
    cases k
    exact h .right .goR

def notF (P : Pred G) : Pred G := impF P botF

def allF (P : Pred (extend A)) : Pred G where
  run w g := ∀ v (k : Reach w v) (a : A.X v (resD G k g)), P.run v ⟨resD G k g, a⟩
  nl g h := by
    intro v k
    cases k
    exact h .left .goL
  nr g h := by
    intro v k
    cases k
    exact h .right .goR

def exF (P : Pred (extend A)) : Pred G where
  run w g := ∃ a : A.X w g, P.run w ⟨g, a⟩
  nl g h := by
    cases h with
    | intro a ha => exact ⟨A.l g a, P.nl ⟨g, a⟩ ha⟩
  nr g h := by
    cases h with
    | intro a ha => exact ⟨A.r g a, P.nr ⟨g, a⟩ ha⟩

def eqF (s t : Sec A) : Pred G where
  run w g := s.run w g = t.run w g
  nl g e := (s.nl g).symm.trans ((congrArg (A.l g) e).trans (t.nl g))
  nr g e := (s.nr g).symm.trans ((congrArg (A.r g) e).trans (t.nr g))

def Ent (P Q : Pred G) : Prop := ∀ w g, P.run w g → Q.run w g

structure Open where
  truth : World → Prop
  l : truth .root → truth .left
  r : truth .root → truth .right

def PX : World → Type
  | .root => Open
  | .left => Prop
  | .right => Prop

def holds : (w : World) → PX w → Prop
  | .root, p => p.truth .root
  | .left, p => p
  | .right, p => p

def propF (G : Diagram) : Fam G :=
  ⟨fun w _ => PX w, fun _ p => p.truth .left, fun _ p => p.truth .right⟩

def atom (t : Sec (propF G)) : Pred G where
  run w g := holds w (t.run w g)
  nl g h := cast (t.nl g) ((t.run .root g).l h)
  nr g h := cast (t.nr g) ((t.run .root g).r h)

abbrev PE := Nat → Open

def pEnv : Diagram :=
  ⟨fun w => Nat → PX w, fun p i => (p i).truth .left, fun p i => (p i).truth .right⟩

def slot (i : Nat) : Sec (propF pEnv) :=
  ⟨fun _ p => p i, fun _ => rfl, fun _ => rfl⟩

def pv (i : Nat) : Pred pEnv := atom (slot i)

def boolF (G : Diagram) : Fam G := ⟨fun _ _ => Bool, fun _ b => b, fun _ b => b⟩

def lit (b : Bool) : Sec (boolF G) := ⟨fun _ _ => b, fun _ => rfl, fun _ => rfl⟩

private def pick {T : Type} (b : Bool) (t f : T) : T :=
  match b with
  | true => t
  | false => f

def branch (c : Sec (boolF G)) (t f : Sec A) : Sec A where
  run w g := pick (c.run w g) (t.run w g) (f.run w g)
  nl g := by
    change A.l g (pick (c.run .root g) (t.run .root g) (f.run .root g)) =
      pick (c.run .left (G.l g)) (t.run .left (G.l g)) (f.run .left (G.l g))
    have ec : c.run .root g = c.run .left (G.l g) := c.nl g
    rw [← ec]
    cases c.run .root g
    · exact f.nl g
    · exact t.nl g
  nr g := by
    change A.r g (pick (c.run .root g) (t.run .root g) (f.run .root g)) =
      pick (c.run .right (G.r g)) (t.run .right (G.r g)) (f.run .right (G.r g))
    have ec : c.run .root g = c.run .right (G.r g) := c.nr g
    rw [← ec]
    cases c.run .root g
    · exact f.nr g
    · exact t.nr g

structure RootFn {G : Diagram} (A B : Fam G) (g : G.X .root) where
  fr : A.X .root g → B.X .root g
  fl : A.X .left (G.l g) → B.X .left (G.l g)
  fg : A.X .right (G.r g) → B.X .right (G.r g)
  nl : ∀ x, B.l g (fr x) = fl (A.l g x)
  nr : ∀ x, B.r g (fr x) = fg (A.r g x)

def arr (A B : Fam G) : Fam G where
  X w := match w with
    | .root => RootFn A B
    | .left => fun g => A.X .left g → B.X .left g
    | .right => fun g => A.X .right g → B.X .right g
  l _ f := f.fl
  r _ f := f.fg

def ev (A B : Fam G) : (w : World) → (g : G.X w) → (arr A B).X w g → A.X w g → B.X w g
  | .root, _, f, a => f.fr a
  | .left, _, f, a => f a
  | .right, _, f, a => f a

private def lamRun (A B : Fam G) (t : Sec (pull B (drop A))) :
    (w : World) → (g : G.X w) → (arr A B).X w g
  | .root, g => ⟨fun a => t.run .root ⟨g, a⟩,
      fun a => t.run .left ⟨G.l g, a⟩, fun a => t.run .right ⟨G.r g, a⟩,
      fun a => t.nl ⟨g, a⟩, fun a => t.nr ⟨g, a⟩⟩
  | .left, g => fun a => t.run .left ⟨g, a⟩
  | .right, g => fun a => t.run .right ⟨g, a⟩

def lam (t : Sec (pull B (drop A))) : Sec (arr A B) :=
  ⟨lamRun A B t, fun _ => rfl, fun _ => rfl⟩

def ap (f : Sec (arr A B)) (a : Sec A) : Sec B where
  run w g := ev A B w g (f.run w g) (a.run w g)
  nl g := ((f.run .root g).nl _).trans
    ((congrFun (f.nl g) (A.l g (a.run .root g))).trans
      (congrArg (f.run .left (G.l g)) (a.nl g)))
  nr g := ((f.run .root g).nr _).trans
    ((congrFun (f.nr g) (A.r g (a.run .root g))).trans
      (congrArg (f.run .right (G.r g)) (a.nr g)))

def body (f : Sec (arr A B)) : Sec (pull B (drop A)) where
  run w z := ev A B w z.1 (f.run w z.1) z.2
  nl z := ((f.run .root z.1).nl z.2).trans (congrFun (f.nl z.1) (A.l z.1 z.2))
  nr z := ((f.run .root z.1).nr z.2).trans (congrFun (f.nr z.1) (A.r z.1 z.2))

abbrev pairCtx (A : Fam G) := extend (pull A (drop A))
abbrev fstM (A : Fam G) : Mor (pairCtx A) (extend A) := drop (pull A (drop A))

def sndM (A : Fam G) : Mor (pairCtx A) (extend A) :=
  ⟨fun _ z => ⟨z.1.1, z.2⟩, fun _ => rfl, fun _ => rfl⟩

def baseM (A : Fam G) : Mor (pairCtx A) G := comp (drop A) (fstM A)

def qRel (R : Pred (pairCtx A)) (w : World) (g : G.X w) (x y : A.X w g) : Prop :=
  R.run w ⟨⟨g, x⟩, y⟩

def qF (A : Fam G) (R : Pred (pairCtx A)) : Fam G where
  X w g := Quot (qRel R w g)
  l g := Quot.lift (fun a => Quot.mk (qRel R .left (G.l g)) (A.l g a))
    (fun a b h => Quot.sound (R.nl ⟨⟨g, a⟩, b⟩ h))
  r g := Quot.lift (fun a => Quot.mk (qRel R .right (G.r g)) (A.r g a))
    (fun a b h => Quot.sound (R.nr ⟨⟨g, a⟩, b⟩ h))

def mkQ (R : Pred (pairCtx A)) (t : Sec A) : Sec (qF A R) where
  run w g := Quot.mk (qRel R w g) (t.run w g)
  nl g := congrArg (Quot.mk (qRel R .left (G.l g))) (t.nl g)
  nr g := congrArg (Quot.mk (qRel R .right (G.r g))) (t.nr g)

private theorem moveMk (R : Pred (pairCtx A)) {w : World} {g g' : G.X w}
    (e : g = g') (a : A.X w g) :
    cast (congrArg ((qF A R).X w) e) (Quot.mk (qRel R w g) a) =
    Quot.mk (qRel R w g') (cast (congrArg (A.X w) e) a) := by
  cases e
  rfl

def mkAlong (s : Mor H G) (R : Pred (pairCtx A)) (t : Sec (pull A s)) :
    Sec (pull (qF A R) s) where
  run w g := Quot.mk (qRel R w (s.run w g)) (t.run w g)
  nl g := (moveMk R (s.nl g) (A.l (s.run .root g) (t.run .root g))).trans
    (congrArg (Quot.mk (qRel R .left (s.run .left (H.l g)))) (t.nl g))
  nr g := (moveMk R (s.nr g) (A.r (s.run .root g) (t.run .root g))).trans
    (congrArg (Quot.mk (qRel R .right (s.run .right (H.r g)))) (t.nr g))

def mark (R : Pred (pairCtx A)) : Mor (extend A) (extend (qF A R)) where
  run w z := ⟨z.1, Quot.mk (qRel R w z.1) z.2⟩
  nl _ := rfl
  nr _ := rfl

def mark1 (R : Pred (pairCtx A)) : Sec (pull (qF A R) (baseM A)) :=
  ⟨fun w z => Quot.mk (qRel R w z.1.1) z.1.2, fun _ => rfl, fun _ => rfl⟩

def mark2 (R : Pred (pairCtx A)) : Sec (pull (qF A R) (baseM A)) :=
  ⟨fun w z => Quot.mk (qRel R w z.1.1) z.2, fun _ => rfl, fun _ => rfl⟩

def respect (R : Pred (pairCtx A)) (f : Sec (arr A B)) : Pred (pairCtx A) :=
  impF R (eqF (A := pull B (baseM A)) (subT (body f) (fstM A)) (subT (body f) (sndM A)))

def RespectsAt (R : Pred (pairCtx A)) (t : Sec (pull B (drop A))) : Prop :=
  ∀ w (g : G.X w) (x y : A.X w g), qRel R w g x y → t.run w ⟨g, x⟩ = t.run w ⟨g, y⟩

private def qRun (R : Pred (pairCtx A)) (t : Sec (pull B (drop A))) (h : RespectsAt R t)
    (w : World) (z : (extend (qF A R)).X w) : B.X w z.1 :=
  Quot.lift (fun a => t.run w ⟨z.1, a⟩) (h w z.1) z.2

def qRec (R : Pred (pairCtx A)) (t : Sec (pull B (drop A))) (h : RespectsAt R t) :
    Sec (pull B (drop (qF A R))) where
  run := qRun R t h
  nl z := by
    cases z with
    | mk g q =>
      exact @Quot.ind _ (qRel R .root g)
        (fun z' => B.l g (qRun R t h .root ⟨g, z'⟩) =
          qRun R t h .left ⟨G.l g, (qF A R).l g z'⟩)
        (fun a => t.nl ⟨g, a⟩) q
  nr z := by
    cases z with
    | mk g q =>
      exact @Quot.ind _ (qRel R .root g)
        (fun z' => B.r g (qRun R t h .root ⟨g, z'⟩) =
          qRun R t h .right ⟨G.r g, (qF A R).r g z'⟩)
        (fun a => t.nr ⟨g, a⟩) q

def liftQ (R : Pred (pairCtx A)) (f : Sec (arr A B)) (h : Ent topF (respect R f)) :
    Sec (arr (qF A R) B) :=
  lam (qRec R (body f) (fun w g x y e => h w ⟨⟨g, x⟩, y⟩ True.intro w (.refl w) e))

private theorem betaSem (t : Sec (pull B (drop A))) (a : Sec A) :
    ap (lam t) a = subT t (ins a) := by
  apply secExt
  intro w
  cases w <;> intro g <;> rfl

private theorem liftIotaSem (R : Pred (pairCtx A)) (f : Sec (arr A B))
    (h : Ent topF (respect R f)) (a : Sec A) : ap (liftQ R f h) (mkQ R a) = ap f a := by
  apply secExt
  intro w
  cases w <;> intro g <;> rfl

private theorem liftCongSem (R : Pred (pairCtx A)) {f g : Sec (arr A B)}
    (h : Ent topF (respect R f)) (k : Ent topF (respect R g)) (e : f = g) :
    liftQ R f h = liftQ R g k := by
  cases e
  rfl

private theorem qIndSem (R : Pred (pairCtx A)) {U : Pred G} {P : Pred (extend (qF A R))}
    (d : Ent (pullP U (drop A)) (pullP P (mark R))) : Ent U (allF P) := by
  intro w g h v k q
  exact @Quot.ind _ (qRel R v (resD G k g))
    (fun z => P.run v ⟨resD G k g, z⟩)
    (fun a => d v ⟨resD G k g, a⟩ (predNat U k g h)) q

def castSec (e : A = B) (t : Sec A) : Sec B := e ▸ t

inductive J where
  | ty {G : Diagram} (A : Fam G)
  | tm {G : Diagram} {A : Fam G} (t : Sec A)
  | sub {G H : Diagram} (s : Mor H G)
  | fm {G : Diagram} (P : Pred G)
  | pr {G : Diagram} (U P : Pred G)
  | de {G : Diagram} {A : Fam G} (s t : Sec A)
  | fe {G : Diagram} (P Q : Pred G)
  | te {G : Diagram} (A B : Fam G)

inductive HasType : J → Type 1 where
  | tBool {G : Diagram} : HasType (.ty (boolF G))
  | tProp {G : Diagram} : HasType (.ty (propF G))
  | tArr {G : Diagram} {A B : Fam G} :
      HasType (.ty A) → HasType (.ty B) → HasType (.ty (arr A B))
  | tQuot {G : Diagram} {A : Fam G} {R : Pred (pairCtx A)} :
      HasType (.ty A) → HasType (.fm R) → HasType (.ty (qF A R))
  | tSub {G H : Diagram} {A : Fam G} {s : Mor H G} :
      HasType (.ty A) → HasType (.sub s) → HasType (.ty (pull A s))
  | sId {G : Diagram} : HasType (.sub (ident G))
  | sComp {G H K : Diagram} {s : Mor H G} {t : Mor K H} :
      HasType (.sub s) → HasType (.sub t) → HasType (.sub (comp s t))
  | sDrop {G : Diagram} {A : Fam G} : HasType (.ty A) → HasType (.sub (drop A))
  | sIns {G : Diagram} {A : Fam G} {t : Sec A} : HasType (.tm t) → HasType (.sub (ins t))
  | sMark {G : Diagram} {A : Fam G} {R : Pred (pairCtx A)} :
      HasType (.ty A) → HasType (.fm R) → HasType (.sub (mark R))
  | vZero {G : Diagram} {A : Fam G} : HasType (.ty A) → HasType (.tm (vz A))
  | vSub {G H : Diagram} {A : Fam G} {t : Sec A} {s : Mor H G} :
      HasType (.tm t) → HasType (.sub s) → HasType (.tm (subT t s))
  | vLit {G : Diagram} (b : Bool) : HasType (.tm (lit (G := G) b))
  | vBool {G : Diagram} {A : Fam G} {c : Sec (boolF G)} {t f : Sec A} :
      HasType (.tm c) → HasType (.tm t) → HasType (.tm f) → HasType (.tm (branch c t f))
  | vLam {G : Diagram} {A B : Fam G} {t : Sec (pull B (drop A))} :
      HasType (.ty A) → HasType (.ty B) → HasType (.tm t) → HasType (.tm (lam t))
  | vAp {G : Diagram} {A B : Fam G} {f : Sec (arr A B)} {t : Sec A} :
      HasType (.tm f) → HasType (.tm t) → HasType (.tm (ap f t))
  | vMk {G : Diagram} {A : Fam G} {R : Pred (pairCtx A)} {t : Sec A} :
      HasType (.fm R) → HasType (.tm t) → HasType (.tm (mkQ R t))
  | vMkAlong {G H : Diagram} {A : Fam G} (s : Mor H G) (R : Pred (pairCtx A))
      {t : Sec (pull A s)} :
      HasType (.sub s) → HasType (.fm R) → HasType (.tm t) → HasType (.tm (mkAlong s R t))
  | vLift {G : Diagram} {A B : Fam G} {R : Pred (pairCtx A)} {f : Sec (arr A B)}
      (h : Ent topF (respect R f)) : HasType (.fm R) → HasType (.tm f) →
      HasType (.pr topF (respect R f)) → HasType (.tm (liftQ R f h))
  | vConv {G : Diagram} {A B : Fam G} {t : Sec A} (h : A = B) :
      HasType (.te A B) → HasType (.tm t) → HasType (.tm (castSec h t))
  | fTop {G : Diagram} : HasType (.fm (topF (G := G)))
  | fBot {G : Diagram} : HasType (.fm (botF (G := G)))
  | fSlot (i : Nat) : HasType (.fm (pv i))
  | fAtom {G : Diagram} {t : Sec (propF G)} : HasType (.tm t) → HasType (.fm (atom t))
  | fEq {G : Diagram} {A : Fam G} {s t : Sec A} :
      HasType (.tm s) → HasType (.tm t) → HasType (.fm (eqF s t))
  | fAnd {G : Diagram} {P Q : Pred G} : HasType (.fm P) → HasType (.fm Q) → HasType (.fm (andF P Q))
  | fOr {G : Diagram} {P Q : Pred G} : HasType (.fm P) → HasType (.fm Q) → HasType (.fm (orF P Q))
  | fImp {G : Diagram} {P Q : Pred G} : HasType (.fm P) → HasType (.fm Q) → HasType (.fm (impF P Q))
  | fAll {G : Diagram} {A : Fam G} {P : Pred (extend A)} :
      HasType (.ty A) → HasType (.fm P) → HasType (.fm (allF P))
  | fEx {G : Diagram} {A : Fam G} {P : Pred (extend A)} :
      HasType (.ty A) → HasType (.fm P) → HasType (.fm (exF P))
  | fSub {G H : Diagram} {P : Pred G} {s : Mor H G} :
      HasType (.fm P) → HasType (.sub s) → HasType (.fm (pullP P s))
  | pHyp {G : Diagram} {P : Pred G} : HasType (.fm P) → HasType (.pr P P)
  | pTop {G : Diagram} {U : Pred G} : HasType (.fm U) → HasType (.pr U topF)
  | pFalse {G : Diagram} {U P : Pred G} : HasType (.pr U botF) → HasType (.fm P) → HasType (.pr U P)
  | pAnd {G : Diagram} {U P Q : Pred G} :
      HasType (.pr U P) → HasType (.pr U Q) → HasType (.pr U (andF P Q))
  | pAndL {G : Diagram} {U P Q : Pred G} : HasType (.pr U (andF P Q)) → HasType (.pr U P)
  | pAndR {G : Diagram} {U P Q : Pred G} : HasType (.pr U (andF P Q)) → HasType (.pr U Q)
  | pOrL {G : Diagram} {U P Q : Pred G} : HasType (.pr U P) → HasType (.fm Q) → HasType (.pr U (orF P Q))
  | pOrR {G : Diagram} {U P Q : Pred G} : HasType (.fm P) → HasType (.pr U Q) → HasType (.pr U (orF P Q))
  | pOrE {G : Diagram} {U P Q S : Pred G} : HasType (.pr U (orF P Q)) →
      HasType (.pr (andF U P) S) → HasType (.pr (andF U Q) S) → HasType (.pr U S)
  | pImpI {G : Diagram} {U P Q : Pred G} : HasType (.pr (andF U P) Q) → HasType (.pr U (impF P Q))
  | pImpE {G : Diagram} {U P Q : Pred G} :
      HasType (.pr U (impF P Q)) → HasType (.pr U P) → HasType (.pr U Q)
  | pAllI {G : Diagram} {A : Fam G} {U : Pred G} {P : Pred (extend A)} :
      HasType (.ty A) → HasType (.pr (pullP U (drop A)) P) → HasType (.pr U (allF P))
  | pAllE {G : Diagram} {A : Fam G} {U : Pred G} {P : Pred (extend A)} (t : Sec A) :
      HasType (.pr U (allF P)) → HasType (.tm t) → HasType (.pr U (pullP P (ins t)))
  | pExI {G H : Diagram} {A : Fam G} {U : Pred H} {P : Pred (extend A)}
      (s : Mor H G) (t : Sec (pull A s)) : HasType (.sub s) → HasType (.tm t) → HasType (.fm P) →
      HasType (.pr U (pullP P (snoc s t))) → HasType (.pr U (pullP (exF P) s))
  | pExE {G : Diagram} {A : Fam G} {U Q : Pred G} {P : Pred (extend A)} :
      HasType (.pr U (exF P)) → HasType (.pr (andF (pullP U (drop A)) P) (pullP Q (drop A))) →
      HasType (.pr U Q)
  | pRefl {G : Diagram} {A : Fam G} {U : Pred G} {t : Sec A} :
      HasType (.tm t) → HasType (.pr U (eqF t t))
  | pSub {G H : Diagram} {U P : Pred G} {s : Mor H G} :
      HasType (.sub s) → HasType (.pr U P) → HasType (.pr (pullP U s) (pullP P s))
  | pConv {G : Diagram} {U P Q : Pred G} :
      HasType (.fe P Q) → HasType (.pr U P) → HasType (.pr U Q)
  | pQSound {G : Diagram} {A : Fam G} {R : Pred (pairCtx A)} :
      HasType (.ty A) → HasType (.fm R) → HasType (.pr R (eqF (mark1 R) (mark2 R)))
  | pQInd {G : Diagram} {A : Fam G} {U : Pred G} (R : Pred (pairCtx A)) {P : Pred (extend (qF A R))} :
      HasType (.ty A) → HasType (.fm R) → HasType (.fm P) →
      HasType (.pr (pullP U (drop A)) (pullP P (mark R))) → HasType (.pr U (allF P))
  | eRefl {G : Diagram} {A : Fam G} {t : Sec A} : HasType (.tm t) → HasType (.de t t)
  | eSym {G : Diagram} {A : Fam G} {s t : Sec A} : HasType (.de s t) → HasType (.de t s)
  | eTrans {G : Diagram} {A : Fam G} {s t u : Sec A} :
      HasType (.de s t) → HasType (.de t u) → HasType (.de s u)
  | eLam {G : Diagram} {A B : Fam G} {s t : Sec (pull B (drop A))} :
      HasType (.de s t) → HasType (.de (lam s) (lam t))
  | eAp {G : Diagram} {A B : Fam G} {f g : Sec (arr A B)} {s t : Sec A} :
      HasType (.de f g) → HasType (.de s t) → HasType (.de (ap f s) (ap g t))
  | eSub {G H : Diagram} {A : Fam G} (s : Mor H G) {t u : Sec A} :
      HasType (.sub s) → HasType (.de t u) → HasType (.de (subT t s) (subT u s))
  | eBool {G : Diagram} {A : Fam G} {c d : Sec (boolF G)} {t u f g : Sec A} :
      HasType (.de c d) → HasType (.de t u) → HasType (.de f g) →
      HasType (.de (branch c t f) (branch d u g))
  | eMk {G : Diagram} {A : Fam G} (R : Pred (pairCtx A)) {t u : Sec A} :
      HasType (.fm R) → HasType (.de t u) → HasType (.de (mkQ R t) (mkQ R u))
  | eMkAlong {G H : Diagram} {A : Fam G} (s : Mor H G) (R : Pred (pairCtx A)) {t u : Sec (pull A s)} :
      HasType (.sub s) → HasType (.fm R) → HasType (.de t u) →
      HasType (.de (mkAlong s R t) (mkAlong s R u))
  | eLift {G : Diagram} {A B : Fam G} (R : Pred (pairCtx A)) {f g : Sec (arr A B)}
      (h : Ent topF (respect R f)) (k : Ent topF (respect R g)) :
      HasType (.fm R) → HasType (.de f g) → HasType (.pr topF (respect R f)) →
      HasType (.pr topF (respect R g)) → HasType (.de (liftQ R f h) (liftQ R g k))
  | eCast {G : Diagram} {A B : Fam G} (h : A = B) {t u : Sec A} :
      HasType (.te A B) → HasType (.de t u) → HasType (.de (castSec h t) (castSec h u))
  | eBeta {G : Diagram} {A B : Fam G} (t : Sec (pull B (drop A))) (a : Sec A) :
      HasType (.tm t) → HasType (.tm a) → HasType (.de (ap (lam t) a) (subT t (ins a)))
  | eTrue {G : Diagram} {A : Fam G} {t f : Sec A} :
      HasType (.tm t) → HasType (.tm f) → HasType (.de (branch (lit true) t f) t)
  | eFalse {G : Diagram} {A : Fam G} {t f : Sec A} :
      HasType (.tm t) → HasType (.tm f) → HasType (.de (branch (lit false) t f) f)
  | eQIota {G : Diagram} {A B : Fam G} (R : Pred (pairCtx A)) (f : Sec (arr A B))
      (h : Ent topF (respect R f)) (a : Sec A) : HasType (.fm R) → HasType (.tm f) →
      HasType (.pr topF (respect R f)) → HasType (.tm a) → HasType (.de (ap (liftQ R f h) (mkQ R a)) (ap f a))
  | efRefl {G : Diagram} {P : Pred G} : HasType (.fm P) → HasType (.fe P P)
  | efSym {G : Diagram} {P Q : Pred G} : HasType (.fe P Q) → HasType (.fe Q P)
  | efTrans {G : Diagram} {P Q S : Pred G} : HasType (.fe P Q) → HasType (.fe Q S) → HasType (.fe P S)
  | efAtom {G : Diagram} {s t : Sec (propF G)} : HasType (.de s t) → HasType (.fe (atom s) (atom t))
  | efEq {G : Diagram} {A : Fam G} {s t u v : Sec A} :
      HasType (.de s t) → HasType (.de u v) → HasType (.fe (eqF s u) (eqF t v))
  | efAnd {G : Diagram} {P Q S T : Pred G} :
      HasType (.fe P Q) → HasType (.fe S T) → HasType (.fe (andF P S) (andF Q T))
  | efOr {G : Diagram} {P Q S T : Pred G} :
      HasType (.fe P Q) → HasType (.fe S T) → HasType (.fe (orF P S) (orF Q T))
  | efImp {G : Diagram} {P Q S T : Pred G} :
      HasType (.fe P Q) → HasType (.fe S T) → HasType (.fe (impF P S) (impF Q T))
  | efAll {G : Diagram} {A : Fam G} {P Q : Pred (extend A)} :
      HasType (.ty A) → HasType (.fe P Q) → HasType (.fe (allF P) (allF Q))
  | efEx {G : Diagram} {A : Fam G} {P Q : Pred (extend A)} :
      HasType (.ty A) → HasType (.fe P Q) → HasType (.fe (exF P) (exF Q))
  | efSub {G H : Diagram} (s : Mor H G) {P Q : Pred G} :
      HasType (.sub s) → HasType (.fe P Q) → HasType (.fe (pullP P s) (pullP Q s))
  | etRefl {G : Diagram} {A : Fam G} : HasType (.ty A) → HasType (.te A A)
  | etSym {G : Diagram} {A B : Fam G} : HasType (.te A B) → HasType (.te B A)
  | etTrans {G : Diagram} {A B C : Fam G} : HasType (.te A B) → HasType (.te B C) → HasType (.te A C)
  | etArr {G : Diagram} {A B C D : Fam G} :
      HasType (.te A B) → HasType (.te C D) → HasType (.te (arr A C) (arr B D))
  | etQuot {G : Diagram} (A : Fam G) {R S : Pred (pairCtx A)} :
      HasType (.ty A) → HasType (.fe R S) → HasType (.te (qF A R) (qF A S))
  | etSub {G H : Diagram} (s : Mor H G) {A B : Fam G} :
      HasType (.sub s) → HasType (.te A B) → HasType (.te (pull A s) (pull B s))

abbrev DT (A : Fam G) := HasType (.ty A)
abbrev Formula (P : Pred G) := HasType (.fm P)

def Natural (t : Sec A) : Prop := ∀ {u v : World} (k : Reach u v) (g : G.X u),
  resF A k g (t.run u g) = t.run v (resD G k g)

def Valid : J → Prop
  | .tm t => Natural t
  | .pr U P => Ent U P
  | .de s t => s = t
  | .fe P Q => P = Q
  | .te A B => A = B
  | _ => True

universe u v w z

private theorem cong2 {S : Sort u} {T : Sort v} {V : Sort w} (f : S → T → V)
    {a b : S} {c d : T} (h : a = b) (k : c = d) : f a c = f b d := by
  cases h
  cases k
  rfl

private theorem cong3 {S : Sort u} {T : Sort v} {V : Sort w} {W : Sort z} (f : S → T → V → W)
    {a b : S} {c d : T} {e g : V} (h : a = b) (k : c = d) (l : e = g) : f a c e = f b d g := by
  cases h
  cases k
  cases l
  rfl

private theorem entConv {U P Q : Pred G} (e : P = Q) (h : Ent U P) : Ent U Q := e ▸ h

theorem joint_sound {j : J} (d : HasType j) : Valid j :=
  match d with
  | .tBool => True.intro
  | .tProp => True.intro
  | .tArr _ _ => True.intro
  | .tQuot _ _ => True.intro
  | .tSub _ _ => True.intro
  | .sId => True.intro
  | .sComp _ _ => True.intro
  | .sDrop _ => True.intro
  | .sIns _ => True.intro
  | .sMark _ _ => True.intro
  | .vZero _ => secNat _
  | .vSub _ _ => secNat _
  | .vLit _ => secNat _
  | .vBool _ _ _ => secNat _
  | .vLam _ _ _ => secNat _
  | .vAp _ _ => secNat _
  | .vMk _ _ => secNat _
  | .vMkAlong _ _ _ _ _ => secNat _
  | .vLift _ _ _ _ => secNat _
  | .vConv _ _ _ => secNat _
  | .fTop => True.intro
  | .fBot => True.intro
  | .fSlot _ => True.intro
  | .fAtom _ => True.intro
  | .fEq _ _ => True.intro
  | .fAnd _ _ => True.intro
  | .fOr _ _ => True.intro
  | .fImp _ _ => True.intro
  | .fAll _ _ => True.intro
  | .fEx _ _ => True.intro
  | .fSub _ _ => True.intro
  | .pHyp _ => fun _ _ h => h
  | .pTop _ => fun _ _ _ => True.intro
  | .pFalse d _ => fun w g h => False.elim (joint_sound d w g h)
  | .pAnd d e => fun w g h => ⟨joint_sound d w g h, joint_sound e w g h⟩
  | .pAndL d => fun w g h => (joint_sound d w g h).1
  | .pAndR d => fun w g h => (joint_sound d w g h).2
  | .pOrL d _ => fun w g h => Or.inl (joint_sound d w g h)
  | .pOrR _ d => fun w g h => Or.inr (joint_sound d w g h)
  | .pOrE d e f => fun w g h => Or.elim (joint_sound d w g h)
      (fun p => joint_sound e w g ⟨h, p⟩) (fun q => joint_sound f w g ⟨h, q⟩)
  | .pImpI d => fun w g h v k p => joint_sound d v (resD _ k g) ⟨predNat _ k g h, p⟩
  | .pImpE d e => fun w g h => joint_sound d w g h w (.refl w) (joint_sound e w g h)
  | .pAllI _ d => fun w g h v k a => joint_sound d v ⟨resD _ k g, a⟩ (predNat _ k g h)
  | .pAllE t d _ => fun w g h => joint_sound d w g h w (.refl w) (t.run w g)
  | .pExI _ t _ _ _ d => fun w g h => ⟨t.run w g, joint_sound d w g h⟩
  | .pExE d e => fun w g h => Exists.elim (joint_sound d w g h)
      (fun a ha => joint_sound e w ⟨g, a⟩ ⟨h, ha⟩)
  | .pRefl _ => fun _ _ _ => rfl
  | .pSub _ d => fun w g h => joint_sound d w _ h
  | .pConv e d => entConv (joint_sound e) (joint_sound d)
  | .pQSound _ _ => fun _ _ e => Quot.sound e
  | .pQInd R _ _ _ d => qIndSem R (joint_sound d)
  | .eRefl _ => rfl
  | .eSym e => Eq.symm (joint_sound e)
  | .eTrans e f => Eq.trans (joint_sound e) (joint_sound f)
  | .eLam e => congrArg lam (joint_sound e)
  | .eAp e f => cong2 ap (joint_sound e) (joint_sound f)
  | .eSub s _ e => congrArg (fun t => subT t s) (joint_sound e)
  | .eBool e f g => cong3 branch (joint_sound e) (joint_sound f) (joint_sound g)
  | .eMk R _ e => congrArg (mkQ R) (joint_sound e)
  | .eMkAlong s R _ _ e => congrArg (mkAlong s R) (joint_sound e)
  | .eLift R h k _ e _ _ => liftCongSem R h k (joint_sound e)
  | .eCast h _ e => congrArg (castSec h) (joint_sound e)
  | .eBeta t a _ _ => betaSem t a
  | .eTrue _ _ => secExt (fun _ _ => rfl)
  | .eFalse _ _ => secExt (fun _ _ => rfl)
  | .eQIota R f h a _ _ _ _ => liftIotaSem R f h a
  | .efRefl _ => rfl
  | .efSym e => Eq.symm (joint_sound e)
  | .efTrans e f => Eq.trans (joint_sound e) (joint_sound f)
  | .efAtom e => congrArg atom (joint_sound e)
  | .efEq e f => cong2 eqF (joint_sound e) (joint_sound f)
  | .efAnd e f => cong2 andF (joint_sound e) (joint_sound f)
  | .efOr e f => cong2 orF (joint_sound e) (joint_sound f)
  | .efImp e f => cong2 impF (joint_sound e) (joint_sound f)
  | .efAll _ e => congrArg allF (joint_sound e)
  | .efEx _ e => congrArg exF (joint_sound e)
  | .efSub s _ e => congrArg (fun P => pullP P s) (joint_sound e)
  | .etRefl _ => rfl
  | .etSym e => Eq.symm (joint_sound e)
  | .etTrans e f => Eq.trans (joint_sound e) (joint_sound f)
  | .etArr e f => cong2 arr (joint_sound e) (joint_sound f)
  | .etQuot A _ e => congrArg (qF A) (joint_sound e)
  | .etSub s _ e => congrArg (fun A => pull A s) (joint_sound e)
termination_by structural d

theorem hasType_sound {j : J} (d : HasType j) : Valid j := joint_sound d

inductive EqGoal where
  | data {G : Diagram} {A : Fam G} (s t : Sec A)
  | formula {G : Diagram} (P Q : Pred G)
  | typeEq {G : Diagram} (A B : Fam G)
  | proof {G : Diagram} {U P : Pred G} (s t : HasType (.pr U P))

inductive DefEq : EqGoal → Prop where
  | data {G : Diagram} {A : Fam G} {s t : Sec A} :
      HasType (.tm s) → HasType (.tm t) → HasType (.de s t) → DefEq (.data s t)
  | formula {G : Diagram} {P Q : Pred G} : HasType (.fe P Q) → DefEq (.formula P Q)
  | typeEq {G : Diagram} {A B : Fam G} : HasType (.te A B) → DefEq (.typeEq A B)
  | proofIrrel {G : Diagram} {U P : Pred G} (s t : HasType (.pr U P)) : DefEq (.proof s t)

def EqValid : EqGoal → Prop
  | .data s t => s = t
  | .formula P Q => P = Q
  | .typeEq A B => A = B
  | .proof s t => ∀ w g h, hasType_sound s w g h = hasType_sound t w g h

theorem defEq_sound {j : EqGoal} (d : DefEq j) : EqValid j :=
  match d with
  | .data _ _ e => hasType_sound e
  | .formula e => hasType_sound e
  | .typeEq e => hasType_sound e
  | .proofIrrel _ _ => fun _ _ _ => rfl

/- One proposition binder; the two relation arguments are Bool variables. -/
def emptyD : Diagram := ⟨fun _ => Unit, fun _ => (), fun _ => ()⟩
abbrev PA := propF emptyD
abbrev PG := extend PA
abbrev BA := boolF PG
abbrev BW := pull BA (drop BA)

def p0 : Pred PG := atom (vz PA)

def diacRel : Pred (pairCtx BA) :=
  orF (eqF (subT (vz BA) (fstM BA)) (vz BW))
    (pullP (pullP p0 (drop BA)) (fstM BA))

def baTy : DT BA := .tBool
def bwTy : DT BW := .tSub baTy (.sDrop baTy)
def p0Form : Formula p0 := .fAtom (.vZero (.tProp (G := emptyD)))

def diacRelForm : Formula diacRel :=
  .fOr (.fEq (.vSub (.vZero baTy) (.sDrop bwTy)) (.vZero bwTy))
       (.fSub (.fSub p0Form (.sDrop baTy)) (.sDrop bwTy))

abbrev QA := qF BA diacRel
abbrev SB := pull BA (drop QA)

def qaTy : DT QA := .tQuot baTy diacRelForm
def sbTy : DT SB := .tSub baTy (.sDrop qaTy)

def surjBase : Mor (extend SB) PG := comp (drop QA) (drop SB)

def surjEq : Pred (extend SB) :=
  eqF (mkAlong surjBase diacRel (vz SB)) (subT (vz QA) (drop SB))

def surjEqForm : Formula surjEq :=
  .fEq (.vMkAlong surjBase diacRel (.sComp (.sDrop qaTy) (.sDrop sbTy)) diacRelForm (.vZero sbTy))
       (.vSub (.vZero qaTy) (.sDrop sbTy))

def surjLocal : Pred (extend QA) := exF surjEq

def DiacSurj : Pred emptyD := allF (allF surjLocal)

private def markProof : HasType (.sub (mark diacRel)) := .sMark baTy diacRelForm
private def witnessB : Sec (pull SB (mark diacRel)) := vz BA

private def onMk : HasType (.pr topF (pullP surjLocal (mark diacRel))) :=
  .pExI (P := surjEq) (mark diacRel) witnessB markProof (.vZero baTy) surjEqForm
    (.pRefl (.vSub (.vZero qaTy) markProof))

def diaconescu_surj_derivable : HasType (.pr topF DiacSurj) :=
  .pAllI (A := PA) .tProp
    (.pQInd diacRel (P := surjLocal) baTy diacRelForm (.fEx sbTy surjEqForm) onMk)

def EM : Pred emptyD := allF (orF p0 (notF p0))
def WLEM : Pred emptyD := allF (orF (notF p0) (notF (notF p0)))

def boolTrue : Pred (extend BA) := eqF (vz BA) (lit true)
def boolP : Pred (extend BA) := pullP p0 (drop BA)
def BoolComp : Pred emptyD := allF (exF (andF (impF boolTrue boolP) (impF boolP boolTrue)))

def splitOpen : Open :=
  ⟨fun w => match w with | .root => False | .left => True | .right => False,
    fun h => False.elim h, fun h => h⟩

theorem no_EM (d : HasType (.pr topF EM)) : False := by
  have h := hasType_sound d .root () True.intro .root (.refl .root) splitOpen
  exact Or.elim h (fun p => p) (fun n => n .left .goL True.intro)

theorem no_WLEM (d : HasType (.pr topF WLEM)) : False := by
  have h := hasType_sound d .root () True.intro .root (.refl .root) splitOpen
  refine Or.elim h (fun n => n .left .goL True.intro) ?_
  intro nn
  apply nn .right .goR
  intro v k p
  cases k
  exact p

theorem no_BoolComp (d : HasType (.pr topF BoolComp)) : False := by
  have h := hasType_sound d .root () True.intro .root (.refl .root) splitOpen
  cases h with
  | intro b hb =>
    cases b with
    | false =>
      have e : false = true := hb.2 .left .goL True.intro
      cases e
    | true => exact hb.1 .root (.refl .root) rfl

private theorem diacSeparates (w : World) (g : PG.X w) (h : p0.run w g → False) :
    Quot.mk (qRel diacRel w g) false ≠ Quot.mk (qRel diacRel w g) true := by
  let f : Quot (qRel diacRel w g) → Bool := Quot.lift (fun b => b)
    (fun _ _ e => Or.elim e (fun p => p) (fun p => False.elim (h p)))
  intro e
  have bad : false = true := congrArg f e
  cases bad

theorem split_collapses_left :
    Quot.mk (qRel diacRel .left ⟨(), splitOpen.truth .left⟩) false =
    Quot.mk (qRel diacRel .left ⟨(), splitOpen.truth .left⟩) true :=
  Quot.sound (Or.inr True.intro)

theorem split_separates_root :
    Quot.mk (qRel diacRel .root ⟨(), splitOpen⟩) false ≠
    Quot.mk (qRel diacRel .root ⟨(), splitOpen⟩) true :=
  diacSeparates .root ⟨(), splitOpen⟩ (fun h => h)

theorem split_separates_right :
    Quot.mk (qRel diacRel .right ⟨(), splitOpen.truth .right⟩) false ≠
    Quot.mk (qRel diacRel .right ⟨(), splitOpen.truth .right⟩) true :=
  diacSeparates .right ⟨(), splitOpen.truth .right⟩ (fun h => h)

end ForkPacket

#print axioms ForkPacket.joint_sound
#print axioms ForkPacket.hasType_sound
#print axioms ForkPacket.defEq_sound
#print axioms ForkPacket.diaconescu_surj_derivable
#print axioms ForkPacket.split_collapses_left
#print axioms ForkPacket.split_separates_root
#print axioms ForkPacket.split_separates_right
#print axioms ForkPacket.no_EM
#print axioms ForkPacket.no_WLEM
#print axioms ForkPacket.no_BoolComp
````

## Host Verifications

- `host_lean4331_receipt.json`: `PASS`

## Complete Record JSON

<!-- PFP_RECORD_JSON_START -->
````json
{
  "schema_version": "fugu.pfp-combined-record.v1",
  "authority_effect": "None",
  "record_id": "owe200_s2_openai_gpt62_sol",
  "record_kind": "symbol_game_run",
  "generation_id": 1,
  "prompt_id": "OWE200_SEED_02_DIACONESCU_FORK_SOUNDNESS",
  "lineage": {
    "family_name": "owe200_fork_soundness_family",
    "generation_id": 1,
    "parents": [
      "OWE200_SEED_01_FORK_DEFEQ_SOUNDNESS"
    ],
    "mutation_kind": "compiler_repair_plus_general_world_quotient_lift"
  },
  "source_files": [
    "fugu/runs/owe200_s2_openai_gpt62_sol/Candidate.lean",
    "fugu/runs/owe200_s2_openai_gpt62_sol/host_lean4331_receipt.json",
    "fugu/runs/owe200_s2_openai_gpt62_sol/raw_output.txt",
    "fugu/runs/owe200_s2_openai_gpt62_sol/receipt.json",
    "fugu/runs/owe200_s2_openai_gpt62_sol/rendered_prompt.json",
    "fugu/runs/owe200_s2_openai_gpt62_sol/response.json"
  ],
  "operads": {
    "mode": "operad_packet",
    "source_packet_yaml": "fugu/packets/owe200_seed_02_diaconescu_fork_soundness.yaml",
    "template": "templates/lean_soundness_operad.yaml",
    "licensed_operators": [
      "Op_world_indexed_diagram: each data type denotes a genuine Diagram (X : World → Type, toLeft : X .root → X .left, toRight : X .root → X .right) and each data term denotes a natural family (w : World) → Env G w → X w commuting with toLeft and toRight",
      "Op_metatheory_quot_lift: for `DT.quot A R` where `R` is ANY well-typed object relation on `A` in context, define `(X_quot w γ) := Quot (fun x y : X_A w γ => force R ... w)`. Monotonicity of `force R` along `root -> left/right` induces `toLeft_Q` and `toRight_Q` via Lean's `Quot.lift` + `Quot.sound` with ZERO section `rep` and ZERO `Classical.choice`, and `Quot.lift` on `Quot.mk` computes by `rfl`!",
      "Op_diaconescu_positive_control: prove inside the Lean file that Diaconescu's quotient `Quot Bool (fun x y => x = y ∨ P)` and its surjectivity `∀ q, ∃ b : Bool, mk b = q` ARE derivable in `HasType`, while `EM`, `WLEM`, and `BoolComp` remain unprovable!"
    ],
    "operad_layers": {
      "layer_0_environment": {
        "host_compiler": "Lean v4.33.1 (`import Init` only)",
        "allowed_axioms": "Only `propext` and `Quot.sound` (zero `Classical.choice`, zero `sorryAx`)",
        "semantic_carrier": "Genuine Fork Diagrams (X : World → Type with natural transition maps along root → left and root → right)"
      },
      "layer_1_tree_skeleton": {
        "operators": [
          "g1 := Syntax & Judgments (`HasType`, `DefEq`) with `Prop`, data types including `Bool`, arrows `A → B`, and general `Quot A R` parameterized by an object-language formula `R` (capable of referencing proposition variables `pv i`, so Diaconescu's relation `x = y ∨ P` is included!), with beta, Bool iota, `Quot.lift` iota (`liftQ f h (mk x) ≡ ap f x`), proof irrelevance, congruence, and conversion",
          "g2 := World-indexed Fork Diagram semantics where `El (quot A R) p w = Quot (fun x y => ...)` varies with world `w` and proposition valuation `p : PE`, with transition maps `toLeft`, `toRight` defined via Lean's `Quot.lift` + `Quot.sound` (no `rep` section!) and naturality proved via `@Quot.ind`",
          "g3 := Joint Soundness Theorem (`hasType_sound` and `defEq_sound`) validating both typing (including naturality along `Reach u v`!) and **every permitted derivation of typed equality (`DefEq`)** in the fork model",
          "g4 := Positive & Negative Controls: (a) `diaconescu_surj_derivable` showing `∀ P : Prop, ∀ q : Quot Bool (x = y ∨ P), ∃ b : Bool, mk b = q` IS derivable in `HasType`, and (b) `no_EM`, `no_WLEM`, `no_BoolComp` showing `EM`, `WLEM`, and `BoolComp` have NO closed proof in `HasType`, followed by `#print axioms` on all exported theorems"
        ]
      },
      "layer_2_congruence_ideals": [
        "IDEAL_ZERO_ERRORS_LEAN_4_33_1: `lean.exe Candidate.lean` exits with code 0, zero errors, zero `sorryAx`.",
        "IDEAL_CHOICE_FREE_AXIOMS: `#print axioms` lists at most `[propext, Quot.sound]`.",
        "IDEAL_DIACONESCU_QUOT_INCLUDED: `Quot` takes an object-language relation `R` that can depend on `Prop` variables, so Diaconescu's quotient collapses at `.left` and separates at `.right` for `splitOpen`."
      ]
    },
    "antibody_injections": [
      {
        "id": "AB_LEAN_01_NO_MATHLIB_ONLY_INIT",
        "rule": "Standalone `lean.exe Candidate.lean` on Lean v4.33.1: `import Init` ONLY."
      },
      {
        "id": "AB_LEAN_02_ZERO_CHOICE_ZERO_SORRY",
        "rule": "Zero `Classical.choice`, zero `sorry`, zero `admit`, zero user `axiom`."
      },
      {
        "id": "AB_MINED_COMPILER_01_QUOT_IND_NAMED_ARG",
        "rule": "Host Lean 4.33.1 compiler error from Gen 0: `Quot.ind` does NOT have a parameter named `motive`! Its signature is `@Quot.ind : ∀ {α : Sort u} {r : α → α → Prop} {β : Quot r → Prop}, (∀ a, β (Quot.mk r a)) → ∀ q, β q`. Pass `(β := fun z => ...)` or `@Quot.ind _ _ (fun z => ...)`, NEVER `(motive := ...)`.\n"
      },
      {
        "id": "AB_MINED_COMPILER_02_THEOREM_VS_DEF",
        "rule": "Host Lean 4.33.1 compiler error from Gen 0: Never declare `theorem foo : NonPropType` when the return type lies in `Type`! Use `def` for `Type`-valued functions and `theorem` strictly for `Prop`!\n"
      },
      {
        "id": "AB_MINED_COMPILER_03_CAST_AND_MATCH_SIMP",
        "rule": "Host Lean 4.33.1 compiler error from Gen 0: Avoid `coeD a b x := if h : a = b then cast ...` inside `match` expressions, which blocks `simp` in `beta`/`iota` cases and weakenings (`pop (pushD ...)`). Either use intrinsic/well-typed indices OR prove explicit `@[simp]` lemmas for `coeD a a x = x` and `wkD`/`subD` environment shifting (`run (.wkD e) a (pushD d b x) = run e a d`) BEFORE `joint_sound` and rewrite with `rw [coeSelf]` before matching!\n"
      },
      {
        "id": "AB_MINED_COMPILER_04_NO_DOC_COMMENT_BEFORE_NAMESPACE",
        "rule": "Host Lean 4.33.1 compiler error from Gen 0 (`gpt-5.4-mini`): Never place a `/-- ... -/` doc-comment immediately before `namespace` or `end`; use `/- ... -/` for module comments.\n"
      },
      {
        "id": "AB_MINED_SEMANTIC_05_NO_FIXED_BITS_TOY_QUOTIENT",
        "rule": "Adversarial scope rejection from Gen 0: Hardcoding `DT.quot` to a single decidable relation `Rel (x y : Bool × Bool) := x.1 = y.1` with a computable representative `rep` is a TOY that cannot even express Diaconescu's quotient `Quot Bool (fun x y => x = y ∨ P)`! Your `Quot` constructor MUST accept an arbitrary object-language relation `R` (at minimum any closed or proposition-parameterized relation `R` on `Bool`, so `P : Prop ⊢ Quot Bool (fun x y => x = y ∨ P)` is in the fragment!), interpreted as a genuine world-varying fork diagram `w ↦ Quot (R_w)` where `.left` can collapse `true` and `false` while `.root` and `.right` keep them distinct!\n"
      }
    ],
    "operators_used": [
      "Op_world_indexed_diagram",
      "Op_metatheory_quot_lift",
      "Op_diaconescu_positive_control"
    ],
    "intermediate_bindings": [],
    "congruence_checks": [],
    "invariant_witnesses": [],
    "candidate_antibodies_mined": [
      "Interpret root-world arrows as triples of functions with two commutation laws, not as root functions alone.",
      "Keep the quotient-lift semantic compatibility witness subordinate to a derivation of the object respect formula; the witness is not a typing rule by itself.",
      "For quotient transition naturality, use the native quotient induction motive at a fixed root environment, then check each branch on a constructor.",
      "Keep casts for general reindexing separate from computation rules; projection reindexing has reflexive transition equalities."
    ]
  },
  "prompt": {
    "packet_id": "OWE200_SEED_02_DIACONESCU_FORK_SOUNDNESS",
    "system_prompt": "Policy: SPK-001 | AuthorityEffect: None\nYou are a restrained SymSys type-theory and Lean 4 kernel engineer operating under policy SPK-001. Your candidate Lean 4 file will be compiled directly by Lean v4.33.1 (`import Init` only, no Mathlib) and audited via `#print axioms`.\n\nCore Rules:\n1. AuthorityEffect is None: only the host Lean 4.33.1 compiler and axiom audit certify.\n2. Lean 4.33.1 standalone constraint: start with `import Init` ONLY (do NOT import Mathlib, Std, or external packages).\n3. Zero-choice & zero-sorry gate: NO `sorry`, NO `admit`, NO user `axiom` declarations, and NO use of `Classical.choice`, `Classical.em`, `Classical.propDecidable`, or `byContradiction` anywhere in the file. `propext` and `Quot.sound` (and `funext`) in the metatheory are allowed.\n4. End the Lean file with `#print axioms` on every main soundness and unprovability theorem.\n5. Claim discipline: state explicitly what fragment of syntax/conversion is covered and what remains outside the fragment. Avoid hype words (proves, guarantees, mathematically verifies, fundamentally, impossible, universal, flawless, perfectly, clearly, obviously, simply, merely).\n6. Respect every entry in antibody_injections as a hard compiler/soundness failure mode to avoid.\n7. Return ONLY a single JSON object matching the attached JSON schema.\n\nLicensed Operators:\n- Op_world_indexed_diagram: each data type denotes a genuine Diagram (X : World → Type, toLeft : X .root → X .left, toRight : X .root → X .right) and each data term denotes a natural family (w : World) → Env G w → X w commuting with toLeft and toRight\n- Op_metatheory_quot_lift: for `DT.quot A R` where `R` is ANY well-typed object relation on `A` in context, define `(X_quot w γ) := Quot (fun x y : X_A w γ => force R ... w)`. Monotonicity of `force R` along `root -> left/right` induces `toLeft_Q` and `toRight_Q` via Lean's `Quot.lift` + `Quot.sound` with ZERO section `rep` and ZERO `Classical.choice`, and `Quot.lift` on `Quot.mk` computes by `rfl`!\n- Op_diaconescu_positive_control: prove inside the Lean file that Diaconescu's quotient `Quot Bool (fun x y => x = y ∨ P)` and its surjectivity `∀ q, ∃ b : Bool, mk b = q` ARE derivable in `HasType`, while `EM`, `WLEM`, and `BoolComp` remain unprovable!\n\nAntibody Injections (Forbidden Decoys / Failure Modes):\n- [AB_LEAN_01_NO_MATHLIB_ONLY_INIT] Standalone `lean.exe Candidate.lean` on Lean v4.33.1: `import Init` ONLY.\n- [AB_LEAN_02_ZERO_CHOICE_ZERO_SORRY] Zero `Classical.choice`, zero `sorry`, zero `admit`, zero user `axiom`.\n- [AB_MINED_COMPILER_01_QUOT_IND_NAMED_ARG] Host Lean 4.33.1 compiler error from Gen 0: `Quot.ind` does NOT have a parameter named `motive`! Its signature is `@Quot.ind : ∀ {α : Sort u} {r : α → α → Prop} {β : Quot r → Prop}, (∀ a, β (Quot.mk r a)) → ∀ q, β q`. Pass `(β := fun z => ...)` or `@Quot.ind _ _ (fun z => ...)`, NEVER `(motive := ...)`.\n\n- [AB_MINED_COMPILER_02_THEOREM_VS_DEF] Host Lean 4.33.1 compiler error from Gen 0: Never declare `theorem foo : NonPropType` when the return type lies in `Type`! Use `def` for `Type`-valued functions and `theorem` strictly for `Prop`!\n\n- [AB_MINED_COMPILER_03_CAST_AND_MATCH_SIMP] Host Lean 4.33.1 compiler error from Gen 0: Avoid `coeD a b x := if h : a = b then cast ...` inside `match` expressions, which blocks `simp` in `beta`/`iota` cases and weakenings (`pop (pushD ...)`). Either use intrinsic/well-typed indices OR prove explicit `@[simp]` lemmas for `coeD a a x = x` and `wkD`/`subD` environment shifting (`run (.wkD e) a (pushD d b x) = run e a d`) BEFORE `joint_sound` and rewrite with `rw [coeSelf]` before matching!\n\n- [AB_MINED_COMPILER_04_NO_DOC_COMMENT_BEFORE_NAMESPACE] Host Lean 4.33.1 compiler error from Gen 0 (`gpt-5.4-mini`): Never place a `/-- ... -/` doc-comment immediately before `namespace` or `end`; use `/- ... -/` for module comments.\n\n- [AB_MINED_SEMANTIC_05_NO_FIXED_BITS_TOY_QUOTIENT] Adversarial scope rejection from Gen 0: Hardcoding `DT.quot` to a single decidable relation `Rel (x y : Bool × Bool) := x.1 = y.1` with a computable representative `rep` is a TOY that cannot even express Diaconescu's quotient `Quot Bool (fun x y => x = y ∨ P)`! Your `Quot` constructor MUST accept an arbitrary object-language relation `R` (at minimum any closed or proposition-parameterized relation `R` on `Bool`, so `P : Prop ⊢ Quot Bool (fun x y => x = y ∨ P)` is in the fragment!), interpreted as a genuine world-varying fork diagram `w ↦ Quot (R_w)` where `.left` can collapse `true` and `false` while `.root` and `.right` keep them distinct!",
    "user_prompt": "Packet ID: OWE200_SEED_02_DIACONESCU_FORK_SOUNDNESS\n\nOperad Wireframe Layers:\nlayer_0_environment:\n  host_compiler: Lean v4.33.1 (`import Init` only)\n  allowed_axioms: Only `propext` and `Quot.sound` (zero `Classical.choice`, zero `sorryAx`)\n  semantic_carrier: \"Genuine Fork Diagrams (X : World \\u2192 Type with natural transition\\\n    \\ maps along root \\u2192 left and root \\u2192 right)\"\nlayer_1_tree_skeleton:\n  operators:\n  - \"g1 := Syntax & Judgments (`HasType`, `DefEq`) with `Prop`, data types including\\\n    \\ `Bool`, arrows `A \\u2192 B`, and general `Quot A R` parameterized by an object-language\\\n    \\ formula `R` (capable of referencing proposition variables `pv i`, so Diaconescu's\\\n    \\ relation `x = y \\u2228 P` is included!), with beta, Bool iota, `Quot.lift` iota\\\n    \\ (`liftQ f h (mk x) \\u2261 ap f x`), proof irrelevance, congruence, and conversion\"\n  - 'g2 := World-indexed Fork Diagram semantics where `El (quot A R) p w = Quot (fun\n    x y => ...)` varies with world `w` and proposition valuation `p : PE`, with transition\n    maps `toLeft`, `toRight` defined via Lean''s `Quot.lift` + `Quot.sound` (no `rep`\n    section!) and naturality proved via `@Quot.ind`'\n  - g3 := Joint Soundness Theorem (`hasType_sound` and `defEq_sound`) validating both\n    typing (including naturality along `Reach u v`!) and **every permitted derivation\n    of typed equality (`DefEq`)** in the fork model\n  - \"g4 := Positive & Negative Controls: (a) `diaconescu_surj_derivable` showing `\\u2200\\\n    \\ P : Prop, \\u2200 q : Quot Bool (x = y \\u2228 P), \\u2203 b : Bool, mk b = q`\\\n    \\ IS derivable in `HasType`, and (b) `no_EM`, `no_WLEM`, `no_BoolComp` showing\\\n    \\ `EM`, `WLEM`, and `BoolComp` have NO closed proof in `HasType`, followed by\\\n    \\ `#print axioms` on all exported theorems\"\nlayer_2_congruence_ideals:\n- 'IDEAL_ZERO_ERRORS_LEAN_4_33_1: `lean.exe Candidate.lean` exits with code 0, zero\n  errors, zero `sorryAx`.'\n- 'IDEAL_CHOICE_FREE_AXIOMS: `#print axioms` lists at most `[propext, Quot.sound]`.'\n- 'IDEAL_DIACONESCU_QUOT_INCLUDED: `Quot` takes an object-language relation `R` that\n  can depend on `Prop` variables, so Diaconescu''s quotient collapses at `.left` and\n  separates at `.right` for `splitOpen`.'\n\nSeed Task:\nProduce a complete, clean, zero-error, zero-sorry Lean 4.33.1 file (`import Init` only) in `lean_code` that resolves all Generation-0 compiler and anti-toy defects:\n1. Formalize the choice-free calculus (`HasType` and `DefEq`, including beta, Bool iota, `Quot.lift` iota on `Quot.mk`, `Prop` proof irrelevance, congruence, and conversion) where `Quot` is parameterized by an object-language relation formula `R` (allowing `Prop` variables `pv i`, so Diaconescu's quotient `Quot Bool (fun x y => x = y ∨ P)` is genuinely inside the fragment).\n2. Interpret data types as world-varying Fork Diagrams (`w ↦ Type` with natural restriction maps along `Reach u v`) using Lean's native `Quot` + `Quot.sound` + `propext` at each world `w` (no computable section `rep`, no `Classical.choice`). Keep the representation clean (e.g. intrinsic well-typed terms or clean explicit weakening/substitution lemmas proved before `joint_sound`) so every `beta`, `iota`, `Quot.ind`, and naturality proof compiles on Lean 4.33.1 without a single error.\n3. Prove `hasType_sound` and `defEq_sound` (establishing that every permitted derivation of typed equality holds in the fork model), prove the positive control `diaconescu_surj_derivable` (or well-typedness of Diaconescu's quotient), and prove `no_EM`, `no_WLEM`, and `no_BoolComp`.\n4. End with `#print axioms` for `hasType_sound`, `defEq_sound`, `no_EM`, `no_WLEM`, and `no_BoolComp`.",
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
      "prompt_family_id": "OWE200_SEED_02_DIACONESCU_FORK_SOUNDNESS",
      "generation_id": 1,
      "status": "DERIVED",
      "operators_used": [
        "Op_world_indexed_diagram",
        "Op_metatheory_quot_lift",
        "Op_diaconescu_positive_control"
      ],
      "fragment_covered": [
        "Model-indexed rule trees with displayed data types, context extension and substitution, Bool, internal arrows, proposition variables, and intuitionistic predicate logic.",
        "Quot A R for any relation formula derivable in the two-variable extension of the ambient context, including relations on quotient types and relations using ambient proposition and data variables.",
        "Typed conversion, congruence, arrow beta, Bool iota, quotient-lift iota, propositional proof irrelevance, and proposition-valued quotient induction.",
        "Internal quantification over propositions, Diaconescu quotient surjectivity, and fork countermodels to EM, WLEM, and BoolComp, where BoolComp is Boolean representation of every proposition by an iff."
      ],
      "first_omitted_judgment": "Conversion of Quot A R along a change of base type A with transport of the dependent relation R. Quotient congruence here changes R at fixed A. There is no raw-syntax elaborator, general dependent function type, or data-valued dependent quotient eliminator.",
      "lean_code": "import Init\n\n/- Model-indexed rule trees. Semantic indices supply the operations of the\n   fork model; the constructors of HasType specify the permitted derivations. -/\nnamespace ForkPacket\n\ninductive World where\n  | root | left | right\n\ninductive Reach : World → World → Type where\n  | refl (w : World) : Reach w w\n  | goL : Reach .root .left\n  | goR : Reach .root .right\n\nstructure Diagram where\n  X : World → Type\n  l : X .root → X .left\n  r : X .root → X .right\n\nvariable {G H K : Diagram}\n\ndef resD (G : Diagram) {u v : World} (k : Reach u v) : G.X u → G.X v :=\n  match k with\n  | .refl _ => fun x => x\n  | .goL => G.l\n  | .goR => G.r\n\nstructure Mor (H G : Diagram) where\n  run : (w : World) → H.X w → G.X w\n  nl : ∀ g, G.l (run .root g) = run .left (H.l g)\n  nr : ∀ g, G.r (run .root g) = run .right (H.r g)\n\ndef ident (G : Diagram) : Mor G G := ⟨fun _ g => g, fun _ => rfl, fun _ => rfl⟩\n\ndef comp (s : Mor H G) (t : Mor K H) : Mor K G where\n  run w g := s.run w (t.run w g)\n  nl g := (s.nl _).trans (congrArg (s.run .left) (t.nl g))\n  nr g := (s.nr _).trans (congrArg (s.run .right) (t.nr g))\n\nstructure Fam (G : Diagram) where\n  X : (w : World) → G.X w → Type\n  l : (g : G.X .root) → X .root g → X .left (G.l g)\n  r : (g : G.X .root) → X .root g → X .right (G.r g)\n\nvariable {A B : Fam G}\n\ndef fiber (A : Fam G) (g : G.X .root) : Diagram where\n  X w := match w with\n    | .root => A.X .root g\n    | .left => A.X .left (G.l g)\n    | .right => A.X .right (G.r g)\n  l := A.l g\n  r := A.r g\n\ndef resF (A : Fam G) {u v : World} (k : Reach u v) :\n    (g : G.X u) → A.X u g → A.X v (resD G k g) :=\n  match k with\n  | .refl _ => fun _ x => x\n  | .goL => A.l\n  | .goR => A.r\n\nstructure Sec {G : Diagram} (A : Fam G) where\n  run : (w : World) → (g : G.X w) → A.X w g\n  nl : ∀ g, A.l g (run .root g) = run .left (G.l g)\n  nr : ∀ g, A.r g (run .root g) = run .right (G.r g)\n\ntheorem secNat (t : Sec A) {u v : World} (k : Reach u v) (g : G.X u) :\n    resF A k g (t.run u g) = t.run v (resD G k g) := by\n  cases k with\n  | refl => rfl\n  | goL => exact t.nl g\n  | goR => exact t.nr g\n\ntheorem secExt {s t : Sec A} (e : ∀ w g, s.run w g = t.run w g) : s = t := by\n  cases s with\n  | mk f fl fr =>\n    cases t with\n    | mk g gl gr =>\n      have h : f = g := funext (fun w => funext (fun a => e w a))\n      cases h\n      rfl\n\ndef extend (A : Fam G) : Diagram where\n  X w := Sigma (A.X w)\n  l z := ⟨G.l z.1, A.l z.1 z.2⟩\n  r z := ⟨G.r z.1, A.r z.1 z.2⟩\n\ndef drop (A : Fam G) : Mor (extend A) G :=\n  ⟨fun _ z => z.1, fun _ => rfl, fun _ => rfl⟩\n\ndef pull (A : Fam G) (s : Mor H G) : Fam H where\n  X w g := A.X w (s.run w g)\n  l g x := cast (congrArg (A.X .left) (s.nl g)) (A.l (s.run .root g) x)\n  r g x := cast (congrArg (A.X .right) (s.nr g)) (A.r (s.run .root g) x)\n\nprivate theorem moveVal {I : Type} {F : I → Type} (f : (i : I) → F i)\n    {i j : I} (h : i = j) : cast (congrArg F h) (f i) = f j := by\n  cases h\n  rfl\n\ndef subT (t : Sec A) (s : Mor H G) : Sec (pull A s) where\n  run w g := t.run w (s.run w g)\n  nl g := (congrArg (cast (congrArg (A.X .left) (s.nl g))) (t.nl (s.run .root g))).trans\n    (moveVal (t.run .left) (s.nl g))\n  nr g := (congrArg (cast (congrArg (A.X .right) (s.nr g))) (t.nr (s.run .root g))).trans\n    (moveVal (t.run .right) (s.nr g))\n\ndef vz (A : Fam G) : Sec (pull A (drop A)) :=\n  ⟨fun _ z => z.2, fun _ => rfl, fun _ => rfl⟩\n\nprivate theorem sigmaPath {I : Type} {F : I → Type} {i j : I}\n    {a : F i} {b : F j} (h : i = j) (e : cast (congrArg F h) a = b) :\n    (Sigma.mk i a : Sigma F) = Sigma.mk j b := by\n  cases h\n  cases e\n  rfl\n\ndef snoc (s : Mor H G) (t : Sec (pull A s)) : Mor H (extend A) where\n  run w g := ⟨s.run w g, t.run w g⟩\n  nl g := sigmaPath (F := A.X .left) (s.nl g) (t.nl g)\n  nr g := sigmaPath (F := A.X .right) (s.nr g) (t.nr g)\n\ndef ins (t : Sec A) : Mor G (extend A) where\n  run w g := ⟨g, t.run w g⟩\n  nl g := congrArg (fun a => (⟨G.l g, a⟩ : (extend A).X .left)) (t.nl g)\n  nr g := congrArg (fun a => (⟨G.r g, a⟩ : (extend A).X .right)) (t.nr g)\n\nstructure Pred (G : Diagram) where\n  run : (w : World) → G.X w → Prop\n  nl : ∀ g, run .root g → run .left (G.l g)\n  nr : ∀ g, run .root g → run .right (G.r g)\n\ntheorem predNat (P : Pred G) {u v : World} (k : Reach u v) (g : G.X u)\n    (h : P.run u g) : P.run v (resD G k g) := by\n  cases k with\n  | refl => exact h\n  | goL => exact P.nl g h\n  | goR => exact P.nr g h\n\ndef pullP (P : Pred G) (s : Mor H G) : Pred H where\n  run w g := P.run w (s.run w g)\n  nl g h := cast (congrArg (P.run .left) (s.nl g)) (P.nl _ h)\n  nr g h := cast (congrArg (P.run .right) (s.nr g)) (P.nr _ h)\n\ndef topF : Pred G := ⟨fun _ _ => True, fun _ h => h, fun _ h => h⟩\ndef botF : Pred G := ⟨fun _ _ => False, fun _ h => h, fun _ h => h⟩\n\ndef andF (P Q : Pred G) : Pred G where\n  run w g := P.run w g ∧ Q.run w g\n  nl g h := ⟨P.nl g h.1, Q.nl g h.2⟩\n  nr g h := ⟨P.nr g h.1, Q.nr g h.2⟩\n\ndef orF (P Q : Pred G) : Pred G where\n  run w g := P.run w g ∨ Q.run w g\n  nl g h := Or.elim h (fun p => Or.inl (P.nl g p)) (fun q => Or.inr (Q.nl g q))\n  nr g h := Or.elim h (fun p => Or.inl (P.nr g p)) (fun q => Or.inr (Q.nr g q))\n\ndef impF (P Q : Pred G) : Pred G where\n  run w g := ∀ v (k : Reach w v), P.run v (resD G k g) → Q.run v (resD G k g)\n  nl g h := by\n    intro v k\n    cases k\n    exact h .left .goL\n  nr g h := by\n    intro v k\n    cases k\n    exact h .right .goR\n\ndef notF (P : Pred G) : Pred G := impF P botF\n\ndef allF (P : Pred (extend A)) : Pred G where\n  run w g := ∀ v (k : Reach w v) (a : A.X v (resD G k g)), P.run v ⟨resD G k g, a⟩\n  nl g h := by\n    intro v k\n    cases k\n    exact h .left .goL\n  nr g h := by\n    intro v k\n    cases k\n    exact h .right .goR\n\ndef exF (P : Pred (extend A)) : Pred G where\n  run w g := ∃ a : A.X w g, P.run w ⟨g, a⟩\n  nl g h := by\n    cases h with\n    | intro a ha => exact ⟨A.l g a, P.nl ⟨g, a⟩ ha⟩\n  nr g h := by\n    cases h with\n    | intro a ha => exact ⟨A.r g a, P.nr ⟨g, a⟩ ha⟩\n\ndef eqF (s t : Sec A) : Pred G where\n  run w g := s.run w g = t.run w g\n  nl g e := (s.nl g).symm.trans ((congrArg (A.l g) e).trans (t.nl g))\n  nr g e := (s.nr g).symm.trans ((congrArg (A.r g) e).trans (t.nr g))\n\ndef Ent (P Q : Pred G) : Prop := ∀ w g, P.run w g → Q.run w g\n\nstructure Open where\n  truth : World → Prop\n  l : truth .root → truth .left\n  r : truth .root → truth .right\n\ndef PX : World → Type\n  | .root => Open\n  | .left => Prop\n  | .right => Prop\n\ndef holds : (w : World) → PX w → Prop\n  | .root, p => p.truth .root\n  | .left, p => p\n  | .right, p => p\n\ndef propF (G : Diagram) : Fam G :=\n  ⟨fun w _ => PX w, fun _ p => p.truth .left, fun _ p => p.truth .right⟩\n\ndef atom (t : Sec (propF G)) : Pred G where\n  run w g := holds w (t.run w g)\n  nl g h := cast (t.nl g) ((t.run .root g).l h)\n  nr g h := cast (t.nr g) ((t.run .root g).r h)\n\nabbrev PE := Nat → Open\n\ndef pEnv : Diagram :=\n  ⟨fun w => Nat → PX w, fun p i => (p i).truth .left, fun p i => (p i).truth .right⟩\n\ndef slot (i : Nat) : Sec (propF pEnv) :=\n  ⟨fun _ p => p i, fun _ => rfl, fun _ => rfl⟩\n\ndef pv (i : Nat) : Pred pEnv := atom (slot i)\n\ndef boolF (G : Diagram) : Fam G := ⟨fun _ _ => Bool, fun _ b => b, fun _ b => b⟩\n\ndef lit (b : Bool) : Sec (boolF G) := ⟨fun _ _ => b, fun _ => rfl, fun _ => rfl⟩\n\nprivate def pick {T : Type} (b : Bool) (t f : T) : T :=\n  match b with\n  | true => t\n  | false => f\n\ndef branch (c : Sec (boolF G)) (t f : Sec A) : Sec A where\n  run w g := pick (c.run w g) (t.run w g) (f.run w g)\n  nl g := by\n    change A.l g (pick (c.run .root g) (t.run .root g) (f.run .root g)) =\n      pick (c.run .left (G.l g)) (t.run .left (G.l g)) (f.run .left (G.l g))\n    have ec : c.run .root g = c.run .left (G.l g) := c.nl g\n    rw [← ec]\n    cases c.run .root g\n    · exact f.nl g\n    · exact t.nl g\n  nr g := by\n    change A.r g (pick (c.run .root g) (t.run .root g) (f.run .root g)) =\n      pick (c.run .right (G.r g)) (t.run .right (G.r g)) (f.run .right (G.r g))\n    have ec : c.run .root g = c.run .right (G.r g) := c.nr g\n    rw [← ec]\n    cases c.run .root g\n    · exact f.nr g\n    · exact t.nr g\n\nstructure RootFn {G : Diagram} (A B : Fam G) (g : G.X .root) where\n  fr : A.X .root g → B.X .root g\n  fl : A.X .left (G.l g) → B.X .left (G.l g)\n  fg : A.X .right (G.r g) → B.X .right (G.r g)\n  nl : ∀ x, B.l g (fr x) = fl (A.l g x)\n  nr : ∀ x, B.r g (fr x) = fg (A.r g x)\n\ndef arr (A B : Fam G) : Fam G where\n  X w := match w with\n    | .root => RootFn A B\n    | .left => fun g => A.X .left g → B.X .left g\n    | .right => fun g => A.X .right g → B.X .right g\n  l _ f := f.fl\n  r _ f := f.fg\n\ndef ev (A B : Fam G) : (w : World) → (g : G.X w) → (arr A B).X w g → A.X w g → B.X w g\n  | .root, _, f, a => f.fr a\n  | .left, _, f, a => f a\n  | .right, _, f, a => f a\n\nprivate def lamRun (A B : Fam G) (t : Sec (pull B (drop A))) :\n    (w : World) → (g : G.X w) → (arr A B).X w g\n  | .root, g => ⟨fun a => t.run .root ⟨g, a⟩,\n      fun a => t.run .left ⟨G.l g, a⟩, fun a => t.run .right ⟨G.r g, a⟩,\n      fun a => t.nl ⟨g, a⟩, fun a => t.nr ⟨g, a⟩⟩\n  | .left, g => fun a => t.run .left ⟨g, a⟩\n  | .right, g => fun a => t.run .right ⟨g, a⟩\n\ndef lam (t : Sec (pull B (drop A))) : Sec (arr A B) :=\n  ⟨lamRun A B t, fun _ => rfl, fun _ => rfl⟩\n\ndef ap (f : Sec (arr A B)) (a : Sec A) : Sec B where\n  run w g := ev A B w g (f.run w g) (a.run w g)\n  nl g := ((f.run .root g).nl _).trans\n    ((congrFun (f.nl g) (A.l g (a.run .root g))).trans\n      (congrArg (f.run .left (G.l g)) (a.nl g)))\n  nr g := ((f.run .root g).nr _).trans\n    ((congrFun (f.nr g) (A.r g (a.run .root g))).trans\n      (congrArg (f.run .right (G.r g)) (a.nr g)))\n\ndef body (f : Sec (arr A B)) : Sec (pull B (drop A)) where\n  run w z := ev A B w z.1 (f.run w z.1) z.2\n  nl z := ((f.run .root z.1).nl z.2).trans (congrFun (f.nl z.1) (A.l z.1 z.2))\n  nr z := ((f.run .root z.1).nr z.2).trans (congrFun (f.nr z.1) (A.r z.1 z.2))\n\nabbrev pairCtx (A : Fam G) := extend (pull A (drop A))\nabbrev fstM (A : Fam G) : Mor (pairCtx A) (extend A) := drop (pull A (drop A))\n\ndef sndM (A : Fam G) : Mor (pairCtx A) (extend A) :=\n  ⟨fun _ z => ⟨z.1.1, z.2⟩, fun _ => rfl, fun _ => rfl⟩\n\ndef baseM (A : Fam G) : Mor (pairCtx A) G := comp (drop A) (fstM A)\n\ndef qRel (R : Pred (pairCtx A)) (w : World) (g : G.X w) (x y : A.X w g) : Prop :=\n  R.run w ⟨⟨g, x⟩, y⟩\n\ndef qF (A : Fam G) (R : Pred (pairCtx A)) : Fam G where\n  X w g := Quot (qRel R w g)\n  l g := Quot.lift (fun a => Quot.mk (qRel R .left (G.l g)) (A.l g a))\n    (fun a b h => Quot.sound (R.nl ⟨⟨g, a⟩, b⟩ h))\n  r g := Quot.lift (fun a => Quot.mk (qRel R .right (G.r g)) (A.r g a))\n    (fun a b h => Quot.sound (R.nr ⟨⟨g, a⟩, b⟩ h))\n\ndef mkQ (R : Pred (pairCtx A)) (t : Sec A) : Sec (qF A R) where\n  run w g := Quot.mk (qRel R w g) (t.run w g)\n  nl g := congrArg (Quot.mk (qRel R .left (G.l g))) (t.nl g)\n  nr g := congrArg (Quot.mk (qRel R .right (G.r g))) (t.nr g)\n\nprivate theorem moveMk (R : Pred (pairCtx A)) {w : World} {g g' : G.X w}\n    (e : g = g') (a : A.X w g) :\n    cast (congrArg ((qF A R).X w) e) (Quot.mk (qRel R w g) a) =\n    Quot.mk (qRel R w g') (cast (congrArg (A.X w) e) a) := by\n  cases e\n  rfl\n\ndef mkAlong (s : Mor H G) (R : Pred (pairCtx A)) (t : Sec (pull A s)) :\n    Sec (pull (qF A R) s) where\n  run w g := Quot.mk (qRel R w (s.run w g)) (t.run w g)\n  nl g := (moveMk R (s.nl g) (A.l (s.run .root g) (t.run .root g))).trans\n    (congrArg (Quot.mk (qRel R .left (s.run .left (H.l g)))) (t.nl g))\n  nr g := (moveMk R (s.nr g) (A.r (s.run .root g) (t.run .root g))).trans\n    (congrArg (Quot.mk (qRel R .right (s.run .right (H.r g)))) (t.nr g))\n\ndef mark (R : Pred (pairCtx A)) : Mor (extend A) (extend (qF A R)) where\n  run w z := ⟨z.1, Quot.mk (qRel R w z.1) z.2⟩\n  nl _ := rfl\n  nr _ := rfl\n\ndef mark1 (R : Pred (pairCtx A)) : Sec (pull (qF A R) (baseM A)) :=\n  ⟨fun w z => Quot.mk (qRel R w z.1.1) z.1.2, fun _ => rfl, fun _ => rfl⟩\n\ndef mark2 (R : Pred (pairCtx A)) : Sec (pull (qF A R) (baseM A)) :=\n  ⟨fun w z => Quot.mk (qRel R w z.1.1) z.2, fun _ => rfl, fun _ => rfl⟩\n\ndef respect (R : Pred (pairCtx A)) (f : Sec (arr A B)) : Pred (pairCtx A) :=\n  impF R (eqF (A := pull B (baseM A)) (subT (body f) (fstM A)) (subT (body f) (sndM A)))\n\ndef RespectsAt (R : Pred (pairCtx A)) (t : Sec (pull B (drop A))) : Prop :=\n  ∀ w (g : G.X w) (x y : A.X w g), qRel R w g x y → t.run w ⟨g, x⟩ = t.run w ⟨g, y⟩\n\nprivate def qRun (R : Pred (pairCtx A)) (t : Sec (pull B (drop A))) (h : RespectsAt R t)\n    (w : World) (z : (extend (qF A R)).X w) : B.X w z.1 :=\n  Quot.lift (fun a => t.run w ⟨z.1, a⟩) (h w z.1) z.2\n\ndef qRec (R : Pred (pairCtx A)) (t : Sec (pull B (drop A))) (h : RespectsAt R t) :\n    Sec (pull B (drop (qF A R))) where\n  run := qRun R t h\n  nl z := by\n    cases z with\n    | mk g q =>\n      exact @Quot.ind _ (qRel R .root g)\n        (fun z' => B.l g (qRun R t h .root ⟨g, z'⟩) =\n          qRun R t h .left ⟨G.l g, (qF A R).l g z'⟩)\n        (fun a => t.nl ⟨g, a⟩) q\n  nr z := by\n    cases z with\n    | mk g q =>\n      exact @Quot.ind _ (qRel R .root g)\n        (fun z' => B.r g (qRun R t h .root ⟨g, z'⟩) =\n          qRun R t h .right ⟨G.r g, (qF A R).r g z'⟩)\n        (fun a => t.nr ⟨g, a⟩) q\n\ndef liftQ (R : Pred (pairCtx A)) (f : Sec (arr A B)) (h : Ent topF (respect R f)) :\n    Sec (arr (qF A R) B) :=\n  lam (qRec R (body f) (fun w g x y e => h w ⟨⟨g, x⟩, y⟩ True.intro w (.refl w) e))\n\nprivate theorem betaSem (t : Sec (pull B (drop A))) (a : Sec A) :\n    ap (lam t) a = subT t (ins a) := by\n  apply secExt\n  intro w\n  cases w <;> intro g <;> rfl\n\nprivate theorem liftIotaSem (R : Pred (pairCtx A)) (f : Sec (arr A B))\n    (h : Ent topF (respect R f)) (a : Sec A) : ap (liftQ R f h) (mkQ R a) = ap f a := by\n  apply secExt\n  intro w\n  cases w <;> intro g <;> rfl\n\nprivate theorem liftCongSem (R : Pred (pairCtx A)) {f g : Sec (arr A B)}\n    (h : Ent topF (respect R f)) (k : Ent topF (respect R g)) (e : f = g) :\n    liftQ R f h = liftQ R g k := by\n  cases e\n  rfl\n\nprivate theorem qIndSem (R : Pred (pairCtx A)) {U : Pred G} {P : Pred (extend (qF A R))}\n    (d : Ent (pullP U (drop A)) (pullP P (mark R))) : Ent U (allF P) := by\n  intro w g h v k q\n  exact @Quot.ind _ (qRel R v (resD G k g))\n    (fun z => P.run v ⟨resD G k g, z⟩)\n    (fun a => d v ⟨resD G k g, a⟩ (predNat U k g h)) q\n\ndef castSec (e : A = B) (t : Sec A) : Sec B := e ▸ t\n\ninductive J where\n  | ty {G : Diagram} (A : Fam G)\n  | tm {G : Diagram} {A : Fam G} (t : Sec A)\n  | sub {G H : Diagram} (s : Mor H G)\n  | fm {G : Diagram} (P : Pred G)\n  | pr {G : Diagram} (U P : Pred G)\n  | de {G : Diagram} {A : Fam G} (s t : Sec A)\n  | fe {G : Diagram} (P Q : Pred G)\n  | te {G : Diagram} (A B : Fam G)\n\ninductive HasType : J → Type 1 where\n  | tBool {G : Diagram} : HasType (.ty (boolF G))\n  | tProp {G : Diagram} : HasType (.ty (propF G))\n  | tArr {G : Diagram} {A B : Fam G} :\n      HasType (.ty A) → HasType (.ty B) → HasType (.ty (arr A B))\n  | tQuot {G : Diagram} {A : Fam G} {R : Pred (pairCtx A)} :\n      HasType (.ty A) → HasType (.fm R) → HasType (.ty (qF A R))\n  | tSub {G H : Diagram} {A : Fam G} {s : Mor H G} :\n      HasType (.ty A) → HasType (.sub s) → HasType (.ty (pull A s))\n  | sId {G : Diagram} : HasType (.sub (ident G))\n  | sComp {G H K : Diagram} {s : Mor H G} {t : Mor K H} :\n      HasType (.sub s) → HasType (.sub t) → HasType (.sub (comp s t))\n  | sDrop {G : Diagram} {A : Fam G} : HasType (.ty A) → HasType (.sub (drop A))\n  | sIns {G : Diagram} {A : Fam G} {t : Sec A} : HasType (.tm t) → HasType (.sub (ins t))\n  | sMark {G : Diagram} {A : Fam G} {R : Pred (pairCtx A)} :\n      HasType (.ty A) → HasType (.fm R) → HasType (.sub (mark R))\n  | vZero {G : Diagram} {A : Fam G} : HasType (.ty A) → HasType (.tm (vz A))\n  | vSub {G H : Diagram} {A : Fam G} {t : Sec A} {s : Mor H G} :\n      HasType (.tm t) → HasType (.sub s) → HasType (.tm (subT t s))\n  | vLit {G : Diagram} (b : Bool) : HasType (.tm (lit (G := G) b))\n  | vBool {G : Diagram} {A : Fam G} {c : Sec (boolF G)} {t f : Sec A} :\n      HasType (.tm c) → HasType (.tm t) → HasType (.tm f) → HasType (.tm (branch c t f))\n  | vLam {G : Diagram} {A B : Fam G} {t : Sec (pull B (drop A))} :\n      HasType (.ty A) → HasType (.ty B) → HasType (.tm t) → HasType (.tm (lam t))\n  | vAp {G : Diagram} {A B : Fam G} {f : Sec (arr A B)} {t : Sec A} :\n      HasType (.tm f) → HasType (.tm t) → HasType (.tm (ap f t))\n  | vMk {G : Diagram} {A : Fam G} {R : Pred (pairCtx A)} {t : Sec A} :\n      HasType (.fm R) → HasType (.tm t) → HasType (.tm (mkQ R t))\n  | vMkAlong {G H : Diagram} {A : Fam G} (s : Mor H G) (R : Pred (pairCtx A))\n      {t : Sec (pull A s)} :\n      HasType (.sub s) → HasType (.fm R) → HasType (.tm t) → HasType (.tm (mkAlong s R t))\n  | vLift {G : Diagram} {A B : Fam G} {R : Pred (pairCtx A)} {f : Sec (arr A B)}\n      (h : Ent topF (respect R f)) : HasType (.fm R) → HasType (.tm f) →\n      HasType (.pr topF (respect R f)) → HasType (.tm (liftQ R f h))\n  | vConv {G : Diagram} {A B : Fam G} {t : Sec A} (h : A = B) :\n      HasType (.te A B) → HasType (.tm t) → HasType (.tm (castSec h t))\n  | fTop {G : Diagram} : HasType (.fm (topF (G := G)))\n  | fBot {G : Diagram} : HasType (.fm (botF (G := G)))\n  | fSlot (i : Nat) : HasType (.fm (pv i))\n  | fAtom {G : Diagram} {t : Sec (propF G)} : HasType (.tm t) → HasType (.fm (atom t))\n  | fEq {G : Diagram} {A : Fam G} {s t : Sec A} :\n      HasType (.tm s) → HasType (.tm t) → HasType (.fm (eqF s t))\n  | fAnd {G : Diagram} {P Q : Pred G} : HasType (.fm P) → HasType (.fm Q) → HasType (.fm (andF P Q))\n  | fOr {G : Diagram} {P Q : Pred G} : HasType (.fm P) → HasType (.fm Q) → HasType (.fm (orF P Q))\n  | fImp {G : Diagram} {P Q : Pred G} : HasType (.fm P) → HasType (.fm Q) → HasType (.fm (impF P Q))\n  | fAll {G : Diagram} {A : Fam G} {P : Pred (extend A)} :\n      HasType (.ty A) → HasType (.fm P) → HasType (.fm (allF P))\n  | fEx {G : Diagram} {A : Fam G} {P : Pred (extend A)} :\n      HasType (.ty A) → HasType (.fm P) → HasType (.fm (exF P))\n  | fSub {G H : Diagram} {P : Pred G} {s : Mor H G} :\n      HasType (.fm P) → HasType (.sub s) → HasType (.fm (pullP P s))\n  | pHyp {G : Diagram} {P : Pred G} : HasType (.fm P) → HasType (.pr P P)\n  | pTop {G : Diagram} {U : Pred G} : HasType (.fm U) → HasType (.pr U topF)\n  | pFalse {G : Diagram} {U P : Pred G} : HasType (.pr U botF) → HasType (.fm P) → HasType (.pr U P)\n  | pAnd {G : Diagram} {U P Q : Pred G} :\n      HasType (.pr U P) → HasType (.pr U Q) → HasType (.pr U (andF P Q))\n  | pAndL {G : Diagram} {U P Q : Pred G} : HasType (.pr U (andF P Q)) → HasType (.pr U P)\n  | pAndR {G : Diagram} {U P Q : Pred G} : HasType (.pr U (andF P Q)) → HasType (.pr U Q)\n  | pOrL {G : Diagram} {U P Q : Pred G} : HasType (.pr U P) → HasType (.fm Q) → HasType (.pr U (orF P Q))\n  | pOrR {G : Diagram} {U P Q : Pred G} : HasType (.fm P) → HasType (.pr U Q) → HasType (.pr U (orF P Q))\n  | pOrE {G : Diagram} {U P Q S : Pred G} : HasType (.pr U (orF P Q)) →\n      HasType (.pr (andF U P) S) → HasType (.pr (andF U Q) S) → HasType (.pr U S)\n  | pImpI {G : Diagram} {U P Q : Pred G} : HasType (.pr (andF U P) Q) → HasType (.pr U (impF P Q))\n  | pImpE {G : Diagram} {U P Q : Pred G} :\n      HasType (.pr U (impF P Q)) → HasType (.pr U P) → HasType (.pr U Q)\n  | pAllI {G : Diagram} {A : Fam G} {U : Pred G} {P : Pred (extend A)} :\n      HasType (.ty A) → HasType (.pr (pullP U (drop A)) P) → HasType (.pr U (allF P))\n  | pAllE {G : Diagram} {A : Fam G} {U : Pred G} {P : Pred (extend A)} (t : Sec A) :\n      HasType (.pr U (allF P)) → HasType (.tm t) → HasType (.pr U (pullP P (ins t)))\n  | pExI {G H : Diagram} {A : Fam G} {U : Pred H} {P : Pred (extend A)}\n      (s : Mor H G) (t : Sec (pull A s)) : HasType (.sub s) → HasType (.tm t) → HasType (.fm P) →\n      HasType (.pr U (pullP P (snoc s t))) → HasType (.pr U (pullP (exF P) s))\n  | pExE {G : Diagram} {A : Fam G} {U Q : Pred G} {P : Pred (extend A)} :\n      HasType (.pr U (exF P)) → HasType (.pr (andF (pullP U (drop A)) P) (pullP Q (drop A))) →\n      HasType (.pr U Q)\n  | pRefl {G : Diagram} {A : Fam G} {U : Pred G} {t : Sec A} :\n      HasType (.tm t) → HasType (.pr U (eqF t t))\n  | pSub {G H : Diagram} {U P : Pred G} {s : Mor H G} :\n      HasType (.sub s) → HasType (.pr U P) → HasType (.pr (pullP U s) (pullP P s))\n  | pConv {G : Diagram} {U P Q : Pred G} :\n      HasType (.fe P Q) → HasType (.pr U P) → HasType (.pr U Q)\n  | pQSound {G : Diagram} {A : Fam G} {R : Pred (pairCtx A)} :\n      HasType (.ty A) → HasType (.fm R) → HasType (.pr R (eqF (mark1 R) (mark2 R)))\n  | pQInd {G : Diagram} {A : Fam G} {U : Pred G} (R : Pred (pairCtx A)) {P : Pred (extend (qF A R))} :\n      HasType (.ty A) → HasType (.fm R) → HasType (.fm P) →\n      HasType (.pr (pullP U (drop A)) (pullP P (mark R))) → HasType (.pr U (allF P))\n  | eRefl {G : Diagram} {A : Fam G} {t : Sec A} : HasType (.tm t) → HasType (.de t t)\n  | eSym {G : Diagram} {A : Fam G} {s t : Sec A} : HasType (.de s t) → HasType (.de t s)\n  | eTrans {G : Diagram} {A : Fam G} {s t u : Sec A} :\n      HasType (.de s t) → HasType (.de t u) → HasType (.de s u)\n  | eLam {G : Diagram} {A B : Fam G} {s t : Sec (pull B (drop A))} :\n      HasType (.de s t) → HasType (.de (lam s) (lam t))\n  | eAp {G : Diagram} {A B : Fam G} {f g : Sec (arr A B)} {s t : Sec A} :\n      HasType (.de f g) → HasType (.de s t) → HasType (.de (ap f s) (ap g t))\n  | eSub {G H : Diagram} {A : Fam G} (s : Mor H G) {t u : Sec A} :\n      HasType (.sub s) → HasType (.de t u) → HasType (.de (subT t s) (subT u s))\n  | eBool {G : Diagram} {A : Fam G} {c d : Sec (boolF G)} {t u f g : Sec A} :\n      HasType (.de c d) → HasType (.de t u) → HasType (.de f g) →\n      HasType (.de (branch c t f) (branch d u g))\n  | eMk {G : Diagram} {A : Fam G} (R : Pred (pairCtx A)) {t u : Sec A} :\n      HasType (.fm R) → HasType (.de t u) → HasType (.de (mkQ R t) (mkQ R u))\n  | eMkAlong {G H : Diagram} {A : Fam G} (s : Mor H G) (R : Pred (pairCtx A)) {t u : Sec (pull A s)} :\n      HasType (.sub s) → HasType (.fm R) → HasType (.de t u) →\n      HasType (.de (mkAlong s R t) (mkAlong s R u))\n  | eLift {G : Diagram} {A B : Fam G} (R : Pred (pairCtx A)) {f g : Sec (arr A B)}\n      (h : Ent topF (respect R f)) (k : Ent topF (respect R g)) :\n      HasType (.fm R) → HasType (.de f g) → HasType (.pr topF (respect R f)) →\n      HasType (.pr topF (respect R g)) → HasType (.de (liftQ R f h) (liftQ R g k))\n  | eCast {G : Diagram} {A B : Fam G} (h : A = B) {t u : Sec A} :\n      HasType (.te A B) → HasType (.de t u) → HasType (.de (castSec h t) (castSec h u))\n  | eBeta {G : Diagram} {A B : Fam G} (t : Sec (pull B (drop A))) (a : Sec A) :\n      HasType (.tm t) → HasType (.tm a) → HasType (.de (ap (lam t) a) (subT t (ins a)))\n  | eTrue {G : Diagram} {A : Fam G} {t f : Sec A} :\n      HasType (.tm t) → HasType (.tm f) → HasType (.de (branch (lit true) t f) t)\n  | eFalse {G : Diagram} {A : Fam G} {t f : Sec A} :\n      HasType (.tm t) → HasType (.tm f) → HasType (.de (branch (lit false) t f) f)\n  | eQIota {G : Diagram} {A B : Fam G} (R : Pred (pairCtx A)) (f : Sec (arr A B))\n      (h : Ent topF (respect R f)) (a : Sec A) : HasType (.fm R) → HasType (.tm f) →\n      HasType (.pr topF (respect R f)) → HasType (.tm a) → HasType (.de (ap (liftQ R f h) (mkQ R a)) (ap f a))\n  | efRefl {G : Diagram} {P : Pred G} : HasType (.fm P) → HasType (.fe P P)\n  | efSym {G : Diagram} {P Q : Pred G} : HasType (.fe P Q) → HasType (.fe Q P)\n  | efTrans {G : Diagram} {P Q S : Pred G} : HasType (.fe P Q) → HasType (.fe Q S) → HasType (.fe P S)\n  | efAtom {G : Diagram} {s t : Sec (propF G)} : HasType (.de s t) → HasType (.fe (atom s) (atom t))\n  | efEq {G : Diagram} {A : Fam G} {s t u v : Sec A} :\n      HasType (.de s t) → HasType (.de u v) → HasType (.fe (eqF s u) (eqF t v))\n  | efAnd {G : Diagram} {P Q S T : Pred G} :\n      HasType (.fe P Q) → HasType (.fe S T) → HasType (.fe (andF P S) (andF Q T))\n  | efOr {G : Diagram} {P Q S T : Pred G} :\n      HasType (.fe P Q) → HasType (.fe S T) → HasType (.fe (orF P S) (orF Q T))\n  | efImp {G : Diagram} {P Q S T : Pred G} :\n      HasType (.fe P Q) → HasType (.fe S T) → HasType (.fe (impF P S) (impF Q T))\n  | efAll {G : Diagram} {A : Fam G} {P Q : Pred (extend A)} :\n      HasType (.ty A) → HasType (.fe P Q) → HasType (.fe (allF P) (allF Q))\n  | efEx {G : Diagram} {A : Fam G} {P Q : Pred (extend A)} :\n      HasType (.ty A) → HasType (.fe P Q) → HasType (.fe (exF P) (exF Q))\n  | efSub {G H : Diagram} (s : Mor H G) {P Q : Pred G} :\n      HasType (.sub s) → HasType (.fe P Q) → HasType (.fe (pullP P s) (pullP Q s))\n  | etRefl {G : Diagram} {A : Fam G} : HasType (.ty A) → HasType (.te A A)\n  | etSym {G : Diagram} {A B : Fam G} : HasType (.te A B) → HasType (.te B A)\n  | etTrans {G : Diagram} {A B C : Fam G} : HasType (.te A B) → HasType (.te B C) → HasType (.te A C)\n  | etArr {G : Diagram} {A B C D : Fam G} :\n      HasType (.te A B) → HasType (.te C D) → HasType (.te (arr A C) (arr B D))\n  | etQuot {G : Diagram} (A : Fam G) {R S : Pred (pairCtx A)} :\n      HasType (.ty A) → HasType (.fe R S) → HasType (.te (qF A R) (qF A S))\n  | etSub {G H : Diagram} (s : Mor H G) {A B : Fam G} :\n      HasType (.sub s) → HasType (.te A B) → HasType (.te (pull A s) (pull B s))\n\nabbrev DT (A : Fam G) := HasType (.ty A)\nabbrev Formula (P : Pred G) := HasType (.fm P)\n\ndef Natural (t : Sec A) : Prop := ∀ {u v : World} (k : Reach u v) (g : G.X u),\n  resF A k g (t.run u g) = t.run v (resD G k g)\n\ndef Valid : J → Prop\n  | .tm t => Natural t\n  | .pr U P => Ent U P\n  | .de s t => s = t\n  | .fe P Q => P = Q\n  | .te A B => A = B\n  | _ => True\n\nuniverse u v w z\n\nprivate theorem cong2 {S : Sort u} {T : Sort v} {V : Sort w} (f : S → T → V)\n    {a b : S} {c d : T} (h : a = b) (k : c = d) : f a c = f b d := by\n  cases h\n  cases k\n  rfl\n\nprivate theorem cong3 {S : Sort u} {T : Sort v} {V : Sort w} {W : Sort z} (f : S → T → V → W)\n    {a b : S} {c d : T} {e g : V} (h : a = b) (k : c = d) (l : e = g) : f a c e = f b d g := by\n  cases h\n  cases k\n  cases l\n  rfl\n\nprivate theorem entConv {U P Q : Pred G} (e : P = Q) (h : Ent U P) : Ent U Q := e ▸ h\n\ntheorem joint_sound {j : J} (d : HasType j) : Valid j :=\n  match d with\n  | .tBool => True.intro\n  | .tProp => True.intro\n  | .tArr _ _ => True.intro\n  | .tQuot _ _ => True.intro\n  | .tSub _ _ => True.intro\n  | .sId => True.intro\n  | .sComp _ _ => True.intro\n  | .sDrop _ => True.intro\n  | .sIns _ => True.intro\n  | .sMark _ _ => True.intro\n  | .vZero _ => secNat _\n  | .vSub _ _ => secNat _\n  | .vLit _ => secNat _\n  | .vBool _ _ _ => secNat _\n  | .vLam _ _ _ => secNat _\n  | .vAp _ _ => secNat _\n  | .vMk _ _ => secNat _\n  | .vMkAlong _ _ _ _ _ => secNat _\n  | .vLift _ _ _ _ => secNat _\n  | .vConv _ _ _ => secNat _\n  | .fTop => True.intro\n  | .fBot => True.intro\n  | .fSlot _ => True.intro\n  | .fAtom _ => True.intro\n  | .fEq _ _ => True.intro\n  | .fAnd _ _ => True.intro\n  | .fOr _ _ => True.intro\n  | .fImp _ _ => True.intro\n  | .fAll _ _ => True.intro\n  | .fEx _ _ => True.intro\n  | .fSub _ _ => True.intro\n  | .pHyp _ => fun _ _ h => h\n  | .pTop _ => fun _ _ _ => True.intro\n  | .pFalse d _ => fun w g h => False.elim (joint_sound d w g h)\n  | .pAnd d e => fun w g h => ⟨joint_sound d w g h, joint_sound e w g h⟩\n  | .pAndL d => fun w g h => (joint_sound d w g h).1\n  | .pAndR d => fun w g h => (joint_sound d w g h).2\n  | .pOrL d _ => fun w g h => Or.inl (joint_sound d w g h)\n  | .pOrR _ d => fun w g h => Or.inr (joint_sound d w g h)\n  | .pOrE d e f => fun w g h => Or.elim (joint_sound d w g h)\n      (fun p => joint_sound e w g ⟨h, p⟩) (fun q => joint_sound f w g ⟨h, q⟩)\n  | .pImpI d => fun w g h v k p => joint_sound d v (resD _ k g) ⟨predNat _ k g h, p⟩\n  | .pImpE d e => fun w g h => joint_sound d w g h w (.refl w) (joint_sound e w g h)\n  | .pAllI _ d => fun w g h v k a => joint_sound d v ⟨resD _ k g, a⟩ (predNat _ k g h)\n  | .pAllE t d _ => fun w g h => joint_sound d w g h w (.refl w) (t.run w g)\n  | .pExI _ t _ _ _ d => fun w g h => ⟨t.run w g, joint_sound d w g h⟩\n  | .pExE d e => fun w g h => Exists.elim (joint_sound d w g h)\n      (fun a ha => joint_sound e w ⟨g, a⟩ ⟨h, ha⟩)\n  | .pRefl _ => fun _ _ _ => rfl\n  | .pSub _ d => fun w g h => joint_sound d w _ h\n  | .pConv e d => entConv (joint_sound e) (joint_sound d)\n  | .pQSound _ _ => fun _ _ e => Quot.sound e\n  | .pQInd R _ _ _ d => qIndSem R (joint_sound d)\n  | .eRefl _ => rfl\n  | .eSym e => Eq.symm (joint_sound e)\n  | .eTrans e f => Eq.trans (joint_sound e) (joint_sound f)\n  | .eLam e => congrArg lam (joint_sound e)\n  | .eAp e f => cong2 ap (joint_sound e) (joint_sound f)\n  | .eSub s _ e => congrArg (fun t => subT t s) (joint_sound e)\n  | .eBool e f g => cong3 branch (joint_sound e) (joint_sound f) (joint_sound g)\n  | .eMk R _ e => congrArg (mkQ R) (joint_sound e)\n  | .eMkAlong s R _ _ e => congrArg (mkAlong s R) (joint_sound e)\n  | .eLift R h k _ e _ _ => liftCongSem R h k (joint_sound e)\n  | .eCast h _ e => congrArg (castSec h) (joint_sound e)\n  | .eBeta t a _ _ => betaSem t a\n  | .eTrue _ _ => secExt (fun _ _ => rfl)\n  | .eFalse _ _ => secExt (fun _ _ => rfl)\n  | .eQIota R f h a _ _ _ _ => liftIotaSem R f h a\n  | .efRefl _ => rfl\n  | .efSym e => Eq.symm (joint_sound e)\n  | .efTrans e f => Eq.trans (joint_sound e) (joint_sound f)\n  | .efAtom e => congrArg atom (joint_sound e)\n  | .efEq e f => cong2 eqF (joint_sound e) (joint_sound f)\n  | .efAnd e f => cong2 andF (joint_sound e) (joint_sound f)\n  | .efOr e f => cong2 orF (joint_sound e) (joint_sound f)\n  | .efImp e f => cong2 impF (joint_sound e) (joint_sound f)\n  | .efAll _ e => congrArg allF (joint_sound e)\n  | .efEx _ e => congrArg exF (joint_sound e)\n  | .efSub s _ e => congrArg (fun P => pullP P s) (joint_sound e)\n  | .etRefl _ => rfl\n  | .etSym e => Eq.symm (joint_sound e)\n  | .etTrans e f => Eq.trans (joint_sound e) (joint_sound f)\n  | .etArr e f => cong2 arr (joint_sound e) (joint_sound f)\n  | .etQuot A _ e => congrArg (qF A) (joint_sound e)\n  | .etSub s _ e => congrArg (fun A => pull A s) (joint_sound e)\ntermination_by structural d\n\ntheorem hasType_sound {j : J} (d : HasType j) : Valid j := joint_sound d\n\ninductive EqGoal where\n  | data {G : Diagram} {A : Fam G} (s t : Sec A)\n  | formula {G : Diagram} (P Q : Pred G)\n  | typeEq {G : Diagram} (A B : Fam G)\n  | proof {G : Diagram} {U P : Pred G} (s t : HasType (.pr U P))\n\ninductive DefEq : EqGoal → Prop where\n  | data {G : Diagram} {A : Fam G} {s t : Sec A} :\n      HasType (.tm s) → HasType (.tm t) → HasType (.de s t) → DefEq (.data s t)\n  | formula {G : Diagram} {P Q : Pred G} : HasType (.fe P Q) → DefEq (.formula P Q)\n  | typeEq {G : Diagram} {A B : Fam G} : HasType (.te A B) → DefEq (.typeEq A B)\n  | proofIrrel {G : Diagram} {U P : Pred G} (s t : HasType (.pr U P)) : DefEq (.proof s t)\n\ndef EqValid : EqGoal → Prop\n  | .data s t => s = t\n  | .formula P Q => P = Q\n  | .typeEq A B => A = B\n  | .proof s t => ∀ w g h, hasType_sound s w g h = hasType_sound t w g h\n\ntheorem defEq_sound {j : EqGoal} (d : DefEq j) : EqValid j :=\n  match d with\n  | .data _ _ e => hasType_sound e\n  | .formula e => hasType_sound e\n  | .typeEq e => hasType_sound e\n  | .proofIrrel _ _ => fun _ _ _ => rfl\n\n/- One proposition binder; the two relation arguments are Bool variables. -/\ndef emptyD : Diagram := ⟨fun _ => Unit, fun _ => (), fun _ => ()⟩\nabbrev PA := propF emptyD\nabbrev PG := extend PA\nabbrev BA := boolF PG\nabbrev BW := pull BA (drop BA)\n\ndef p0 : Pred PG := atom (vz PA)\n\ndef diacRel : Pred (pairCtx BA) :=\n  orF (eqF (subT (vz BA) (fstM BA)) (vz BW))\n    (pullP (pullP p0 (drop BA)) (fstM BA))\n\ndef baTy : DT BA := .tBool\ndef bwTy : DT BW := .tSub baTy (.sDrop baTy)\ndef p0Form : Formula p0 := .fAtom (.vZero (.tProp (G := emptyD)))\n\ndef diacRelForm : Formula diacRel :=\n  .fOr (.fEq (.vSub (.vZero baTy) (.sDrop bwTy)) (.vZero bwTy))\n       (.fSub (.fSub p0Form (.sDrop baTy)) (.sDrop bwTy))\n\nabbrev QA := qF BA diacRel\nabbrev SB := pull BA (drop QA)\n\ndef qaTy : DT QA := .tQuot baTy diacRelForm\ndef sbTy : DT SB := .tSub baTy (.sDrop qaTy)\n\ndef surjBase : Mor (extend SB) PG := comp (drop QA) (drop SB)\n\ndef surjEq : Pred (extend SB) :=\n  eqF (mkAlong surjBase diacRel (vz SB)) (subT (vz QA) (drop SB))\n\ndef surjEqForm : Formula surjEq :=\n  .fEq (.vMkAlong surjBase diacRel (.sComp (.sDrop qaTy) (.sDrop sbTy)) diacRelForm (.vZero sbTy))\n       (.vSub (.vZero qaTy) (.sDrop sbTy))\n\ndef surjLocal : Pred (extend QA) := exF surjEq\n\ndef DiacSurj : Pred emptyD := allF (allF surjLocal)\n\nprivate def markProof : HasType (.sub (mark diacRel)) := .sMark baTy diacRelForm\nprivate def witnessB : Sec (pull SB (mark diacRel)) := vz BA\n\nprivate def onMk : HasType (.pr topF (pullP surjLocal (mark diacRel))) :=\n  .pExI (P := surjEq) (mark diacRel) witnessB markProof (.vZero baTy) surjEqForm\n    (.pRefl (.vSub (.vZero qaTy) markProof))\n\ndef diaconescu_surj_derivable : HasType (.pr topF DiacSurj) :=\n  .pAllI (A := PA) .tProp\n    (.pQInd diacRel (P := surjLocal) baTy diacRelForm (.fEx sbTy surjEqForm) onMk)\n\ndef EM : Pred emptyD := allF (orF p0 (notF p0))\ndef WLEM : Pred emptyD := allF (orF (notF p0) (notF (notF p0)))\n\ndef boolTrue : Pred (extend BA) := eqF (vz BA) (lit true)\ndef boolP : Pred (extend BA) := pullP p0 (drop BA)\ndef BoolComp : Pred emptyD := allF (exF (andF (impF boolTrue boolP) (impF boolP boolTrue)))\n\ndef splitOpen : Open :=\n  ⟨fun w => match w with | .root => False | .left => True | .right => False,\n    fun h => False.elim h, fun h => h⟩\n\ntheorem no_EM (d : HasType (.pr topF EM)) : False := by\n  have h := hasType_sound d .root () True.intro .root (.refl .root) splitOpen\n  exact Or.elim h (fun p => p) (fun n => n .left .goL True.intro)\n\ntheorem no_WLEM (d : HasType (.pr topF WLEM)) : False := by\n  have h := hasType_sound d .root () True.intro .root (.refl .root) splitOpen\n  refine Or.elim h (fun n => n .left .goL True.intro) ?_\n  intro nn\n  apply nn .right .goR\n  intro v k p\n  cases k\n  exact p\n\ntheorem no_BoolComp (d : HasType (.pr topF BoolComp)) : False := by\n  have h := hasType_sound d .root () True.intro .root (.refl .root) splitOpen\n  cases h with\n  | intro b hb =>\n    cases b with\n    | false =>\n      have e : false = true := hb.2 .left .goL True.intro\n      cases e\n    | true => exact hb.1 .root (.refl .root) rfl\n\nprivate theorem diacSeparates (w : World) (g : PG.X w) (h : p0.run w g → False) :\n    Quot.mk (qRel diacRel w g) false ≠ Quot.mk (qRel diacRel w g) true := by\n  let f : Quot (qRel diacRel w g) → Bool := Quot.lift (fun b => b)\n    (fun _ _ e => Or.elim e (fun p => p) (fun p => False.elim (h p)))\n  intro e\n  have bad : false = true := congrArg f e\n  cases bad\n\ntheorem split_collapses_left :\n    Quot.mk (qRel diacRel .left ⟨(), splitOpen.truth .left⟩) false =\n    Quot.mk (qRel diacRel .left ⟨(), splitOpen.truth .left⟩) true :=\n  Quot.sound (Or.inr True.intro)\n\ntheorem split_separates_root :\n    Quot.mk (qRel diacRel .root ⟨(), splitOpen⟩) false ≠\n    Quot.mk (qRel diacRel .root ⟨(), splitOpen⟩) true :=\n  diacSeparates .root ⟨(), splitOpen⟩ (fun h => h)\n\ntheorem split_separates_right :\n    Quot.mk (qRel diacRel .right ⟨(), splitOpen.truth .right⟩) false ≠\n    Quot.mk (qRel diacRel .right ⟨(), splitOpen.truth .right⟩) true :=\n  diacSeparates .right ⟨(), splitOpen.truth .right⟩ (fun h => h)\n\nend ForkPacket\n\n#print axioms ForkPacket.joint_sound\n#print axioms ForkPacket.hasType_sound\n#print axioms ForkPacket.defEq_sound\n#print axioms ForkPacket.diaconescu_surj_derivable\n#print axioms ForkPacket.split_collapses_left\n#print axioms ForkPacket.split_separates_root\n#print axioms ForkPacket.split_separates_right\n#print axioms ForkPacket.no_EM\n#print axioms ForkPacket.no_WLEM\n#print axioms ForkPacket.no_BoolComp\n",
      "expected_theorems": [
        "ForkPacket.joint_sound",
        "ForkPacket.hasType_sound",
        "ForkPacket.defEq_sound",
        "ForkPacket.diaconescu_surj_derivable (Type-valued definition)",
        "ForkPacket.split_collapses_left",
        "ForkPacket.split_separates_root",
        "ForkPacket.split_separates_right",
        "ForkPacket.no_EM",
        "ForkPacket.no_WLEM",
        "ForkPacket.no_BoolComp"
      ],
      "candidate_antibodies_mined": [
        "Interpret root-world arrows as triples of functions with two commutation laws, not as root functions alone.",
        "Keep the quotient-lift semantic compatibility witness subordinate to a derivation of the object respect formula; the witness is not a typing rule by itself.",
        "For quotient transition naturality, use the native quotient induction motive at a fixed root environment, then check each branch on a constructor.",
        "Keep casts for general reindexing separate from computation rules; projection reindexing has reflexive transition equalities."
      ],
      "self_grade": {
        "evidence_level": "F1",
        "narrowest_defensible_claim": "A standalone candidate for the stated model-indexed fragment. The host compiler and axiom audit have not been run here.",
        "weakest_step": "Unverified Lean elaboration of the dependent indices in the joint recursion and of the judgment conversions in the surjectivity derivation.",
        "seed_allows_refutation": true
      },
      "best_three_next_moves": [
        "Compile the extracted file with Lean 4.33.1 using only Init.",
        "Check every terminal axiom report against the allowed set of propext and Quot.sound.",
        "If elaboration fails, inspect the first diagnostic before changing a rule; prioritize explicit dependent indices in the surjectivity and joint soundness branches."
      ]
    },
    "raw_output": "{\n  \"derived_under_policy\": \"SPK-001\",\n  \"authority_effect\": \"None\",\n  \"prompt_family_id\": \"OWE200_SEED_02_DIACONESCU_FORK_SOUNDNESS\",\n  \"generation_id\": 1,\n  \"status\": \"DERIVED\",\n  \"operators_used\": [\n    \"Op_world_indexed_diagram\",\n    \"Op_metatheory_quot_lift\",\n    \"Op_diaconescu_positive_control\"\n  ],\n  \"fragment_covered\": [\n    \"Model-indexed rule trees with displayed data types, context extension and substitution, Bool, internal arrows, proposition variables, and intuitionistic predicate logic.\",\n    \"Quot A R for any relation formula derivable in the two-variable extension of the ambient context, including relations on quotient types and relations using ambient proposition and data variables.\",\n    \"Typed conversion, congruence, arrow beta, Bool iota, quotient-lift iota, propositional proof irrelevance, and proposition-valued quotient induction.\",\n    \"Internal quantification over propositions, Diaconescu quotient surjectivity, and fork countermodels to EM, WLEM, and BoolComp, where BoolComp is Boolean representation of every proposition by an iff.\"\n  ],\n  \"first_omitted_judgment\": \"Conversion of Quot A R along a change of base type A with transport of the dependent relation R. Quotient congruence here changes R at fixed A. There is no raw-syntax elaborator, general dependent function type, or data-valued dependent quotient eliminator.\",\n  \"lean_code\": \"import Init\\n\\n/- Model-indexed rule trees. Semantic indices supply the operations of the\\n   fork model; the constructors of HasType specify the permitted derivations. -/\\nnamespace ForkPacket\\n\\ninductive World where\\n  | root | left | right\\n\\ninductive Reach : World → World → Type where\\n  | refl (w : World) : Reach w w\\n  | goL : Reach .root .left\\n  | goR : Reach .root .right\\n\\nstructure Diagram where\\n  X : World → Type\\n  l : X .root → X .left\\n  r : X .root → X .right\\n\\nvariable {G H K : Diagram}\\n\\ndef resD (G : Diagram) {u v : World} (k : Reach u v) : G.X u → G.X v :=\\n  match k with\\n  | .refl _ => fun x => x\\n  | .goL => G.l\\n  | .goR => G.r\\n\\nstructure Mor (H G : Diagram) where\\n  run : (w : World) → H.X w → G.X w\\n  nl : ∀ g, G.l (run .root g) = run .left (H.l g)\\n  nr : ∀ g, G.r (run .root g) = run .right (H.r g)\\n\\ndef ident (G : Diagram) : Mor G G := ⟨fun _ g => g, fun _ => rfl, fun _ => rfl⟩\\n\\ndef comp (s : Mor H G) (t : Mor K H) : Mor K G where\\n  run w g := s.run w (t.run w g)\\n  nl g := (s.nl _).trans (congrArg (s.run .left) (t.nl g))\\n  nr g := (s.nr _).trans (congrArg (s.run .right) (t.nr g))\\n\\nstructure Fam (G : Diagram) where\\n  X : (w : World) → G.X w → Type\\n  l : (g : G.X .root) → X .root g → X .left (G.l g)\\n  r : (g : G.X .root) → X .root g → X .right (G.r g)\\n\\nvariable {A B : Fam G}\\n\\ndef fiber (A : Fam G) (g : G.X .root) : Diagram where\\n  X w := match w with\\n    | .root => A.X .root g\\n    | .left => A.X .left (G.l g)\\n    | .right => A.X .right (G.r g)\\n  l := A.l g\\n  r := A.r g\\n\\ndef resF (A : Fam G) {u v : World} (k : Reach u v) :\\n    (g : G.X u) → A.X u g → A.X v (resD G k g) :=\\n  match k with\\n  | .refl _ => fun _ x => x\\n  | .goL => A.l\\n  | .goR => A.r\\n\\nstructure Sec {G : Diagram} (A : Fam G) where\\n  run : (w : World) → (g : G.X w) → A.X w g\\n  nl : ∀ g, A.l g (run .root g) = run .left (G.l g)\\n  nr : ∀ g, A.r g (run .root g) = run .right (G.r g)\\n\\ntheorem secNat (t : Sec A) {u v : World} (k : Reach u v) (g : G.X u) :\\n    resF A k g (t.run u g) = t.run v (resD G k g) := by\\n  cases k with\\n  | refl => rfl\\n  | goL => exact t.nl g\\n  | goR => exact t.nr g\\n\\ntheorem secExt {s t : Sec A} (e : ∀ w g, s.run w g = t.run w g) : s = t := by\\n  cases s with\\n  | mk f fl fr =>\\n    cases t with\\n    | mk g gl gr =>\\n      have h : f = g := funext (fun w => funext (fun a => e w a))\\n      cases h\\n      rfl\\n\\ndef extend (A : Fam G) : Diagram where\\n  X w := Sigma (A.X w)\\n  l z := ⟨G.l z.1, A.l z.1 z.2⟩\\n  r z := ⟨G.r z.1, A.r z.1 z.2⟩\\n\\ndef drop (A : Fam G) : Mor (extend A) G :=\\n  ⟨fun _ z => z.1, fun _ => rfl, fun _ => rfl⟩\\n\\ndef pull (A : Fam G) (s : Mor H G) : Fam H where\\n  X w g := A.X w (s.run w g)\\n  l g x := cast (congrArg (A.X .left) (s.nl g)) (A.l (s.run .root g) x)\\n  r g x := cast (congrArg (A.X .right) (s.nr g)) (A.r (s.run .root g) x)\\n\\nprivate theorem moveVal {I : Type} {F : I → Type} (f : (i : I) → F i)\\n    {i j : I} (h : i = j) : cast (congrArg F h) (f i) = f j := by\\n  cases h\\n  rfl\\n\\ndef subT (t : Sec A) (s : Mor H G) : Sec (pull A s) where\\n  run w g := t.run w (s.run w g)\\n  nl g := (congrArg (cast (congrArg (A.X .left) (s.nl g))) (t.nl (s.run .root g))).trans\\n    (moveVal (t.run .left) (s.nl g))\\n  nr g := (congrArg (cast (congrArg (A.X .right) (s.nr g))) (t.nr (s.run .root g))).trans\\n    (moveVal (t.run .right) (s.nr g))\\n\\ndef vz (A : Fam G) : Sec (pull A (drop A)) :=\\n  ⟨fun _ z => z.2, fun _ => rfl, fun _ => rfl⟩\\n\\nprivate theorem sigmaPath {I : Type} {F : I → Type} {i j : I}\\n    {a : F i} {b : F j} (h : i = j) (e : cast (congrArg F h) a = b) :\\n    (Sigma.mk i a : Sigma F) = Sigma.mk j b := by\\n  cases h\\n  cases e\\n  rfl\\n\\ndef snoc (s : Mor H G) (t : Sec (pull A s)) : Mor H (extend A) where\\n  run w g := ⟨s.run w g, t.run w g⟩\\n  nl g := sigmaPath (F := A.X .left) (s.nl g) (t.nl g)\\n  nr g := sigmaPath (F := A.X .right) (s.nr g) (t.nr g)\\n\\ndef ins (t : Sec A) : Mor G (extend A) where\\n  run w g := ⟨g, t.run w g⟩\\n  nl g := congrArg (fun a => (⟨G.l g, a⟩ : (extend A).X .left)) (t.nl g)\\n  nr g := congrArg (fun a => (⟨G.r g, a⟩ : (extend A).X .right)) (t.nr g)\\n\\nstructure Pred (G : Diagram) where\\n  run : (w : World) → G.X w → Prop\\n  nl : ∀ g, run .root g → run .left (G.l g)\\n  nr : ∀ g, run .root g → run .right (G.r g)\\n\\ntheorem predNat (P : Pred G) {u v : World} (k : Reach u v) (g : G.X u)\\n    (h : P.run u g) : P.run v (resD G k g) := by\\n  cases k with\\n  | refl => exact h\\n  | goL => exact P.nl g h\\n  | goR => exact P.nr g h\\n\\ndef pullP (P : Pred G) (s : Mor H G) : Pred H where\\n  run w g := P.run w (s.run w g)\\n  nl g h := cast (congrArg (P.run .left) (s.nl g)) (P.nl _ h)\\n  nr g h := cast (congrArg (P.run .right) (s.nr g)) (P.nr _ h)\\n\\ndef topF : Pred G := ⟨fun _ _ => True, fun _ h => h, fun _ h => h⟩\\ndef botF : Pred G := ⟨fun _ _ => False, fun _ h => h, fun _ h => h⟩\\n\\ndef andF (P Q : Pred G) : Pred G where\\n  run w g := P.run w g ∧ Q.run w g\\n  nl g h := ⟨P.nl g h.1, Q.nl g h.2⟩\\n  nr g h := ⟨P.nr g h.1, Q.nr g h.2⟩\\n\\ndef orF (P Q : Pred G) : Pred G where\\n  run w g := P.run w g ∨ Q.run w g\\n  nl g h := Or.elim h (fun p => Or.inl (P.nl g p)) (fun q => Or.inr (Q.nl g q))\\n  nr g h := Or.elim h (fun p => Or.inl (P.nr g p)) (fun q => Or.inr (Q.nr g q))\\n\\ndef impF (P Q : Pred G) : Pred G where\\n  run w g := ∀ v (k : Reach w v), P.run v (resD G k g) → Q.run v (resD G k g)\\n  nl g h := by\\n    intro v k\\n    cases k\\n    exact h .left .goL\\n  nr g h := by\\n    intro v k\\n    cases k\\n    exact h .right .goR\\n\\ndef notF (P : Pred G) : Pred G := impF P botF\\n\\ndef allF (P : Pred (extend A)) : Pred G where\\n  run w g := ∀ v (k : Reach w v) (a : A.X v (resD G k g)), P.run v ⟨resD G k g, a⟩\\n  nl g h := by\\n    intro v k\\n    cases k\\n    exact h .left .goL\\n  nr g h := by\\n    intro v k\\n    cases k\\n    exact h .right .goR\\n\\ndef exF (P : Pred (extend A)) : Pred G where\\n  run w g := ∃ a : A.X w g, P.run w ⟨g, a⟩\\n  nl g h := by\\n    cases h with\\n    | intro a ha => exact ⟨A.l g a, P.nl ⟨g, a⟩ ha⟩\\n  nr g h := by\\n    cases h with\\n    | intro a ha => exact ⟨A.r g a, P.nr ⟨g, a⟩ ha⟩\\n\\ndef eqF (s t : Sec A) : Pred G where\\n  run w g := s.run w g = t.run w g\\n  nl g e := (s.nl g).symm.trans ((congrArg (A.l g) e).trans (t.nl g))\\n  nr g e := (s.nr g).symm.trans ((congrArg (A.r g) e).trans (t.nr g))\\n\\ndef Ent (P Q : Pred G) : Prop := ∀ w g, P.run w g → Q.run w g\\n\\nstructure Open where\\n  truth : World → Prop\\n  l : truth .root → truth .left\\n  r : truth .root → truth .right\\n\\ndef PX : World → Type\\n  | .root => Open\\n  | .left => Prop\\n  | .right => Prop\\n\\ndef holds : (w : World) → PX w → Prop\\n  | .root, p => p.truth .root\\n  | .left, p => p\\n  | .right, p => p\\n\\ndef propF (G : Diagram) : Fam G :=\\n  ⟨fun w _ => PX w, fun _ p => p.truth .left, fun _ p => p.truth .right⟩\\n\\ndef atom (t : Sec (propF G)) : Pred G where\\n  run w g := holds w (t.run w g)\\n  nl g h := cast (t.nl g) ((t.run .root g).l h)\\n  nr g h := cast (t.nr g) ((t.run .root g).r h)\\n\\nabbrev PE := Nat → Open\\n\\ndef pEnv : Diagram :=\\n  ⟨fun w => Nat → PX w, fun p i => (p i).truth .left, fun p i => (p i).truth .right⟩\\n\\ndef slot (i : Nat) : Sec (propF pEnv) :=\\n  ⟨fun _ p => p i, fun _ => rfl, fun _ => rfl⟩\\n\\ndef pv (i : Nat) : Pred pEnv := atom (slot i)\\n\\ndef boolF (G : Diagram) : Fam G := ⟨fun _ _ => Bool, fun _ b => b, fun _ b => b⟩\\n\\ndef lit (b : Bool) : Sec (boolF G) := ⟨fun _ _ => b, fun _ => rfl, fun _ => rfl⟩\\n\\nprivate def pick {T : Type} (b : Bool) (t f : T) : T :=\\n  match b with\\n  | true => t\\n  | false => f\\n\\ndef branch (c : Sec (boolF G)) (t f : Sec A) : Sec A where\\n  run w g := pick (c.run w g) (t.run w g) (f.run w g)\\n  nl g := by\\n    change A.l g (pick (c.run .root g) (t.run .root g) (f.run .root g)) =\\n      pick (c.run .left (G.l g)) (t.run .left (G.l g)) (f.run .left (G.l g))\\n    have ec : c.run .root g = c.run .left (G.l g) := c.nl g\\n    rw [← ec]\\n    cases c.run .root g\\n    · exact f.nl g\\n    · exact t.nl g\\n  nr g := by\\n    change A.r g (pick (c.run .root g) (t.run .root g) (f.run .root g)) =\\n      pick (c.run .right (G.r g)) (t.run .right (G.r g)) (f.run .right (G.r g))\\n    have ec : c.run .root g = c.run .right (G.r g) := c.nr g\\n    rw [← ec]\\n    cases c.run .root g\\n    · exact f.nr g\\n    · exact t.nr g\\n\\nstructure RootFn {G : Diagram} (A B : Fam G) (g : G.X .root) where\\n  fr : A.X .root g → B.X .root g\\n  fl : A.X .left (G.l g) → B.X .left (G.l g)\\n  fg : A.X .right (G.r g) → B.X .right (G.r g)\\n  nl : ∀ x, B.l g (fr x) = fl (A.l g x)\\n  nr : ∀ x, B.r g (fr x) = fg (A.r g x)\\n\\ndef arr (A B : Fam G) : Fam G where\\n  X w := match w with\\n    | .root => RootFn A B\\n    | .left => fun g => A.X .left g → B.X .left g\\n    | .right => fun g => A.X .right g → B.X .right g\\n  l _ f := f.fl\\n  r _ f := f.fg\\n\\ndef ev (A B : Fam G) : (w : World) → (g : G.X w) → (arr A B).X w g → A.X w g → B.X w g\\n  | .root, _, f, a => f.fr a\\n  | .left, _, f, a => f a\\n  | .right, _, f, a => f a\\n\\nprivate def lamRun (A B : Fam G) (t : Sec (pull B (drop A))) :\\n    (w : World) → (g : G.X w) → (arr A B).X w g\\n  | .root, g => ⟨fun a => t.run .root ⟨g, a⟩,\\n      fun a => t.run .left ⟨G.l g, a⟩, fun a => t.run .right ⟨G.r g, a⟩,\\n      fun a => t.nl ⟨g, a⟩, fun a => t.nr ⟨g, a⟩⟩\\n  | .left, g => fun a => t.run .left ⟨g, a⟩\\n  | .right, g => fun a => t.run .right ⟨g, a⟩\\n\\ndef lam (t : Sec (pull B (drop A))) : Sec (arr A B) :=\\n  ⟨lamRun A B t, fun _ => rfl, fun _ => rfl⟩\\n\\ndef ap (f : Sec (arr A B)) (a : Sec A) : Sec B where\\n  run w g := ev A B w g (f.run w g) (a.run w g)\\n  nl g := ((f.run .root g).nl _).trans\\n    ((congrFun (f.nl g) (A.l g (a.run .root g))).trans\\n      (congrArg (f.run .left (G.l g)) (a.nl g)))\\n  nr g := ((f.run .root g).nr _).trans\\n    ((congrFun (f.nr g) (A.r g (a.run .root g))).trans\\n      (congrArg (f.run .right (G.r g)) (a.nr g)))\\n\\ndef body (f : Sec (arr A B)) : Sec (pull B (drop A)) where\\n  run w z := ev A B w z.1 (f.run w z.1) z.2\\n  nl z := ((f.run .root z.1).nl z.2).trans (congrFun (f.nl z.1) (A.l z.1 z.2))\\n  nr z := ((f.run .root z.1).nr z.2).trans (congrFun (f.nr z.1) (A.r z.1 z.2))\\n\\nabbrev pairCtx (A : Fam G) := extend (pull A (drop A))\\nabbrev fstM (A : Fam G) : Mor (pairCtx A) (extend A) := drop (pull A (drop A))\\n\\ndef sndM (A : Fam G) : Mor (pairCtx A) (extend A) :=\\n  ⟨fun _ z => ⟨z.1.1, z.2⟩, fun _ => rfl, fun _ => rfl⟩\\n\\ndef baseM (A : Fam G) : Mor (pairCtx A) G := comp (drop A) (fstM A)\\n\\ndef qRel (R : Pred (pairCtx A)) (w : World) (g : G.X w) (x y : A.X w g) : Prop :=\\n  R.run w ⟨⟨g, x⟩, y⟩\\n\\ndef qF (A : Fam G) (R : Pred (pairCtx A)) : Fam G where\\n  X w g := Quot (qRel R w g)\\n  l g := Quot.lift (fun a => Quot.mk (qRel R .left (G.l g)) (A.l g a))\\n    (fun a b h => Quot.sound (R.nl ⟨⟨g, a⟩, b⟩ h))\\n  r g := Quot.lift (fun a => Quot.mk (qRel R .right (G.r g)) (A.r g a))\\n    (fun a b h => Quot.sound (R.nr ⟨⟨g, a⟩, b⟩ h))\\n\\ndef mkQ (R : Pred (pairCtx A)) (t : Sec A) : Sec (qF A R) where\\n  run w g := Quot.mk (qRel R w g) (t.run w g)\\n  nl g := congrArg (Quot.mk (qRel R .left (G.l g))) (t.nl g)\\n  nr g := congrArg (Quot.mk (qRel R .right (G.r g))) (t.nr g)\\n\\nprivate theorem moveMk (R : Pred (pairCtx A)) {w : World} {g g' : G.X w}\\n    (e : g = g') (a : A.X w g) :\\n    cast (congrArg ((qF A R).X w) e) (Quot.mk (qRel R w g) a) =\\n    Quot.mk (qRel R w g') (cast (congrArg (A.X w) e) a) := by\\n  cases e\\n  rfl\\n\\ndef mkAlong (s : Mor H G) (R : Pred (pairCtx A)) (t : Sec (pull A s)) :\\n    Sec (pull (qF A R) s) where\\n  run w g := Quot.mk (qRel R w (s.run w g)) (t.run w g)\\n  nl g := (moveMk R (s.nl g) (A.l (s.run .root g) (t.run .root g))).trans\\n    (congrArg (Quot.mk (qRel R .left (s.run .left (H.l g)))) (t.nl g))\\n  nr g := (moveMk R (s.nr g) (A.r (s.run .root g) (t.run .root g))).trans\\n    (congrArg (Quot.mk (qRel R .right (s.run .right (H.r g)))) (t.nr g))\\n\\ndef mark (R : Pred (pairCtx A)) : Mor (extend A) (extend (qF A R)) where\\n  run w z := ⟨z.1, Quot.mk (qRel R w z.1) z.2⟩\\n  nl _ := rfl\\n  nr _ := rfl\\n\\ndef mark1 (R : Pred (pairCtx A)) : Sec (pull (qF A R) (baseM A)) :=\\n  ⟨fun w z => Quot.mk (qRel R w z.1.1) z.1.2, fun _ => rfl, fun _ => rfl⟩\\n\\ndef mark2 (R : Pred (pairCtx A)) : Sec (pull (qF A R) (baseM A)) :=\\n  ⟨fun w z => Quot.mk (qRel R w z.1.1) z.2, fun _ => rfl, fun _ => rfl⟩\\n\\ndef respect (R : Pred (pairCtx A)) (f : Sec (arr A B)) : Pred (pairCtx A) :=\\n  impF R (eqF (A := pull B (baseM A)) (subT (body f) (fstM A)) (subT (body f) (sndM A)))\\n\\ndef RespectsAt (R : Pred (pairCtx A)) (t : Sec (pull B (drop A))) : Prop :=\\n  ∀ w (g : G.X w) (x y : A.X w g), qRel R w g x y → t.run w ⟨g, x⟩ = t.run w ⟨g, y⟩\\n\\nprivate def qRun (R : Pred (pairCtx A)) (t : Sec (pull B (drop A))) (h : RespectsAt R t)\\n    (w : World) (z : (extend (qF A R)).X w) : B.X w z.1 :=\\n  Quot.lift (fun a => t.run w ⟨z.1, a⟩) (h w z.1) z.2\\n\\ndef qRec (R : Pred (pairCtx A)) (t : Sec (pull B (drop A))) (h : RespectsAt R t) :\\n    Sec (pull B (drop (qF A R))) where\\n  run := qRun R t h\\n  nl z := by\\n    cases z with\\n    | mk g q =>\\n      exact @Quot.ind _ (qRel R .root g)\\n        (fun z' => B.l g (qRun R t h .root ⟨g, z'⟩) =\\n          qRun R t h .left ⟨G.l g, (qF A R).l g z'⟩)\\n        (fun a => t.nl ⟨g, a⟩) q\\n  nr z := by\\n    cases z with\\n    | mk g q =>\\n      exact @Quot.ind _ (qRel R .root g)\\n        (fun z' => B.r g (qRun R t h .root ⟨g, z'⟩) =\\n          qRun R t h .right ⟨G.r g, (qF A R).r g z'⟩)\\n        (fun a => t.nr ⟨g, a⟩) q\\n\\ndef liftQ (R : Pred (pairCtx A)) (f : Sec (arr A B)) (h : Ent topF (respect R f)) :\\n    Sec (arr (qF A R) B) :=\\n  lam (qRec R (body f) (fun w g x y e => h w ⟨⟨g, x⟩, y⟩ True.intro w (.refl w) e))\\n\\nprivate theorem betaSem (t : Sec (pull B (drop A))) (a : Sec A) :\\n    ap (lam t) a = subT t (ins a) := by\\n  apply secExt\\n  intro w\\n  cases w <;> intro g <;> rfl\\n\\nprivate theorem liftIotaSem (R : Pred (pairCtx A)) (f : Sec (arr A B))\\n    (h : Ent topF (respect R f)) (a : Sec A) : ap (liftQ R f h) (mkQ R a) = ap f a := by\\n  apply secExt\\n  intro w\\n  cases w <;> intro g <;> rfl\\n\\nprivate theorem liftCongSem (R : Pred (pairCtx A)) {f g : Sec (arr A B)}\\n    (h : Ent topF (respect R f)) (k : Ent topF (respect R g)) (e : f = g) :\\n    liftQ R f h = liftQ R g k := by\\n  cases e\\n  rfl\\n\\nprivate theorem qIndSem (R : Pred (pairCtx A)) {U : Pred G} {P : Pred (extend (qF A R))}\\n    (d : Ent (pullP U (drop A)) (pullP P (mark R))) : Ent U (allF P) := by\\n  intro w g h v k q\\n  exact @Quot.ind _ (qRel R v (resD G k g))\\n    (fun z => P.run v ⟨resD G k g, z⟩)\\n    (fun a => d v ⟨resD G k g, a⟩ (predNat U k g h)) q\\n\\ndef castSec (e : A = B) (t : Sec A) : Sec B := e ▸ t\\n\\ninductive J where\\n  | ty {G : Diagram} (A : Fam G)\\n  | tm {G : Diagram} {A : Fam G} (t : Sec A)\\n  | sub {G H : Diagram} (s : Mor H G)\\n  | fm {G : Diagram} (P : Pred G)\\n  | pr {G : Diagram} (U P : Pred G)\\n  | de {G : Diagram} {A : Fam G} (s t : Sec A)\\n  | fe {G : Diagram} (P Q : Pred G)\\n  | te {G : Diagram} (A B : Fam G)\\n\\ninductive HasType : J → Type 1 where\\n  | tBool {G : Diagram} : HasType (.ty (boolF G))\\n  | tProp {G : Diagram} : HasType (.ty (propF G))\\n  | tArr {G : Diagram} {A B : Fam G} :\\n      HasType (.ty A) → HasType (.ty B) → HasType (.ty (arr A B))\\n  | tQuot {G : Diagram} {A : Fam G} {R : Pred (pairCtx A)} :\\n      HasType (.ty A) → HasType (.fm R) → HasType (.ty (qF A R))\\n  | tSub {G H : Diagram} {A : Fam G} {s : Mor H G} :\\n      HasType (.ty A) → HasType (.sub s) → HasType (.ty (pull A s))\\n  | sId {G : Diagram} : HasType (.sub (ident G))\\n  | sComp {G H K : Diagram} {s : Mor H G} {t : Mor K H} :\\n      HasType (.sub s) → HasType (.sub t) → HasType (.sub (comp s t))\\n  | sDrop {G : Diagram} {A : Fam G} : HasType (.ty A) → HasType (.sub (drop A))\\n  | sIns {G : Diagram} {A : Fam G} {t : Sec A} : HasType (.tm t) → HasType (.sub (ins t))\\n  | sMark {G : Diagram} {A : Fam G} {R : Pred (pairCtx A)} :\\n      HasType (.ty A) → HasType (.fm R) → HasType (.sub (mark R))\\n  | vZero {G : Diagram} {A : Fam G} : HasType (.ty A) → HasType (.tm (vz A))\\n  | vSub {G H : Diagram} {A : Fam G} {t : Sec A} {s : Mor H G} :\\n      HasType (.tm t) → HasType (.sub s) → HasType (.tm (subT t s))\\n  | vLit {G : Diagram} (b : Bool) : HasType (.tm (lit (G := G) b))\\n  | vBool {G : Diagram} {A : Fam G} {c : Sec (boolF G)} {t f : Sec A} :\\n      HasType (.tm c) → HasType (.tm t) → HasType (.tm f) → HasType (.tm (branch c t f))\\n  | vLam {G : Diagram} {A B : Fam G} {t : Sec (pull B (drop A))} :\\n      HasType (.ty A) → HasType (.ty B) → HasType (.tm t) → HasType (.tm (lam t))\\n  | vAp {G : Diagram} {A B : Fam G} {f : Sec (arr A B)} {t : Sec A} :\\n      HasType (.tm f) → HasType (.tm t) → HasType (.tm (ap f t))\\n  | vMk {G : Diagram} {A : Fam G} {R : Pred (pairCtx A)} {t : Sec A} :\\n      HasType (.fm R) → HasType (.tm t) → HasType (.tm (mkQ R t))\\n  | vMkAlong {G H : Diagram} {A : Fam G} (s : Mor H G) (R : Pred (pairCtx A))\\n      {t : Sec (pull A s)} :\\n      HasType (.sub s) → HasType (.fm R) → HasType (.tm t) → HasType (.tm (mkAlong s R t))\\n  | vLift {G : Diagram} {A B : Fam G} {R : Pred (pairCtx A)} {f : Sec (arr A B)}\\n      (h : Ent topF (respect R f)) : HasType (.fm R) → HasType (.tm f) →\\n      HasType (.pr topF (respect R f)) → HasType (.tm (liftQ R f h))\\n  | vConv {G : Diagram} {A B : Fam G} {t : Sec A} (h : A = B) :\\n      HasType (.te A B) → HasType (.tm t) → HasType (.tm (castSec h t))\\n  | fTop {G : Diagram} : HasType (.fm (topF (G := G)))\\n  | fBot {G : Diagram} : HasType (.fm (botF (G := G)))\\n  | fSlot (i : Nat) : HasType (.fm (pv i))\\n  | fAtom {G : Diagram} {t : Sec (propF G)} : HasType (.tm t) → HasType (.fm (atom t))\\n  | fEq {G : Diagram} {A : Fam G} {s t : Sec A} :\\n      HasType (.tm s) → HasType (.tm t) → HasType (.fm (eqF s t))\\n  | fAnd {G : Diagram} {P Q : Pred G} : HasType (.fm P) → HasType (.fm Q) → HasType (.fm (andF P Q))\\n  | fOr {G : Diagram} {P Q : Pred G} : HasType (.fm P) → HasType (.fm Q) → HasType (.fm (orF P Q))\\n  | fImp {G : Diagram} {P Q : Pred G} : HasType (.fm P) → HasType (.fm Q) → HasType (.fm (impF P Q))\\n  | fAll {G : Diagram} {A : Fam G} {P : Pred (extend A)} :\\n      HasType (.ty A) → HasType (.fm P) → HasType (.fm (allF P))\\n  | fEx {G : Diagram} {A : Fam G} {P : Pred (extend A)} :\\n      HasType (.ty A) → HasType (.fm P) → HasType (.fm (exF P))\\n  | fSub {G H : Diagram} {P : Pred G} {s : Mor H G} :\\n      HasType (.fm P) → HasType (.sub s) → HasType (.fm (pullP P s))\\n  | pHyp {G : Diagram} {P : Pred G} : HasType (.fm P) → HasType (.pr P P)\\n  | pTop {G : Diagram} {U : Pred G} : HasType (.fm U) → HasType (.pr U topF)\\n  | pFalse {G : Diagram} {U P : Pred G} : HasType (.pr U botF) → HasType (.fm P) → HasType (.pr U P)\\n  | pAnd {G : Diagram} {U P Q : Pred G} :\\n      HasType (.pr U P) → HasType (.pr U Q) → HasType (.pr U (andF P Q))\\n  | pAndL {G : Diagram} {U P Q : Pred G} : HasType (.pr U (andF P Q)) → HasType (.pr U P)\\n  | pAndR {G : Diagram} {U P Q : Pred G} : HasType (.pr U (andF P Q)) → HasType (.pr U Q)\\n  | pOrL {G : Diagram} {U P Q : Pred G} : HasType (.pr U P) → HasType (.fm Q) → HasType (.pr U (orF P Q))\\n  | pOrR {G : Diagram} {U P Q : Pred G} : HasType (.fm P) → HasType (.pr U Q) → HasType (.pr U (orF P Q))\\n  | pOrE {G : Diagram} {U P Q S : Pred G} : HasType (.pr U (orF P Q)) →\\n      HasType (.pr (andF U P) S) → HasType (.pr (andF U Q) S) → HasType (.pr U S)\\n  | pImpI {G : Diagram} {U P Q : Pred G} : HasType (.pr (andF U P) Q) → HasType (.pr U (impF P Q))\\n  | pImpE {G : Diagram} {U P Q : Pred G} :\\n      HasType (.pr U (impF P Q)) → HasType (.pr U P) → HasType (.pr U Q)\\n  | pAllI {G : Diagram} {A : Fam G} {U : Pred G} {P : Pred (extend A)} :\\n      HasType (.ty A) → HasType (.pr (pullP U (drop A)) P) → HasType (.pr U (allF P))\\n  | pAllE {G : Diagram} {A : Fam G} {U : Pred G} {P : Pred (extend A)} (t : Sec A) :\\n      HasType (.pr U (allF P)) → HasType (.tm t) → HasType (.pr U (pullP P (ins t)))\\n  | pExI {G H : Diagram} {A : Fam G} {U : Pred H} {P : Pred (extend A)}\\n      (s : Mor H G) (t : Sec (pull A s)) : HasType (.sub s) → HasType (.tm t) → HasType (.fm P) →\\n      HasType (.pr U (pullP P (snoc s t))) → HasType (.pr U (pullP (exF P) s))\\n  | pExE {G : Diagram} {A : Fam G} {U Q : Pred G} {P : Pred (extend A)} :\\n      HasType (.pr U (exF P)) → HasType (.pr (andF (pullP U (drop A)) P) (pullP Q (drop A))) →\\n      HasType (.pr U Q)\\n  | pRefl {G : Diagram} {A : Fam G} {U : Pred G} {t : Sec A} :\\n      HasType (.tm t) → HasType (.pr U (eqF t t))\\n  | pSub {G H : Diagram} {U P : Pred G} {s : Mor H G} :\\n      HasType (.sub s) → HasType (.pr U P) → HasType (.pr (pullP U s) (pullP P s))\\n  | pConv {G : Diagram} {U P Q : Pred G} :\\n      HasType (.fe P Q) → HasType (.pr U P) → HasType (.pr U Q)\\n  | pQSound {G : Diagram} {A : Fam G} {R : Pred (pairCtx A)} :\\n      HasType (.ty A) → HasType (.fm R) → HasType (.pr R (eqF (mark1 R) (mark2 R)))\\n  | pQInd {G : Diagram} {A : Fam G} {U : Pred G} (R : Pred (pairCtx A)) {P : Pred (extend (qF A R))} :\\n      HasType (.ty A) → HasType (.fm R) → HasType (.fm P) →\\n      HasType (.pr (pullP U (drop A)) (pullP P (mark R))) → HasType (.pr U (allF P))\\n  | eRefl {G : Diagram} {A : Fam G} {t : Sec A} : HasType (.tm t) → HasType (.de t t)\\n  | eSym {G : Diagram} {A : Fam G} {s t : Sec A} : HasType (.de s t) → HasType (.de t s)\\n  | eTrans {G : Diagram} {A : Fam G} {s t u : Sec A} :\\n      HasType (.de s t) → HasType (.de t u) → HasType (.de s u)\\n  | eLam {G : Diagram} {A B : Fam G} {s t : Sec (pull B (drop A))} :\\n      HasType (.de s t) → HasType (.de (lam s) (lam t))\\n  | eAp {G : Diagram} {A B : Fam G} {f g : Sec (arr A B)} {s t : Sec A} :\\n      HasType (.de f g) → HasType (.de s t) → HasType (.de (ap f s) (ap g t))\\n  | eSub {G H : Diagram} {A : Fam G} (s : Mor H G) {t u : Sec A} :\\n      HasType (.sub s) → HasType (.de t u) → HasType (.de (subT t s) (subT u s))\\n  | eBool {G : Diagram} {A : Fam G} {c d : Sec (boolF G)} {t u f g : Sec A} :\\n      HasType (.de c d) → HasType (.de t u) → HasType (.de f g) →\\n      HasType (.de (branch c t f) (branch d u g))\\n  | eMk {G : Diagram} {A : Fam G} (R : Pred (pairCtx A)) {t u : Sec A} :\\n      HasType (.fm R) → HasType (.de t u) → HasType (.de (mkQ R t) (mkQ R u))\\n  | eMkAlong {G H : Diagram} {A : Fam G} (s : Mor H G) (R : Pred (pairCtx A)) {t u : Sec (pull A s)} :\\n      HasType (.sub s) → HasType (.fm R) → HasType (.de t u) →\\n      HasType (.de (mkAlong s R t) (mkAlong s R u))\\n  | eLift {G : Diagram} {A B : Fam G} (R : Pred (pairCtx A)) {f g : Sec (arr A B)}\\n      (h : Ent topF (respect R f)) (k : Ent topF (respect R g)) :\\n      HasType (.fm R) → HasType (.de f g) → HasType (.pr topF (respect R f)) →\\n      HasType (.pr topF (respect R g)) → HasType (.de (liftQ R f h) (liftQ R g k))\\n  | eCast {G : Diagram} {A B : Fam G} (h : A = B) {t u : Sec A} :\\n      HasType (.te A B) → HasType (.de t u) → HasType (.de (castSec h t) (castSec h u))\\n  | eBeta {G : Diagram} {A B : Fam G} (t : Sec (pull B (drop A))) (a : Sec A) :\\n      HasType (.tm t) → HasType (.tm a) → HasType (.de (ap (lam t) a) (subT t (ins a)))\\n  | eTrue {G : Diagram} {A : Fam G} {t f : Sec A} :\\n      HasType (.tm t) → HasType (.tm f) → HasType (.de (branch (lit true) t f) t)\\n  | eFalse {G : Diagram} {A : Fam G} {t f : Sec A} :\\n      HasType (.tm t) → HasType (.tm f) → HasType (.de (branch (lit false) t f) f)\\n  | eQIota {G : Diagram} {A B : Fam G} (R : Pred (pairCtx A)) (f : Sec (arr A B))\\n      (h : Ent topF (respect R f)) (a : Sec A) : HasType (.fm R) → HasType (.tm f) →\\n      HasType (.pr topF (respect R f)) → HasType (.tm a) → HasType (.de (ap (liftQ R f h) (mkQ R a)) (ap f a))\\n  | efRefl {G : Diagram} {P : Pred G} : HasType (.fm P) → HasType (.fe P P)\\n  | efSym {G : Diagram} {P Q : Pred G} : HasType (.fe P Q) → HasType (.fe Q P)\\n  | efTrans {G : Diagram} {P Q S : Pred G} : HasType (.fe P Q) → HasType (.fe Q S) → HasType (.fe P S)\\n  | efAtom {G : Diagram} {s t : Sec (propF G)} : HasType (.de s t) → HasType (.fe (atom s) (atom t))\\n  | efEq {G : Diagram} {A : Fam G} {s t u v : Sec A} :\\n      HasType (.de s t) → HasType (.de u v) → HasType (.fe (eqF s u) (eqF t v))\\n  | efAnd {G : Diagram} {P Q S T : Pred G} :\\n      HasType (.fe P Q) → HasType (.fe S T) → HasType (.fe (andF P S) (andF Q T))\\n  | efOr {G : Diagram} {P Q S T : Pred G} :\\n      HasType (.fe P Q) → HasType (.fe S T) → HasType (.fe (orF P S) (orF Q T))\\n  | efImp {G : Diagram} {P Q S T : Pred G} :\\n      HasType (.fe P Q) → HasType (.fe S T) → HasType (.fe (impF P S) (impF Q T))\\n  | efAll {G : Diagram} {A : Fam G} {P Q : Pred (extend A)} :\\n      HasType (.ty A) → HasType (.fe P Q) → HasType (.fe (allF P) (allF Q))\\n  | efEx {G : Diagram} {A : Fam G} {P Q : Pred (extend A)} :\\n      HasType (.ty A) → HasType (.fe P Q) → HasType (.fe (exF P) (exF Q))\\n  | efSub {G H : Diagram} (s : Mor H G) {P Q : Pred G} :\\n      HasType (.sub s) → HasType (.fe P Q) → HasType (.fe (pullP P s) (pullP Q s))\\n  | etRefl {G : Diagram} {A : Fam G} : HasType (.ty A) → HasType (.te A A)\\n  | etSym {G : Diagram} {A B : Fam G} : HasType (.te A B) → HasType (.te B A)\\n  | etTrans {G : Diagram} {A B C : Fam G} : HasType (.te A B) → HasType (.te B C) → HasType (.te A C)\\n  | etArr {G : Diagram} {A B C D : Fam G} :\\n      HasType (.te A B) → HasType (.te C D) → HasType (.te (arr A C) (arr B D))\\n  | etQuot {G : Diagram} (A : Fam G) {R S : Pred (pairCtx A)} :\\n      HasType (.ty A) → HasType (.fe R S) → HasType (.te (qF A R) (qF A S))\\n  | etSub {G H : Diagram} (s : Mor H G) {A B : Fam G} :\\n      HasType (.sub s) → HasType (.te A B) → HasType (.te (pull A s) (pull B s))\\n\\nabbrev DT (A : Fam G) := HasType (.ty A)\\nabbrev Formula (P : Pred G) := HasType (.fm P)\\n\\ndef Natural (t : Sec A) : Prop := ∀ {u v : World} (k : Reach u v) (g : G.X u),\\n  resF A k g (t.run u g) = t.run v (resD G k g)\\n\\ndef Valid : J → Prop\\n  | .tm t => Natural t\\n  | .pr U P => Ent U P\\n  | .de s t => s = t\\n  | .fe P Q => P = Q\\n  | .te A B => A = B\\n  | _ => True\\n\\nuniverse u v w z\\n\\nprivate theorem cong2 {S : Sort u} {T : Sort v} {V : Sort w} (f : S → T → V)\\n    {a b : S} {c d : T} (h : a = b) (k : c = d) : f a c = f b d := by\\n  cases h\\n  cases k\\n  rfl\\n\\nprivate theorem cong3 {S : Sort u} {T : Sort v} {V : Sort w} {W : Sort z} (f : S → T → V → W)\\n    {a b : S} {c d : T} {e g : V} (h : a = b) (k : c = d) (l : e = g) : f a c e = f b d g := by\\n  cases h\\n  cases k\\n  cases l\\n  rfl\\n\\nprivate theorem entConv {U P Q : Pred G} (e : P = Q) (h : Ent U P) : Ent U Q := e ▸ h\\n\\ntheorem joint_sound {j : J} (d : HasType j) : Valid j :=\\n  match d with\\n  | .tBool => True.intro\\n  | .tProp => True.intro\\n  | .tArr _ _ => True.intro\\n  | .tQuot _ _ => True.intro\\n  | .tSub _ _ => True.intro\\n  | .sId => True.intro\\n  | .sComp _ _ => True.intro\\n  | .sDrop _ => True.intro\\n  | .sIns _ => True.intro\\n  | .sMark _ _ => True.intro\\n  | .vZero _ => secNat _\\n  | .vSub _ _ => secNat _\\n  | .vLit _ => secNat _\\n  | .vBool _ _ _ => secNat _\\n  | .vLam _ _ _ => secNat _\\n  | .vAp _ _ => secNat _\\n  | .vMk _ _ => secNat _\\n  | .vMkAlong _ _ _ _ _ => secNat _\\n  | .vLift _ _ _ _ => secNat _\\n  | .vConv _ _ _ => secNat _\\n  | .fTop => True.intro\\n  | .fBot => True.intro\\n  | .fSlot _ => True.intro\\n  | .fAtom _ => True.intro\\n  | .fEq _ _ => True.intro\\n  | .fAnd _ _ => True.intro\\n  | .fOr _ _ => True.intro\\n  | .fImp _ _ => True.intro\\n  | .fAll _ _ => True.intro\\n  | .fEx _ _ => True.intro\\n  | .fSub _ _ => True.intro\\n  | .pHyp _ => fun _ _ h => h\\n  | .pTop _ => fun _ _ _ => True.intro\\n  | .pFalse d _ => fun w g h => False.elim (joint_sound d w g h)\\n  | .pAnd d e => fun w g h => ⟨joint_sound d w g h, joint_sound e w g h⟩\\n  | .pAndL d => fun w g h => (joint_sound d w g h).1\\n  | .pAndR d => fun w g h => (joint_sound d w g h).2\\n  | .pOrL d _ => fun w g h => Or.inl (joint_sound d w g h)\\n  | .pOrR _ d => fun w g h => Or.inr (joint_sound d w g h)\\n  | .pOrE d e f => fun w g h => Or.elim (joint_sound d w g h)\\n      (fun p => joint_sound e w g ⟨h, p⟩) (fun q => joint_sound f w g ⟨h, q⟩)\\n  | .pImpI d => fun w g h v k p => joint_sound d v (resD _ k g) ⟨predNat _ k g h, p⟩\\n  | .pImpE d e => fun w g h => joint_sound d w g h w (.refl w) (joint_sound e w g h)\\n  | .pAllI _ d => fun w g h v k a => joint_sound d v ⟨resD _ k g, a⟩ (predNat _ k g h)\\n  | .pAllE t d _ => fun w g h => joint_sound d w g h w (.refl w) (t.run w g)\\n  | .pExI _ t _ _ _ d => fun w g h => ⟨t.run w g, joint_sound d w g h⟩\\n  | .pExE d e => fun w g h => Exists.elim (joint_sound d w g h)\\n      (fun a ha => joint_sound e w ⟨g, a⟩ ⟨h, ha⟩)\\n  | .pRefl _ => fun _ _ _ => rfl\\n  | .pSub _ d => fun w g h => joint_sound d w _ h\\n  | .pConv e d => entConv (joint_sound e) (joint_sound d)\\n  | .pQSound _ _ => fun _ _ e => Quot.sound e\\n  | .pQInd R _ _ _ d => qIndSem R (joint_sound d)\\n  | .eRefl _ => rfl\\n  | .eSym e => Eq.symm (joint_sound e)\\n  | .eTrans e f => Eq.trans (joint_sound e) (joint_sound f)\\n  | .eLam e => congrArg lam (joint_sound e)\\n  | .eAp e f => cong2 ap (joint_sound e) (joint_sound f)\\n  | .eSub s _ e => congrArg (fun t => subT t s) (joint_sound e)\\n  | .eBool e f g => cong3 branch (joint_sound e) (joint_sound f) (joint_sound g)\\n  | .eMk R _ e => congrArg (mkQ R) (joint_sound e)\\n  | .eMkAlong s R _ _ e => congrArg (mkAlong s R) (joint_sound e)\\n  | .eLift R h k _ e _ _ => liftCongSem R h k (joint_sound e)\\n  | .eCast h _ e => congrArg (castSec h) (joint_sound e)\\n  | .eBeta t a _ _ => betaSem t a\\n  | .eTrue _ _ => secExt (fun _ _ => rfl)\\n  | .eFalse _ _ => secExt (fun _ _ => rfl)\\n  | .eQIota R f h a _ _ _ _ => liftIotaSem R f h a\\n  | .efRefl _ => rfl\\n  | .efSym e => Eq.symm (joint_sound e)\\n  | .efTrans e f => Eq.trans (joint_sound e) (joint_sound f)\\n  | .efAtom e => congrArg atom (joint_sound e)\\n  | .efEq e f => cong2 eqF (joint_sound e) (joint_sound f)\\n  | .efAnd e f => cong2 andF (joint_sound e) (joint_sound f)\\n  | .efOr e f => cong2 orF (joint_sound e) (joint_sound f)\\n  | .efImp e f => cong2 impF (joint_sound e) (joint_sound f)\\n  | .efAll _ e => congrArg allF (joint_sound e)\\n  | .efEx _ e => congrArg exF (joint_sound e)\\n  | .efSub s _ e => congrArg (fun P => pullP P s) (joint_sound e)\\n  | .etRefl _ => rfl\\n  | .etSym e => Eq.symm (joint_sound e)\\n  | .etTrans e f => Eq.trans (joint_sound e) (joint_sound f)\\n  | .etArr e f => cong2 arr (joint_sound e) (joint_sound f)\\n  | .etQuot A _ e => congrArg (qF A) (joint_sound e)\\n  | .etSub s _ e => congrArg (fun A => pull A s) (joint_sound e)\\ntermination_by structural d\\n\\ntheorem hasType_sound {j : J} (d : HasType j) : Valid j := joint_sound d\\n\\ninductive EqGoal where\\n  | data {G : Diagram} {A : Fam G} (s t : Sec A)\\n  | formula {G : Diagram} (P Q : Pred G)\\n  | typeEq {G : Diagram} (A B : Fam G)\\n  | proof {G : Diagram} {U P : Pred G} (s t : HasType (.pr U P))\\n\\ninductive DefEq : EqGoal → Prop where\\n  | data {G : Diagram} {A : Fam G} {s t : Sec A} :\\n      HasType (.tm s) → HasType (.tm t) → HasType (.de s t) → DefEq (.data s t)\\n  | formula {G : Diagram} {P Q : Pred G} : HasType (.fe P Q) → DefEq (.formula P Q)\\n  | typeEq {G : Diagram} {A B : Fam G} : HasType (.te A B) → DefEq (.typeEq A B)\\n  | proofIrrel {G : Diagram} {U P : Pred G} (s t : HasType (.pr U P)) : DefEq (.proof s t)\\n\\ndef EqValid : EqGoal → Prop\\n  | .data s t => s = t\\n  | .formula P Q => P = Q\\n  | .typeEq A B => A = B\\n  | .proof s t => ∀ w g h, hasType_sound s w g h = hasType_sound t w g h\\n\\ntheorem defEq_sound {j : EqGoal} (d : DefEq j) : EqValid j :=\\n  match d with\\n  | .data _ _ e => hasType_sound e\\n  | .formula e => hasType_sound e\\n  | .typeEq e => hasType_sound e\\n  | .proofIrrel _ _ => fun _ _ _ => rfl\\n\\n/- One proposition binder; the two relation arguments are Bool variables. -/\\ndef emptyD : Diagram := ⟨fun _ => Unit, fun _ => (), fun _ => ()⟩\\nabbrev PA := propF emptyD\\nabbrev PG := extend PA\\nabbrev BA := boolF PG\\nabbrev BW := pull BA (drop BA)\\n\\ndef p0 : Pred PG := atom (vz PA)\\n\\ndef diacRel : Pred (pairCtx BA) :=\\n  orF (eqF (subT (vz BA) (fstM BA)) (vz BW))\\n    (pullP (pullP p0 (drop BA)) (fstM BA))\\n\\ndef baTy : DT BA := .tBool\\ndef bwTy : DT BW := .tSub baTy (.sDrop baTy)\\ndef p0Form : Formula p0 := .fAtom (.vZero (.tProp (G := emptyD)))\\n\\ndef diacRelForm : Formula diacRel :=\\n  .fOr (.fEq (.vSub (.vZero baTy) (.sDrop bwTy)) (.vZero bwTy))\\n       (.fSub (.fSub p0Form (.sDrop baTy)) (.sDrop bwTy))\\n\\nabbrev QA := qF BA diacRel\\nabbrev SB := pull BA (drop QA)\\n\\ndef qaTy : DT QA := .tQuot baTy diacRelForm\\ndef sbTy : DT SB := .tSub baTy (.sDrop qaTy)\\n\\ndef surjBase : Mor (extend SB) PG := comp (drop QA) (drop SB)\\n\\ndef surjEq : Pred (extend SB) :=\\n  eqF (mkAlong surjBase diacRel (vz SB)) (subT (vz QA) (drop SB))\\n\\ndef surjEqForm : Formula surjEq :=\\n  .fEq (.vMkAlong surjBase diacRel (.sComp (.sDrop qaTy) (.sDrop sbTy)) diacRelForm (.vZero sbTy))\\n       (.vSub (.vZero qaTy) (.sDrop sbTy))\\n\\ndef surjLocal : Pred (extend QA) := exF surjEq\\n\\ndef DiacSurj : Pred emptyD := allF (allF surjLocal)\\n\\nprivate def markProof : HasType (.sub (mark diacRel)) := .sMark baTy diacRelForm\\nprivate def witnessB : Sec (pull SB (mark diacRel)) := vz BA\\n\\nprivate def onMk : HasType (.pr topF (pullP surjLocal (mark diacRel))) :=\\n  .pExI (P := surjEq) (mark diacRel) witnessB markProof (.vZero baTy) surjEqForm\\n    (.pRefl (.vSub (.vZero qaTy) markProof))\\n\\ndef diaconescu_surj_derivable : HasType (.pr topF DiacSurj) :=\\n  .pAllI (A := PA) .tProp\\n    (.pQInd diacRel (P := surjLocal) baTy diacRelForm (.fEx sbTy surjEqForm) onMk)\\n\\ndef EM : Pred emptyD := allF (orF p0 (notF p0))\\ndef WLEM : Pred emptyD := allF (orF (notF p0) (notF (notF p0)))\\n\\ndef boolTrue : Pred (extend BA) := eqF (vz BA) (lit true)\\ndef boolP : Pred (extend BA) := pullP p0 (drop BA)\\ndef BoolComp : Pred emptyD := allF (exF (andF (impF boolTrue boolP) (impF boolP boolTrue)))\\n\\ndef splitOpen : Open :=\\n  ⟨fun w => match w with | .root => False | .left => True | .right => False,\\n    fun h => False.elim h, fun h => h⟩\\n\\ntheorem no_EM (d : HasType (.pr topF EM)) : False := by\\n  have h := hasType_sound d .root () True.intro .root (.refl .root) splitOpen\\n  exact Or.elim h (fun p => p) (fun n => n .left .goL True.intro)\\n\\ntheorem no_WLEM (d : HasType (.pr topF WLEM)) : False := by\\n  have h := hasType_sound d .root () True.intro .root (.refl .root) splitOpen\\n  refine Or.elim h (fun n => n .left .goL True.intro) ?_\\n  intro nn\\n  apply nn .right .goR\\n  intro v k p\\n  cases k\\n  exact p\\n\\ntheorem no_BoolComp (d : HasType (.pr topF BoolComp)) : False := by\\n  have h := hasType_sound d .root () True.intro .root (.refl .root) splitOpen\\n  cases h with\\n  | intro b hb =>\\n    cases b with\\n    | false =>\\n      have e : false = true := hb.2 .left .goL True.intro\\n      cases e\\n    | true => exact hb.1 .root (.refl .root) rfl\\n\\nprivate theorem diacSeparates (w : World) (g : PG.X w) (h : p0.run w g → False) :\\n    Quot.mk (qRel diacRel w g) false ≠ Quot.mk (qRel diacRel w g) true := by\\n  let f : Quot (qRel diacRel w g) → Bool := Quot.lift (fun b => b)\\n    (fun _ _ e => Or.elim e (fun p => p) (fun p => False.elim (h p)))\\n  intro e\\n  have bad : false = true := congrArg f e\\n  cases bad\\n\\ntheorem split_collapses_left :\\n    Quot.mk (qRel diacRel .left ⟨(), splitOpen.truth .left⟩) false =\\n    Quot.mk (qRel diacRel .left ⟨(), splitOpen.truth .left⟩) true :=\\n  Quot.sound (Or.inr True.intro)\\n\\ntheorem split_separates_root :\\n    Quot.mk (qRel diacRel .root ⟨(), splitOpen⟩) false ≠\\n    Quot.mk (qRel diacRel .root ⟨(), splitOpen⟩) true :=\\n  diacSeparates .root ⟨(), splitOpen⟩ (fun h => h)\\n\\ntheorem split_separates_right :\\n    Quot.mk (qRel diacRel .right ⟨(), splitOpen.truth .right⟩) false ≠\\n    Quot.mk (qRel diacRel .right ⟨(), splitOpen.truth .right⟩) true :=\\n  diacSeparates .right ⟨(), splitOpen.truth .right⟩ (fun h => h)\\n\\nend ForkPacket\\n\\n#print axioms ForkPacket.joint_sound\\n#print axioms ForkPacket.hasType_sound\\n#print axioms ForkPacket.defEq_sound\\n#print axioms ForkPacket.diaconescu_surj_derivable\\n#print axioms ForkPacket.split_collapses_left\\n#print axioms ForkPacket.split_separates_root\\n#print axioms ForkPacket.split_separates_right\\n#print axioms ForkPacket.no_EM\\n#print axioms ForkPacket.no_WLEM\\n#print axioms ForkPacket.no_BoolComp\\n\",\n  \"expected_theorems\": [\n    \"ForkPacket.joint_sound\",\n    \"ForkPacket.hasType_sound\",\n    \"ForkPacket.defEq_sound\",\n    \"ForkPacket.diaconescu_surj_derivable (Type-valued definition)\",\n    \"ForkPacket.split_collapses_left\",\n    \"ForkPacket.split_separates_root\",\n    \"ForkPacket.split_separates_right\",\n    \"ForkPacket.no_EM\",\n    \"ForkPacket.no_WLEM\",\n    \"ForkPacket.no_BoolComp\"\n  ],\n  \"candidate_antibodies_mined\": [\n    \"Interpret root-world arrows as triples of functions with two commutation laws, not as root functions alone.\",\n    \"Keep the quotient-lift semantic compatibility witness subordinate to a derivation of the object respect formula; the witness is not a typing rule by itself.\",\n    \"For quotient transition naturality, use the native quotient induction motive at a fixed root environment, then check each branch on a constructor.\",\n    \"Keep casts for general reindexing separate from computation rules; projection reindexing has reflexive transition equalities.\"\n  ],\n  \"self_grade\": {\n    \"evidence_level\": \"F1\",\n    \"narrowest_defensible_claim\": \"A standalone candidate for the stated model-indexed fragment. The host compiler and axiom audit have not been run here.\",\n    \"weakest_step\": \"Unverified Lean elaboration of the dependent indices in the joint recursion and of the judgment conversions in the surjectivity derivation.\",\n    \"seed_allows_refutation\": true\n  },\n  \"best_three_next_moves\": [\n    \"Compile the extracted file with Lean 4.33.1 using only Init.\",\n    \"Check every terminal axiom report against the allowed set of propext and Quot.sound.\",\n    \"If elaboration fails, inspect the first diagnostic before changing a rule; prioritize explicit dependent indices in the surjectivity and joint soundness branches.\"\n  ]\n}",
    "candidate_lean": "import Init\n\n/- Model-indexed rule trees. Semantic indices supply the operations of the\n   fork model; the constructors of HasType specify the permitted derivations. -/\nnamespace ForkPacket\n\ninductive World where\n  | root | left | right\n\ninductive Reach : World → World → Type where\n  | refl (w : World) : Reach w w\n  | goL : Reach .root .left\n  | goR : Reach .root .right\n\nstructure Diagram where\n  X : World → Type\n  l : X .root → X .left\n  r : X .root → X .right\n\nvariable {G H K : Diagram}\n\ndef resD (G : Diagram) {u v : World} (k : Reach u v) : G.X u → G.X v :=\n  match k with\n  | .refl _ => fun x => x\n  | .goL => G.l\n  | .goR => G.r\n\nstructure Mor (H G : Diagram) where\n  run : (w : World) → H.X w → G.X w\n  nl : ∀ g, G.l (run .root g) = run .left (H.l g)\n  nr : ∀ g, G.r (run .root g) = run .right (H.r g)\n\ndef ident (G : Diagram) : Mor G G := ⟨fun _ g => g, fun _ => rfl, fun _ => rfl⟩\n\ndef comp (s : Mor H G) (t : Mor K H) : Mor K G where\n  run w g := s.run w (t.run w g)\n  nl g := (s.nl _).trans (congrArg (s.run .left) (t.nl g))\n  nr g := (s.nr _).trans (congrArg (s.run .right) (t.nr g))\n\nstructure Fam (G : Diagram) where\n  X : (w : World) → G.X w → Type\n  l : (g : G.X .root) → X .root g → X .left (G.l g)\n  r : (g : G.X .root) → X .root g → X .right (G.r g)\n\nvariable {A B : Fam G}\n\ndef fiber (A : Fam G) (g : G.X .root) : Diagram where\n  X w := match w with\n    | .root => A.X .root g\n    | .left => A.X .left (G.l g)\n    | .right => A.X .right (G.r g)\n  l := A.l g\n  r := A.r g\n\ndef resF (A : Fam G) {u v : World} (k : Reach u v) :\n    (g : G.X u) → A.X u g → A.X v (resD G k g) :=\n  match k with\n  | .refl _ => fun _ x => x\n  | .goL => A.l\n  | .goR => A.r\n\nstructure Sec {G : Diagram} (A : Fam G) where\n  run : (w : World) → (g : G.X w) → A.X w g\n  nl : ∀ g, A.l g (run .root g) = run .left (G.l g)\n  nr : ∀ g, A.r g (run .root g) = run .right (G.r g)\n\ntheorem secNat (t : Sec A) {u v : World} (k : Reach u v) (g : G.X u) :\n    resF A k g (t.run u g) = t.run v (resD G k g) := by\n  cases k with\n  | refl => rfl\n  | goL => exact t.nl g\n  | goR => exact t.nr g\n\ntheorem secExt {s t : Sec A} (e : ∀ w g, s.run w g = t.run w g) : s = t := by\n  cases s with\n  | mk f fl fr =>\n    cases t with\n    | mk g gl gr =>\n      have h : f = g := funext (fun w => funext (fun a => e w a))\n      cases h\n      rfl\n\ndef extend (A : Fam G) : Diagram where\n  X w := Sigma (A.X w)\n  l z := ⟨G.l z.1, A.l z.1 z.2⟩\n  r z := ⟨G.r z.1, A.r z.1 z.2⟩\n\ndef drop (A : Fam G) : Mor (extend A) G :=\n  ⟨fun _ z => z.1, fun _ => rfl, fun _ => rfl⟩\n\ndef pull (A : Fam G) (s : Mor H G) : Fam H where\n  X w g := A.X w (s.run w g)\n  l g x := cast (congrArg (A.X .left) (s.nl g)) (A.l (s.run .root g) x)\n  r g x := cast (congrArg (A.X .right) (s.nr g)) (A.r (s.run .root g) x)\n\nprivate theorem moveVal {I : Type} {F : I → Type} (f : (i : I) → F i)\n    {i j : I} (h : i = j) : cast (congrArg F h) (f i) = f j := by\n  cases h\n  rfl\n\ndef subT (t : Sec A) (s : Mor H G) : Sec (pull A s) where\n  run w g := t.run w (s.run w g)\n  nl g := (congrArg (cast (congrArg (A.X .left) (s.nl g))) (t.nl (s.run .root g))).trans\n    (moveVal (t.run .left) (s.nl g))\n  nr g := (congrArg (cast (congrArg (A.X .right) (s.nr g))) (t.nr (s.run .root g))).trans\n    (moveVal (t.run .right) (s.nr g))\n\ndef vz (A : Fam G) : Sec (pull A (drop A)) :=\n  ⟨fun _ z => z.2, fun _ => rfl, fun _ => rfl⟩\n\nprivate theorem sigmaPath {I : Type} {F : I → Type} {i j : I}\n    {a : F i} {b : F j} (h : i = j) (e : cast (congrArg F h) a = b) :\n    (Sigma.mk i a : Sigma F) = Sigma.mk j b := by\n  cases h\n  cases e\n  rfl\n\ndef snoc (s : Mor H G) (t : Sec (pull A s)) : Mor H (extend A) where\n  run w g := ⟨s.run w g, t.run w g⟩\n  nl g := sigmaPath (F := A.X .left) (s.nl g) (t.nl g)\n  nr g := sigmaPath (F := A.X .right) (s.nr g) (t.nr g)\n\ndef ins (t : Sec A) : Mor G (extend A) where\n  run w g := ⟨g, t.run w g⟩\n  nl g := congrArg (fun a => (⟨G.l g, a⟩ : (extend A).X .left)) (t.nl g)\n  nr g := congrArg (fun a => (⟨G.r g, a⟩ : (extend A).X .right)) (t.nr g)\n\nstructure Pred (G : Diagram) where\n  run : (w : World) → G.X w → Prop\n  nl : ∀ g, run .root g → run .left (G.l g)\n  nr : ∀ g, run .root g → run .right (G.r g)\n\ntheorem predNat (P : Pred G) {u v : World} (k : Reach u v) (g : G.X u)\n    (h : P.run u g) : P.run v (resD G k g) := by\n  cases k with\n  | refl => exact h\n  | goL => exact P.nl g h\n  | goR => exact P.nr g h\n\ndef pullP (P : Pred G) (s : Mor H G) : Pred H where\n  run w g := P.run w (s.run w g)\n  nl g h := cast (congrArg (P.run .left) (s.nl g)) (P.nl _ h)\n  nr g h := cast (congrArg (P.run .right) (s.nr g)) (P.nr _ h)\n\ndef topF : Pred G := ⟨fun _ _ => True, fun _ h => h, fun _ h => h⟩\ndef botF : Pred G := ⟨fun _ _ => False, fun _ h => h, fun _ h => h⟩\n\ndef andF (P Q : Pred G) : Pred G where\n  run w g := P.run w g ∧ Q.run w g\n  nl g h := ⟨P.nl g h.1, Q.nl g h.2⟩\n  nr g h := ⟨P.nr g h.1, Q.nr g h.2⟩\n\ndef orF (P Q : Pred G) : Pred G where\n  run w g := P.run w g ∨ Q.run w g\n  nl g h := Or.elim h (fun p => Or.inl (P.nl g p)) (fun q => Or.inr (Q.nl g q))\n  nr g h := Or.elim h (fun p => Or.inl (P.nr g p)) (fun q => Or.inr (Q.nr g q))\n\ndef impF (P Q : Pred G) : Pred G where\n  run w g := ∀ v (k : Reach w v), P.run v (resD G k g) → Q.run v (resD G k g)\n  nl g h := by\n    intro v k\n    cases k\n    exact h .left .goL\n  nr g h := by\n    intro v k\n    cases k\n    exact h .right .goR\n\ndef notF (P : Pred G) : Pred G := impF P botF\n\ndef allF (P : Pred (extend A)) : Pred G where\n  run w g := ∀ v (k : Reach w v) (a : A.X v (resD G k g)), P.run v ⟨resD G k g, a⟩\n  nl g h := by\n    intro v k\n    cases k\n    exact h .left .goL\n  nr g h := by\n    intro v k\n    cases k\n    exact h .right .goR\n\ndef exF (P : Pred (extend A)) : Pred G where\n  run w g := ∃ a : A.X w g, P.run w ⟨g, a⟩\n  nl g h := by\n    cases h with\n    | intro a ha => exact ⟨A.l g a, P.nl ⟨g, a⟩ ha⟩\n  nr g h := by\n    cases h with\n    | intro a ha => exact ⟨A.r g a, P.nr ⟨g, a⟩ ha⟩\n\ndef eqF (s t : Sec A) : Pred G where\n  run w g := s.run w g = t.run w g\n  nl g e := (s.nl g).symm.trans ((congrArg (A.l g) e).trans (t.nl g))\n  nr g e := (s.nr g).symm.trans ((congrArg (A.r g) e).trans (t.nr g))\n\ndef Ent (P Q : Pred G) : Prop := ∀ w g, P.run w g → Q.run w g\n\nstructure Open where\n  truth : World → Prop\n  l : truth .root → truth .left\n  r : truth .root → truth .right\n\ndef PX : World → Type\n  | .root => Open\n  | .left => Prop\n  | .right => Prop\n\ndef holds : (w : World) → PX w → Prop\n  | .root, p => p.truth .root\n  | .left, p => p\n  | .right, p => p\n\ndef propF (G : Diagram) : Fam G :=\n  ⟨fun w _ => PX w, fun _ p => p.truth .left, fun _ p => p.truth .right⟩\n\ndef atom (t : Sec (propF G)) : Pred G where\n  run w g := holds w (t.run w g)\n  nl g h := cast (t.nl g) ((t.run .root g).l h)\n  nr g h := cast (t.nr g) ((t.run .root g).r h)\n\nabbrev PE := Nat → Open\n\ndef pEnv : Diagram :=\n  ⟨fun w => Nat → PX w, fun p i => (p i).truth .left, fun p i => (p i).truth .right⟩\n\ndef slot (i : Nat) : Sec (propF pEnv) :=\n  ⟨fun _ p => p i, fun _ => rfl, fun _ => rfl⟩\n\ndef pv (i : Nat) : Pred pEnv := atom (slot i)\n\ndef boolF (G : Diagram) : Fam G := ⟨fun _ _ => Bool, fun _ b => b, fun _ b => b⟩\n\ndef lit (b : Bool) : Sec (boolF G) := ⟨fun _ _ => b, fun _ => rfl, fun _ => rfl⟩\n\nprivate def pick {T : Type} (b : Bool) (t f : T) : T :=\n  match b with\n  | true => t\n  | false => f\n\ndef branch (c : Sec (boolF G)) (t f : Sec A) : Sec A where\n  run w g := pick (c.run w g) (t.run w g) (f.run w g)\n  nl g := by\n    change A.l g (pick (c.run .root g) (t.run .root g) (f.run .root g)) =\n      pick (c.run .left (G.l g)) (t.run .left (G.l g)) (f.run .left (G.l g))\n    have ec : c.run .root g = c.run .left (G.l g) := c.nl g\n    rw [← ec]\n    cases c.run .root g\n    · exact f.nl g\n    · exact t.nl g\n  nr g := by\n    change A.r g (pick (c.run .root g) (t.run .root g) (f.run .root g)) =\n      pick (c.run .right (G.r g)) (t.run .right (G.r g)) (f.run .right (G.r g))\n    have ec : c.run .root g = c.run .right (G.r g) := c.nr g\n    rw [← ec]\n    cases c.run .root g\n    · exact f.nr g\n    · exact t.nr g\n\nstructure RootFn {G : Diagram} (A B : Fam G) (g : G.X .root) where\n  fr : A.X .root g → B.X .root g\n  fl : A.X .left (G.l g) → B.X .left (G.l g)\n  fg : A.X .right (G.r g) → B.X .right (G.r g)\n  nl : ∀ x, B.l g (fr x) = fl (A.l g x)\n  nr : ∀ x, B.r g (fr x) = fg (A.r g x)\n\ndef arr (A B : Fam G) : Fam G where\n  X w := match w with\n    | .root => RootFn A B\n    | .left => fun g => A.X .left g → B.X .left g\n    | .right => fun g => A.X .right g → B.X .right g\n  l _ f := f.fl\n  r _ f := f.fg\n\ndef ev (A B : Fam G) : (w : World) → (g : G.X w) → (arr A B).X w g → A.X w g → B.X w g\n  | .root, _, f, a => f.fr a\n  | .left, _, f, a => f a\n  | .right, _, f, a => f a\n\nprivate def lamRun (A B : Fam G) (t : Sec (pull B (drop A))) :\n    (w : World) → (g : G.X w) → (arr A B).X w g\n  | .root, g => ⟨fun a => t.run .root ⟨g, a⟩,\n      fun a => t.run .left ⟨G.l g, a⟩, fun a => t.run .right ⟨G.r g, a⟩,\n      fun a => t.nl ⟨g, a⟩, fun a => t.nr ⟨g, a⟩⟩\n  | .left, g => fun a => t.run .left ⟨g, a⟩\n  | .right, g => fun a => t.run .right ⟨g, a⟩\n\ndef lam (t : Sec (pull B (drop A))) : Sec (arr A B) :=\n  ⟨lamRun A B t, fun _ => rfl, fun _ => rfl⟩\n\ndef ap (f : Sec (arr A B)) (a : Sec A) : Sec B where\n  run w g := ev A B w g (f.run w g) (a.run w g)\n  nl g := ((f.run .root g).nl _).trans\n    ((congrFun (f.nl g) (A.l g (a.run .root g))).trans\n      (congrArg (f.run .left (G.l g)) (a.nl g)))\n  nr g := ((f.run .root g).nr _).trans\n    ((congrFun (f.nr g) (A.r g (a.run .root g))).trans\n      (congrArg (f.run .right (G.r g)) (a.nr g)))\n\ndef body (f : Sec (arr A B)) : Sec (pull B (drop A)) where\n  run w z := ev A B w z.1 (f.run w z.1) z.2\n  nl z := ((f.run .root z.1).nl z.2).trans (congrFun (f.nl z.1) (A.l z.1 z.2))\n  nr z := ((f.run .root z.1).nr z.2).trans (congrFun (f.nr z.1) (A.r z.1 z.2))\n\nabbrev pairCtx (A : Fam G) := extend (pull A (drop A))\nabbrev fstM (A : Fam G) : Mor (pairCtx A) (extend A) := drop (pull A (drop A))\n\ndef sndM (A : Fam G) : Mor (pairCtx A) (extend A) :=\n  ⟨fun _ z => ⟨z.1.1, z.2⟩, fun _ => rfl, fun _ => rfl⟩\n\ndef baseM (A : Fam G) : Mor (pairCtx A) G := comp (drop A) (fstM A)\n\ndef qRel (R : Pred (pairCtx A)) (w : World) (g : G.X w) (x y : A.X w g) : Prop :=\n  R.run w ⟨⟨g, x⟩, y⟩\n\ndef qF (A : Fam G) (R : Pred (pairCtx A)) : Fam G where\n  X w g := Quot (qRel R w g)\n  l g := Quot.lift (fun a => Quot.mk (qRel R .left (G.l g)) (A.l g a))\n    (fun a b h => Quot.sound (R.nl ⟨⟨g, a⟩, b⟩ h))\n  r g := Quot.lift (fun a => Quot.mk (qRel R .right (G.r g)) (A.r g a))\n    (fun a b h => Quot.sound (R.nr ⟨⟨g, a⟩, b⟩ h))\n\ndef mkQ (R : Pred (pairCtx A)) (t : Sec A) : Sec (qF A R) where\n  run w g := Quot.mk (qRel R w g) (t.run w g)\n  nl g := congrArg (Quot.mk (qRel R .left (G.l g))) (t.nl g)\n  nr g := congrArg (Quot.mk (qRel R .right (G.r g))) (t.nr g)\n\nprivate theorem moveMk (R : Pred (pairCtx A)) {w : World} {g g' : G.X w}\n    (e : g = g') (a : A.X w g) :\n    cast (congrArg ((qF A R).X w) e) (Quot.mk (qRel R w g) a) =\n    Quot.mk (qRel R w g') (cast (congrArg (A.X w) e) a) := by\n  cases e\n  rfl\n\ndef mkAlong (s : Mor H G) (R : Pred (pairCtx A)) (t : Sec (pull A s)) :\n    Sec (pull (qF A R) s) where\n  run w g := Quot.mk (qRel R w (s.run w g)) (t.run w g)\n  nl g := (moveMk R (s.nl g) (A.l (s.run .root g) (t.run .root g))).trans\n    (congrArg (Quot.mk (qRel R .left (s.run .left (H.l g)))) (t.nl g))\n  nr g := (moveMk R (s.nr g) (A.r (s.run .root g) (t.run .root g))).trans\n    (congrArg (Quot.mk (qRel R .right (s.run .right (H.r g)))) (t.nr g))\n\ndef mark (R : Pred (pairCtx A)) : Mor (extend A) (extend (qF A R)) where\n  run w z := ⟨z.1, Quot.mk (qRel R w z.1) z.2⟩\n  nl _ := rfl\n  nr _ := rfl\n\ndef mark1 (R : Pred (pairCtx A)) : Sec (pull (qF A R) (baseM A)) :=\n  ⟨fun w z => Quot.mk (qRel R w z.1.1) z.1.2, fun _ => rfl, fun _ => rfl⟩\n\ndef mark2 (R : Pred (pairCtx A)) : Sec (pull (qF A R) (baseM A)) :=\n  ⟨fun w z => Quot.mk (qRel R w z.1.1) z.2, fun _ => rfl, fun _ => rfl⟩\n\ndef respect (R : Pred (pairCtx A)) (f : Sec (arr A B)) : Pred (pairCtx A) :=\n  impF R (eqF (A := pull B (baseM A)) (subT (body f) (fstM A)) (subT (body f) (sndM A)))\n\ndef RespectsAt (R : Pred (pairCtx A)) (t : Sec (pull B (drop A))) : Prop :=\n  ∀ w (g : G.X w) (x y : A.X w g), qRel R w g x y → t.run w ⟨g, x⟩ = t.run w ⟨g, y⟩\n\nprivate def qRun (R : Pred (pairCtx A)) (t : Sec (pull B (drop A))) (h : RespectsAt R t)\n    (w : World) (z : (extend (qF A R)).X w) : B.X w z.1 :=\n  Quot.lift (fun a => t.run w ⟨z.1, a⟩) (h w z.1) z.2\n\ndef qRec (R : Pred (pairCtx A)) (t : Sec (pull B (drop A))) (h : RespectsAt R t) :\n    Sec (pull B (drop (qF A R))) where\n  run := qRun R t h\n  nl z := by\n    cases z with\n    | mk g q =>\n      exact @Quot.ind _ (qRel R .root g)\n        (fun z' => B.l g (qRun R t h .root ⟨g, z'⟩) =\n          qRun R t h .left ⟨G.l g, (qF A R).l g z'⟩)\n        (fun a => t.nl ⟨g, a⟩) q\n  nr z := by\n    cases z with\n    | mk g q =>\n      exact @Quot.ind _ (qRel R .root g)\n        (fun z' => B.r g (qRun R t h .root ⟨g, z'⟩) =\n          qRun R t h .right ⟨G.r g, (qF A R).r g z'⟩)\n        (fun a => t.nr ⟨g, a⟩) q\n\ndef liftQ (R : Pred (pairCtx A)) (f : Sec (arr A B)) (h : Ent topF (respect R f)) :\n    Sec (arr (qF A R) B) :=\n  lam (qRec R (body f) (fun w g x y e => h w ⟨⟨g, x⟩, y⟩ True.intro w (.refl w) e))\n\nprivate theorem betaSem (t : Sec (pull B (drop A))) (a : Sec A) :\n    ap (lam t) a = subT t (ins a) := by\n  apply secExt\n  intro w\n  cases w <;> intro g <;> rfl\n\nprivate theorem liftIotaSem (R : Pred (pairCtx A)) (f : Sec (arr A B))\n    (h : Ent topF (respect R f)) (a : Sec A) : ap (liftQ R f h) (mkQ R a) = ap f a := by\n  apply secExt\n  intro w\n  cases w <;> intro g <;> rfl\n\nprivate theorem liftCongSem (R : Pred (pairCtx A)) {f g : Sec (arr A B)}\n    (h : Ent topF (respect R f)) (k : Ent topF (respect R g)) (e : f = g) :\n    liftQ R f h = liftQ R g k := by\n  cases e\n  rfl\n\nprivate theorem qIndSem (R : Pred (pairCtx A)) {U : Pred G} {P : Pred (extend (qF A R))}\n    (d : Ent (pullP U (drop A)) (pullP P (mark R))) : Ent U (allF P) := by\n  intro w g h v k q\n  exact @Quot.ind _ (qRel R v (resD G k g))\n    (fun z => P.run v ⟨resD G k g, z⟩)\n    (fun a => d v ⟨resD G k g, a⟩ (predNat U k g h)) q\n\ndef castSec (e : A = B) (t : Sec A) : Sec B := e ▸ t\n\ninductive J where\n  | ty {G : Diagram} (A : Fam G)\n  | tm {G : Diagram} {A : Fam G} (t : Sec A)\n  | sub {G H : Diagram} (s : Mor H G)\n  | fm {G : Diagram} (P : Pred G)\n  | pr {G : Diagram} (U P : Pred G)\n  | de {G : Diagram} {A : Fam G} (s t : Sec A)\n  | fe {G : Diagram} (P Q : Pred G)\n  | te {G : Diagram} (A B : Fam G)\n\ninductive HasType : J → Type 1 where\n  | tBool {G : Diagram} : HasType (.ty (boolF G))\n  | tProp {G : Diagram} : HasType (.ty (propF G))\n  | tArr {G : Diagram} {A B : Fam G} :\n      HasType (.ty A) → HasType (.ty B) → HasType (.ty (arr A B))\n  | tQuot {G : Diagram} {A : Fam G} {R : Pred (pairCtx A)} :\n      HasType (.ty A) → HasType (.fm R) → HasType (.ty (qF A R))\n  | tSub {G H : Diagram} {A : Fam G} {s : Mor H G} :\n      HasType (.ty A) → HasType (.sub s) → HasType (.ty (pull A s))\n  | sId {G : Diagram} : HasType (.sub (ident G))\n  | sComp {G H K : Diagram} {s : Mor H G} {t : Mor K H} :\n      HasType (.sub s) → HasType (.sub t) → HasType (.sub (comp s t))\n  | sDrop {G : Diagram} {A : Fam G} : HasType (.ty A) → HasType (.sub (drop A))\n  | sIns {G : Diagram} {A : Fam G} {t : Sec A} : HasType (.tm t) → HasType (.sub (ins t))\n  | sMark {G : Diagram} {A : Fam G} {R : Pred (pairCtx A)} :\n      HasType (.ty A) → HasType (.fm R) → HasType (.sub (mark R))\n  | vZero {G : Diagram} {A : Fam G} : HasType (.ty A) → HasType (.tm (vz A))\n  | vSub {G H : Diagram} {A : Fam G} {t : Sec A} {s : Mor H G} :\n      HasType (.tm t) → HasType (.sub s) → HasType (.tm (subT t s))\n  | vLit {G : Diagram} (b : Bool) : HasType (.tm (lit (G := G) b))\n  | vBool {G : Diagram} {A : Fam G} {c : Sec (boolF G)} {t f : Sec A} :\n      HasType (.tm c) → HasType (.tm t) → HasType (.tm f) → HasType (.tm (branch c t f))\n  | vLam {G : Diagram} {A B : Fam G} {t : Sec (pull B (drop A))} :\n      HasType (.ty A) → HasType (.ty B) → HasType (.tm t) → HasType (.tm (lam t))\n  | vAp {G : Diagram} {A B : Fam G} {f : Sec (arr A B)} {t : Sec A} :\n      HasType (.tm f) → HasType (.tm t) → HasType (.tm (ap f t))\n  | vMk {G : Diagram} {A : Fam G} {R : Pred (pairCtx A)} {t : Sec A} :\n      HasType (.fm R) → HasType (.tm t) → HasType (.tm (mkQ R t))\n  | vMkAlong {G H : Diagram} {A : Fam G} (s : Mor H G) (R : Pred (pairCtx A))\n      {t : Sec (pull A s)} :\n      HasType (.sub s) → HasType (.fm R) → HasType (.tm t) → HasType (.tm (mkAlong s R t))\n  | vLift {G : Diagram} {A B : Fam G} {R : Pred (pairCtx A)} {f : Sec (arr A B)}\n      (h : Ent topF (respect R f)) : HasType (.fm R) → HasType (.tm f) →\n      HasType (.pr topF (respect R f)) → HasType (.tm (liftQ R f h))\n  | vConv {G : Diagram} {A B : Fam G} {t : Sec A} (h : A = B) :\n      HasType (.te A B) → HasType (.tm t) → HasType (.tm (castSec h t))\n  | fTop {G : Diagram} : HasType (.fm (topF (G := G)))\n  | fBot {G : Diagram} : HasType (.fm (botF (G := G)))\n  | fSlot (i : Nat) : HasType (.fm (pv i))\n  | fAtom {G : Diagram} {t : Sec (propF G)} : HasType (.tm t) → HasType (.fm (atom t))\n  | fEq {G : Diagram} {A : Fam G} {s t : Sec A} :\n      HasType (.tm s) → HasType (.tm t) → HasType (.fm (eqF s t))\n  | fAnd {G : Diagram} {P Q : Pred G} : HasType (.fm P) → HasType (.fm Q) → HasType (.fm (andF P Q))\n  | fOr {G : Diagram} {P Q : Pred G} : HasType (.fm P) → HasType (.fm Q) → HasType (.fm (orF P Q))\n  | fImp {G : Diagram} {P Q : Pred G} : HasType (.fm P) → HasType (.fm Q) → HasType (.fm (impF P Q))\n  | fAll {G : Diagram} {A : Fam G} {P : Pred (extend A)} :\n      HasType (.ty A) → HasType (.fm P) → HasType (.fm (allF P))\n  | fEx {G : Diagram} {A : Fam G} {P : Pred (extend A)} :\n      HasType (.ty A) → HasType (.fm P) → HasType (.fm (exF P))\n  | fSub {G H : Diagram} {P : Pred G} {s : Mor H G} :\n      HasType (.fm P) → HasType (.sub s) → HasType (.fm (pullP P s))\n  | pHyp {G : Diagram} {P : Pred G} : HasType (.fm P) → HasType (.pr P P)\n  | pTop {G : Diagram} {U : Pred G} : HasType (.fm U) → HasType (.pr U topF)\n  | pFalse {G : Diagram} {U P : Pred G} : HasType (.pr U botF) → HasType (.fm P) → HasType (.pr U P)\n  | pAnd {G : Diagram} {U P Q : Pred G} :\n      HasType (.pr U P) → HasType (.pr U Q) → HasType (.pr U (andF P Q))\n  | pAndL {G : Diagram} {U P Q : Pred G} : HasType (.pr U (andF P Q)) → HasType (.pr U P)\n  | pAndR {G : Diagram} {U P Q : Pred G} : HasType (.pr U (andF P Q)) → HasType (.pr U Q)\n  | pOrL {G : Diagram} {U P Q : Pred G} : HasType (.pr U P) → HasType (.fm Q) → HasType (.pr U (orF P Q))\n  | pOrR {G : Diagram} {U P Q : Pred G} : HasType (.fm P) → HasType (.pr U Q) → HasType (.pr U (orF P Q))\n  | pOrE {G : Diagram} {U P Q S : Pred G} : HasType (.pr U (orF P Q)) →\n      HasType (.pr (andF U P) S) → HasType (.pr (andF U Q) S) → HasType (.pr U S)\n  | pImpI {G : Diagram} {U P Q : Pred G} : HasType (.pr (andF U P) Q) → HasType (.pr U (impF P Q))\n  | pImpE {G : Diagram} {U P Q : Pred G} :\n      HasType (.pr U (impF P Q)) → HasType (.pr U P) → HasType (.pr U Q)\n  | pAllI {G : Diagram} {A : Fam G} {U : Pred G} {P : Pred (extend A)} :\n      HasType (.ty A) → HasType (.pr (pullP U (drop A)) P) → HasType (.pr U (allF P))\n  | pAllE {G : Diagram} {A : Fam G} {U : Pred G} {P : Pred (extend A)} (t : Sec A) :\n      HasType (.pr U (allF P)) → HasType (.tm t) → HasType (.pr U (pullP P (ins t)))\n  | pExI {G H : Diagram} {A : Fam G} {U : Pred H} {P : Pred (extend A)}\n      (s : Mor H G) (t : Sec (pull A s)) : HasType (.sub s) → HasType (.tm t) → HasType (.fm P) →\n      HasType (.pr U (pullP P (snoc s t))) → HasType (.pr U (pullP (exF P) s))\n  | pExE {G : Diagram} {A : Fam G} {U Q : Pred G} {P : Pred (extend A)} :\n      HasType (.pr U (exF P)) → HasType (.pr (andF (pullP U (drop A)) P) (pullP Q (drop A))) →\n      HasType (.pr U Q)\n  | pRefl {G : Diagram} {A : Fam G} {U : Pred G} {t : Sec A} :\n      HasType (.tm t) → HasType (.pr U (eqF t t))\n  | pSub {G H : Diagram} {U P : Pred G} {s : Mor H G} :\n      HasType (.sub s) → HasType (.pr U P) → HasType (.pr (pullP U s) (pullP P s))\n  | pConv {G : Diagram} {U P Q : Pred G} :\n      HasType (.fe P Q) → HasType (.pr U P) → HasType (.pr U Q)\n  | pQSound {G : Diagram} {A : Fam G} {R : Pred (pairCtx A)} :\n      HasType (.ty A) → HasType (.fm R) → HasType (.pr R (eqF (mark1 R) (mark2 R)))\n  | pQInd {G : Diagram} {A : Fam G} {U : Pred G} (R : Pred (pairCtx A)) {P : Pred (extend (qF A R))} :\n      HasType (.ty A) → HasType (.fm R) → HasType (.fm P) →\n      HasType (.pr (pullP U (drop A)) (pullP P (mark R))) → HasType (.pr U (allF P))\n  | eRefl {G : Diagram} {A : Fam G} {t : Sec A} : HasType (.tm t) → HasType (.de t t)\n  | eSym {G : Diagram} {A : Fam G} {s t : Sec A} : HasType (.de s t) → HasType (.de t s)\n  | eTrans {G : Diagram} {A : Fam G} {s t u : Sec A} :\n      HasType (.de s t) → HasType (.de t u) → HasType (.de s u)\n  | eLam {G : Diagram} {A B : Fam G} {s t : Sec (pull B (drop A))} :\n      HasType (.de s t) → HasType (.de (lam s) (lam t))\n  | eAp {G : Diagram} {A B : Fam G} {f g : Sec (arr A B)} {s t : Sec A} :\n      HasType (.de f g) → HasType (.de s t) → HasType (.de (ap f s) (ap g t))\n  | eSub {G H : Diagram} {A : Fam G} (s : Mor H G) {t u : Sec A} :\n      HasType (.sub s) → HasType (.de t u) → HasType (.de (subT t s) (subT u s))\n  | eBool {G : Diagram} {A : Fam G} {c d : Sec (boolF G)} {t u f g : Sec A} :\n      HasType (.de c d) → HasType (.de t u) → HasType (.de f g) →\n      HasType (.de (branch c t f) (branch d u g))\n  | eMk {G : Diagram} {A : Fam G} (R : Pred (pairCtx A)) {t u : Sec A} :\n      HasType (.fm R) → HasType (.de t u) → HasType (.de (mkQ R t) (mkQ R u))\n  | eMkAlong {G H : Diagram} {A : Fam G} (s : Mor H G) (R : Pred (pairCtx A)) {t u : Sec (pull A s)} :\n      HasType (.sub s) → HasType (.fm R) → HasType (.de t u) →\n      HasType (.de (mkAlong s R t) (mkAlong s R u))\n  | eLift {G : Diagram} {A B : Fam G} (R : Pred (pairCtx A)) {f g : Sec (arr A B)}\n      (h : Ent topF (respect R f)) (k : Ent topF (respect R g)) :\n      HasType (.fm R) → HasType (.de f g) → HasType (.pr topF (respect R f)) →\n      HasType (.pr topF (respect R g)) → HasType (.de (liftQ R f h) (liftQ R g k))\n  | eCast {G : Diagram} {A B : Fam G} (h : A = B) {t u : Sec A} :\n      HasType (.te A B) → HasType (.de t u) → HasType (.de (castSec h t) (castSec h u))\n  | eBeta {G : Diagram} {A B : Fam G} (t : Sec (pull B (drop A))) (a : Sec A) :\n      HasType (.tm t) → HasType (.tm a) → HasType (.de (ap (lam t) a) (subT t (ins a)))\n  | eTrue {G : Diagram} {A : Fam G} {t f : Sec A} :\n      HasType (.tm t) → HasType (.tm f) → HasType (.de (branch (lit true) t f) t)\n  | eFalse {G : Diagram} {A : Fam G} {t f : Sec A} :\n      HasType (.tm t) → HasType (.tm f) → HasType (.de (branch (lit false) t f) f)\n  | eQIota {G : Diagram} {A B : Fam G} (R : Pred (pairCtx A)) (f : Sec (arr A B))\n      (h : Ent topF (respect R f)) (a : Sec A) : HasType (.fm R) → HasType (.tm f) →\n      HasType (.pr topF (respect R f)) → HasType (.tm a) → HasType (.de (ap (liftQ R f h) (mkQ R a)) (ap f a))\n  | efRefl {G : Diagram} {P : Pred G} : HasType (.fm P) → HasType (.fe P P)\n  | efSym {G : Diagram} {P Q : Pred G} : HasType (.fe P Q) → HasType (.fe Q P)\n  | efTrans {G : Diagram} {P Q S : Pred G} : HasType (.fe P Q) → HasType (.fe Q S) → HasType (.fe P S)\n  | efAtom {G : Diagram} {s t : Sec (propF G)} : HasType (.de s t) → HasType (.fe (atom s) (atom t))\n  | efEq {G : Diagram} {A : Fam G} {s t u v : Sec A} :\n      HasType (.de s t) → HasType (.de u v) → HasType (.fe (eqF s u) (eqF t v))\n  | efAnd {G : Diagram} {P Q S T : Pred G} :\n      HasType (.fe P Q) → HasType (.fe S T) → HasType (.fe (andF P S) (andF Q T))\n  | efOr {G : Diagram} {P Q S T : Pred G} :\n      HasType (.fe P Q) → HasType (.fe S T) → HasType (.fe (orF P S) (orF Q T))\n  | efImp {G : Diagram} {P Q S T : Pred G} :\n      HasType (.fe P Q) → HasType (.fe S T) → HasType (.fe (impF P S) (impF Q T))\n  | efAll {G : Diagram} {A : Fam G} {P Q : Pred (extend A)} :\n      HasType (.ty A) → HasType (.fe P Q) → HasType (.fe (allF P) (allF Q))\n  | efEx {G : Diagram} {A : Fam G} {P Q : Pred (extend A)} :\n      HasType (.ty A) → HasType (.fe P Q) → HasType (.fe (exF P) (exF Q))\n  | efSub {G H : Diagram} (s : Mor H G) {P Q : Pred G} :\n      HasType (.sub s) → HasType (.fe P Q) → HasType (.fe (pullP P s) (pullP Q s))\n  | etRefl {G : Diagram} {A : Fam G} : HasType (.ty A) → HasType (.te A A)\n  | etSym {G : Diagram} {A B : Fam G} : HasType (.te A B) → HasType (.te B A)\n  | etTrans {G : Diagram} {A B C : Fam G} : HasType (.te A B) → HasType (.te B C) → HasType (.te A C)\n  | etArr {G : Diagram} {A B C D : Fam G} :\n      HasType (.te A B) → HasType (.te C D) → HasType (.te (arr A C) (arr B D))\n  | etQuot {G : Diagram} (A : Fam G) {R S : Pred (pairCtx A)} :\n      HasType (.ty A) → HasType (.fe R S) → HasType (.te (qF A R) (qF A S))\n  | etSub {G H : Diagram} (s : Mor H G) {A B : Fam G} :\n      HasType (.sub s) → HasType (.te A B) → HasType (.te (pull A s) (pull B s))\n\nabbrev DT (A : Fam G) := HasType (.ty A)\nabbrev Formula (P : Pred G) := HasType (.fm P)\n\ndef Natural (t : Sec A) : Prop := ∀ {u v : World} (k : Reach u v) (g : G.X u),\n  resF A k g (t.run u g) = t.run v (resD G k g)\n\ndef Valid : J → Prop\n  | .tm t => Natural t\n  | .pr U P => Ent U P\n  | .de s t => s = t\n  | .fe P Q => P = Q\n  | .te A B => A = B\n  | _ => True\n\nuniverse u v w z\n\nprivate theorem cong2 {S : Sort u} {T : Sort v} {V : Sort w} (f : S → T → V)\n    {a b : S} {c d : T} (h : a = b) (k : c = d) : f a c = f b d := by\n  cases h\n  cases k\n  rfl\n\nprivate theorem cong3 {S : Sort u} {T : Sort v} {V : Sort w} {W : Sort z} (f : S → T → V → W)\n    {a b : S} {c d : T} {e g : V} (h : a = b) (k : c = d) (l : e = g) : f a c e = f b d g := by\n  cases h\n  cases k\n  cases l\n  rfl\n\nprivate theorem entConv {U P Q : Pred G} (e : P = Q) (h : Ent U P) : Ent U Q := e ▸ h\n\ntheorem joint_sound {j : J} (d : HasType j) : Valid j :=\n  match d with\n  | .tBool => True.intro\n  | .tProp => True.intro\n  | .tArr _ _ => True.intro\n  | .tQuot _ _ => True.intro\n  | .tSub _ _ => True.intro\n  | .sId => True.intro\n  | .sComp _ _ => True.intro\n  | .sDrop _ => True.intro\n  | .sIns _ => True.intro\n  | .sMark _ _ => True.intro\n  | .vZero _ => secNat _\n  | .vSub _ _ => secNat _\n  | .vLit _ => secNat _\n  | .vBool _ _ _ => secNat _\n  | .vLam _ _ _ => secNat _\n  | .vAp _ _ => secNat _\n  | .vMk _ _ => secNat _\n  | .vMkAlong _ _ _ _ _ => secNat _\n  | .vLift _ _ _ _ => secNat _\n  | .vConv _ _ _ => secNat _\n  | .fTop => True.intro\n  | .fBot => True.intro\n  | .fSlot _ => True.intro\n  | .fAtom _ => True.intro\n  | .fEq _ _ => True.intro\n  | .fAnd _ _ => True.intro\n  | .fOr _ _ => True.intro\n  | .fImp _ _ => True.intro\n  | .fAll _ _ => True.intro\n  | .fEx _ _ => True.intro\n  | .fSub _ _ => True.intro\n  | .pHyp _ => fun _ _ h => h\n  | .pTop _ => fun _ _ _ => True.intro\n  | .pFalse d _ => fun w g h => False.elim (joint_sound d w g h)\n  | .pAnd d e => fun w g h => ⟨joint_sound d w g h, joint_sound e w g h⟩\n  | .pAndL d => fun w g h => (joint_sound d w g h).1\n  | .pAndR d => fun w g h => (joint_sound d w g h).2\n  | .pOrL d _ => fun w g h => Or.inl (joint_sound d w g h)\n  | .pOrR _ d => fun w g h => Or.inr (joint_sound d w g h)\n  | .pOrE d e f => fun w g h => Or.elim (joint_sound d w g h)\n      (fun p => joint_sound e w g ⟨h, p⟩) (fun q => joint_sound f w g ⟨h, q⟩)\n  | .pImpI d => fun w g h v k p => joint_sound d v (resD _ k g) ⟨predNat _ k g h, p⟩\n  | .pImpE d e => fun w g h => joint_sound d w g h w (.refl w) (joint_sound e w g h)\n  | .pAllI _ d => fun w g h v k a => joint_sound d v ⟨resD _ k g, a⟩ (predNat _ k g h)\n  | .pAllE t d _ => fun w g h => joint_sound d w g h w (.refl w) (t.run w g)\n  | .pExI _ t _ _ _ d => fun w g h => ⟨t.run w g, joint_sound d w g h⟩\n  | .pExE d e => fun w g h => Exists.elim (joint_sound d w g h)\n      (fun a ha => joint_sound e w ⟨g, a⟩ ⟨h, ha⟩)\n  | .pRefl _ => fun _ _ _ => rfl\n  | .pSub _ d => fun w g h => joint_sound d w _ h\n  | .pConv e d => entConv (joint_sound e) (joint_sound d)\n  | .pQSound _ _ => fun _ _ e => Quot.sound e\n  | .pQInd R _ _ _ d => qIndSem R (joint_sound d)\n  | .eRefl _ => rfl\n  | .eSym e => Eq.symm (joint_sound e)\n  | .eTrans e f => Eq.trans (joint_sound e) (joint_sound f)\n  | .eLam e => congrArg lam (joint_sound e)\n  | .eAp e f => cong2 ap (joint_sound e) (joint_sound f)\n  | .eSub s _ e => congrArg (fun t => subT t s) (joint_sound e)\n  | .eBool e f g => cong3 branch (joint_sound e) (joint_sound f) (joint_sound g)\n  | .eMk R _ e => congrArg (mkQ R) (joint_sound e)\n  | .eMkAlong s R _ _ e => congrArg (mkAlong s R) (joint_sound e)\n  | .eLift R h k _ e _ _ => liftCongSem R h k (joint_sound e)\n  | .eCast h _ e => congrArg (castSec h) (joint_sound e)\n  | .eBeta t a _ _ => betaSem t a\n  | .eTrue _ _ => secExt (fun _ _ => rfl)\n  | .eFalse _ _ => secExt (fun _ _ => rfl)\n  | .eQIota R f h a _ _ _ _ => liftIotaSem R f h a\n  | .efRefl _ => rfl\n  | .efSym e => Eq.symm (joint_sound e)\n  | .efTrans e f => Eq.trans (joint_sound e) (joint_sound f)\n  | .efAtom e => congrArg atom (joint_sound e)\n  | .efEq e f => cong2 eqF (joint_sound e) (joint_sound f)\n  | .efAnd e f => cong2 andF (joint_sound e) (joint_sound f)\n  | .efOr e f => cong2 orF (joint_sound e) (joint_sound f)\n  | .efImp e f => cong2 impF (joint_sound e) (joint_sound f)\n  | .efAll _ e => congrArg allF (joint_sound e)\n  | .efEx _ e => congrArg exF (joint_sound e)\n  | .efSub s _ e => congrArg (fun P => pullP P s) (joint_sound e)\n  | .etRefl _ => rfl\n  | .etSym e => Eq.symm (joint_sound e)\n  | .etTrans e f => Eq.trans (joint_sound e) (joint_sound f)\n  | .etArr e f => cong2 arr (joint_sound e) (joint_sound f)\n  | .etQuot A _ e => congrArg (qF A) (joint_sound e)\n  | .etSub s _ e => congrArg (fun A => pull A s) (joint_sound e)\ntermination_by structural d\n\ntheorem hasType_sound {j : J} (d : HasType j) : Valid j := joint_sound d\n\ninductive EqGoal where\n  | data {G : Diagram} {A : Fam G} (s t : Sec A)\n  | formula {G : Diagram} (P Q : Pred G)\n  | typeEq {G : Diagram} (A B : Fam G)\n  | proof {G : Diagram} {U P : Pred G} (s t : HasType (.pr U P))\n\ninductive DefEq : EqGoal → Prop where\n  | data {G : Diagram} {A : Fam G} {s t : Sec A} :\n      HasType (.tm s) → HasType (.tm t) → HasType (.de s t) → DefEq (.data s t)\n  | formula {G : Diagram} {P Q : Pred G} : HasType (.fe P Q) → DefEq (.formula P Q)\n  | typeEq {G : Diagram} {A B : Fam G} : HasType (.te A B) → DefEq (.typeEq A B)\n  | proofIrrel {G : Diagram} {U P : Pred G} (s t : HasType (.pr U P)) : DefEq (.proof s t)\n\ndef EqValid : EqGoal → Prop\n  | .data s t => s = t\n  | .formula P Q => P = Q\n  | .typeEq A B => A = B\n  | .proof s t => ∀ w g h, hasType_sound s w g h = hasType_sound t w g h\n\ntheorem defEq_sound {j : EqGoal} (d : DefEq j) : EqValid j :=\n  match d with\n  | .data _ _ e => hasType_sound e\n  | .formula e => hasType_sound e\n  | .typeEq e => hasType_sound e\n  | .proofIrrel _ _ => fun _ _ _ => rfl\n\n/- One proposition binder; the two relation arguments are Bool variables. -/\ndef emptyD : Diagram := ⟨fun _ => Unit, fun _ => (), fun _ => ()⟩\nabbrev PA := propF emptyD\nabbrev PG := extend PA\nabbrev BA := boolF PG\nabbrev BW := pull BA (drop BA)\n\ndef p0 : Pred PG := atom (vz PA)\n\ndef diacRel : Pred (pairCtx BA) :=\n  orF (eqF (subT (vz BA) (fstM BA)) (vz BW))\n    (pullP (pullP p0 (drop BA)) (fstM BA))\n\ndef baTy : DT BA := .tBool\ndef bwTy : DT BW := .tSub baTy (.sDrop baTy)\ndef p0Form : Formula p0 := .fAtom (.vZero (.tProp (G := emptyD)))\n\ndef diacRelForm : Formula diacRel :=\n  .fOr (.fEq (.vSub (.vZero baTy) (.sDrop bwTy)) (.vZero bwTy))\n       (.fSub (.fSub p0Form (.sDrop baTy)) (.sDrop bwTy))\n\nabbrev QA := qF BA diacRel\nabbrev SB := pull BA (drop QA)\n\ndef qaTy : DT QA := .tQuot baTy diacRelForm\ndef sbTy : DT SB := .tSub baTy (.sDrop qaTy)\n\ndef surjBase : Mor (extend SB) PG := comp (drop QA) (drop SB)\n\ndef surjEq : Pred (extend SB) :=\n  eqF (mkAlong surjBase diacRel (vz SB)) (subT (vz QA) (drop SB))\n\ndef surjEqForm : Formula surjEq :=\n  .fEq (.vMkAlong surjBase diacRel (.sComp (.sDrop qaTy) (.sDrop sbTy)) diacRelForm (.vZero sbTy))\n       (.vSub (.vZero qaTy) (.sDrop sbTy))\n\ndef surjLocal : Pred (extend QA) := exF surjEq\n\ndef DiacSurj : Pred emptyD := allF (allF surjLocal)\n\nprivate def markProof : HasType (.sub (mark diacRel)) := .sMark baTy diacRelForm\nprivate def witnessB : Sec (pull SB (mark diacRel)) := vz BA\n\nprivate def onMk : HasType (.pr topF (pullP surjLocal (mark diacRel))) :=\n  .pExI (P := surjEq) (mark diacRel) witnessB markProof (.vZero baTy) surjEqForm\n    (.pRefl (.vSub (.vZero qaTy) markProof))\n\ndef diaconescu_surj_derivable : HasType (.pr topF DiacSurj) :=\n  .pAllI (A := PA) .tProp\n    (.pQInd diacRel (P := surjLocal) baTy diacRelForm (.fEx sbTy surjEqForm) onMk)\n\ndef EM : Pred emptyD := allF (orF p0 (notF p0))\ndef WLEM : Pred emptyD := allF (orF (notF p0) (notF (notF p0)))\n\ndef boolTrue : Pred (extend BA) := eqF (vz BA) (lit true)\ndef boolP : Pred (extend BA) := pullP p0 (drop BA)\ndef BoolComp : Pred emptyD := allF (exF (andF (impF boolTrue boolP) (impF boolP boolTrue)))\n\ndef splitOpen : Open :=\n  ⟨fun w => match w with | .root => False | .left => True | .right => False,\n    fun h => False.elim h, fun h => h⟩\n\ntheorem no_EM (d : HasType (.pr topF EM)) : False := by\n  have h := hasType_sound d .root () True.intro .root (.refl .root) splitOpen\n  exact Or.elim h (fun p => p) (fun n => n .left .goL True.intro)\n\ntheorem no_WLEM (d : HasType (.pr topF WLEM)) : False := by\n  have h := hasType_sound d .root () True.intro .root (.refl .root) splitOpen\n  refine Or.elim h (fun n => n .left .goL True.intro) ?_\n  intro nn\n  apply nn .right .goR\n  intro v k p\n  cases k\n  exact p\n\ntheorem no_BoolComp (d : HasType (.pr topF BoolComp)) : False := by\n  have h := hasType_sound d .root () True.intro .root (.refl .root) splitOpen\n  cases h with\n  | intro b hb =>\n    cases b with\n    | false =>\n      have e : false = true := hb.2 .left .goL True.intro\n      cases e\n    | true => exact hb.1 .root (.refl .root) rfl\n\nprivate theorem diacSeparates (w : World) (g : PG.X w) (h : p0.run w g → False) :\n    Quot.mk (qRel diacRel w g) false ≠ Quot.mk (qRel diacRel w g) true := by\n  let f : Quot (qRel diacRel w g) → Bool := Quot.lift (fun b => b)\n    (fun _ _ e => Or.elim e (fun p => p) (fun p => False.elim (h p)))\n  intro e\n  have bad : false = true := congrArg f e\n  cases bad\n\ntheorem split_collapses_left :\n    Quot.mk (qRel diacRel .left ⟨(), splitOpen.truth .left⟩) false =\n    Quot.mk (qRel diacRel .left ⟨(), splitOpen.truth .left⟩) true :=\n  Quot.sound (Or.inr True.intro)\n\ntheorem split_separates_root :\n    Quot.mk (qRel diacRel .root ⟨(), splitOpen⟩) false ≠\n    Quot.mk (qRel diacRel .root ⟨(), splitOpen⟩) true :=\n  diacSeparates .root ⟨(), splitOpen⟩ (fun h => h)\n\ntheorem split_separates_right :\n    Quot.mk (qRel diacRel .right ⟨(), splitOpen.truth .right⟩) false ≠\n    Quot.mk (qRel diacRel .right ⟨(), splitOpen.truth .right⟩) true :=\n  diacSeparates .right ⟨(), splitOpen.truth .right⟩ (fun h => h)\n\nend ForkPacket\n\n#print axioms ForkPacket.joint_sound\n#print axioms ForkPacket.hasType_sound\n#print axioms ForkPacket.defEq_sound\n#print axioms ForkPacket.diaconescu_surj_derivable\n#print axioms ForkPacket.split_collapses_left\n#print axioms ForkPacket.split_separates_root\n#print axioms ForkPacket.split_separates_right\n#print axioms ForkPacket.no_EM\n#print axioms ForkPacket.no_WLEM\n#print axioms ForkPacket.no_BoolComp\n"
  },
  "receipt": {
    "provider": "openai",
    "response_id": "resp_0097c7bcfefb0585006b017722fe6087d2b63ef312c6cf47d7",
    "model": "gpt-6.2-sol",
    "requested_model": "gpt-6.2-sol",
    "reasoning_effort": "xhigh",
    "max_output_tokens": 64000,
    "status": "completed",
    "elapsed_seconds": 406.041,
    "elapsed_ms": 406040.84,
    "usage": {
      "input_tokens": 2817,
      "input_tokens_details": {
        "cached_tokens": 0,
        "cache_write_tokens": 2814,
        "cache_write_tokens_details": {
          "ttl_12h_tokens": 0,
          "ttl_30m_tokens": 2814
        }
      },
      "output_tokens": 36510,
      "output_tokens_details": {
        "reasoning_tokens": 20461
      },
      "total_tokens": 39327
    },
    "schema_json_parsed": true
  },
  "host_verifications": {
    "host_lean4331_receipt.json": {
      "AuthorityEffect": "None",
      "compiler": "C:\\Users\\a343o\\source\\repos\\.elan\\toolchains\\leanprover--lean4---v4.33.1\\bin\\lean.exe",
      "lean_version": "4.33.1",
      "candidate_file": "fugu\\runs\\owe200_s2_openai_gpt62_sol\\Candidate.lean",
      "exit_code": 0,
      "forbidden_source_tokens": [],
      "choice_axiom_leaks": [],
      "sorry_ax_detected": false,
      "axiom_audit_lines": [
        "'ForkPacket.joint_sound' depends on axioms: [propext, Quot.sound]",
        "'ForkPacket.hasType_sound' depends on axioms: [propext, Quot.sound]",
        "'ForkPacket.defEq_sound' depends on axioms: [propext, Quot.sound]",
        "'ForkPacket.diaconescu_surj_derivable' depends on axioms: [Quot.sound]",
        "'ForkPacket.split_collapses_left' depends on axioms: [Quot.sound]",
        "'ForkPacket.split_separates_root' does not depend on any axioms",
        "'ForkPacket.split_separates_right' does not depend on any axioms",
        "'ForkPacket.no_EM' depends on axioms: [propext, Quot.sound]",
        "'ForkPacket.no_WLEM' depends on axioms: [propext, Quot.sound]",
        "'ForkPacket.no_BoolComp' depends on axioms: [propext, Quot.sound]"
      ],
      "status": "PASS",
      "compiler_output": "fugu\\runs\\owe200_s2_openai_gpt62_sol\\Candidate.lean:643:20: warning: Variable name `w` is not explicitly referenced.\n\nHint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:\n  [apply] _w\n\nNote: This linter can be disabled with `set_option linter.unusedVariables false`\nfugu\\runs\\owe200_s2_openai_gpt62_sol\\Candidate.lean:645:22: warning: Variable name `w` is not explicitly referenced.\n\nHint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:\n  [apply] _w\n\nNote: This linter can be disabled with `set_option linter.unusedVariables false`\nfugu\\runs\\owe200_s2_openai_gpt62_sol\\Candidate.lean:651:23: warning: Variable name `g` is not explicitly referenced.\n\nHint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:\n  [apply] _g\n\nNote: This linter can be disabled with `set_option linter.unusedVariables false`\n'ForkPacket.joint_sound' depends on axioms: [propext, Quot.sound]\n'ForkPacket.hasType_sound' depends on axioms: [propext, Quot.sound]\n'ForkPacket.defEq_sound' depends on axioms: [propext, Quot.sound]\n'ForkPacket.diaconescu_surj_derivable' depends on axioms: [Quot.sound]\n'ForkPacket.split_collapses_left' depends on axioms: [Quot.sound]\n'ForkPacket.split_separates_root' does not depend on any axioms\n'ForkPacket.split_separates_right' does not depend on any axioms\n'ForkPacket.no_EM' depends on axioms: [propext, Quot.sound]\n'ForkPacket.no_WLEM' depends on axioms: [propext, Quot.sound]\n'ForkPacket.no_BoolComp' depends on axioms: [propext, Quot.sound]"
    }
  }
}
````
<!-- PFP_RECORD_JSON_END -->
