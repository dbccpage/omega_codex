# Operads master dictionary

**Scope:** Omega Engine and Anomalon rebuilding vocabulary. **AuthorityEffect:** None.
This document is a descriptive and design dictionary, not an executable contract,
a grant of authority, or evidence that a proposed structure has been implemented.
The Anomalon guarded multicategory is catalogued separately below; shared vocabulary does not identify it with the Omega implementations.

## Sources and precedence

This dictionary combines `omega_engine_operads/skill_operad/_docs/OWNERSHIP.md`
and `SEMANTICS_MAP.md` at `be71ab77068b2cc21a1ae38bedc0ea6c3fc7bd3b`.
Both mark themselves historical and distinguish the executable tree from the
old `.agents/operad/` path. Historical counts and names below describe that
snapshot, not a fresh census. The contract inventory comes from the ten twins at
`9a75d93d6218d4015aa8351ecc3fe78a501225a8`; their data is preserved in
[omega_operads_contracts.py](omega_operads_contracts.py). For the broader
landscape and its evidence boundaries see [the ANA-054 paper](../paper.md).
The pattern catalog examined is `omega_engine_operads/patterns` at
`f145af012a54fa7033cf56e1d41a989f48430b12`. If a source or implementation
changes, recheck its claims against that revision; this dictionary does not
supersede executable behavior or promote an observation to a theorem.

## Definition and relational variables

An **operad**, in the mathematical sense, organizes operations with multiple
inputs and one output, substitution of operations into compatible inputs, units,
and laws relating iterated substitution. A **coloured** version associates a
type (colour) to each input and output. A planar or non-symmetric version keeps
input slots ordered and has no required permutation action. An abstract operad
is more than a list of operations, a graph, a registry, or an operator: its
composition and unit operations and their laws must be specified in the stated
setting. In the skill estate, the appropriate historical operational description
is a **coloured non-symmetric multicategory**, with partial, typed substitution;
not every surface named operad supplies all the laws of an abstract operad.

| Variable / relation | Meaning and condition |
| --- | --- |
| `C`, colour | Set of input/output sorts in a particular structure. A shared label alone does not identify objects or implementations. |
| `P(c1,...,cn;c)` | Operations with ordered input colours `c1,...,cn` and output colour `c`; `n` may be zero if the particular implementation supports nullary operations. |
| `op_id`, name, owner, version | Stable identity, human label, responsible component and revision. Equal signatures do not establish identical behavior. |
| `source_colours`, `target_colour`, `arity` | Ordered inputs, one output, and input count; `arity = len(source_colours)`. |
| `B ∘ᵢ A`, slot `i` | Substitute A in B's slot i when A's output matches that slot and the applicable policy and implementation permit it. The input list is `B.inputs[:i] + A.inputs + B.inputs[i+1:]`; output remains B's output. Indices here are zero-based. |
| `identity_c` | Unit of colour c, normally `(c) → c`. Unit existence and the left/right unit laws are separate claims. |
| associativity | Compatible nested or disjoint substitutions agree in the form required by the structure, accounting for shifted slot indices. A statement, a test and a proof have different evidential force. |
| symmetry / equivariance | A symmetric operad additionally specifies permutation actions and their compatibility with composition; a routing permutation or a flag alone does not establish these laws. |
| `invocation` | Historical skill grading: `entry` or `discipline`; missing metadata is unknown, not discipline. The stated corpus rule permits an entry to invoke disciplines, not another entry; disciplines may invoke each other. Colour matching alone does not establish a permitted workflow. |
| `terms`, `holds_on`, `supplies_terms` | Terms are what must hold between parties for a result to count. `holds_on` lists terms; `supplies_terms` links the source of terms to a result. Do not infer shared terms from matching labels. |
| `residual_effect`, residual, obligation | What remains or is claimed about it. Default `unknown`; `exact` is reserved for identities in the historical skill policy; `contractive` requires an independent certificate path. Keep claims separate from unverified obligations. |
| receipt, witness, provenance | A receipt records what was checked against terms; a witness and source revision identify evidence and its scope. A diagnostic scalar, label, count, hash shape, or validation result alone does not grant authority. |
| refusal | A typed outcome for an invalid operation. Historical examples include `IllTypedCompositionRefusal`, `MissingColourRefusal`, and `NonMonotoneResidualRefusal`; their availability and triggers depend on the implementation. |
| `kind`, `type`, status, evidence | Kind says what a record is (for example module contract or pattern); type specifies the relevant structural or data type; status and evidence describe the claim's maturity and support. These axes are independent. |

## Kinds and types: do not collapse namesakes

| Structure or surface | Type / kind | Boundary |
| --- | --- | --- |
| Classical symmetric operad | Abstract mathematical structure: operations, composition, units and symmetric-group actions with associativity, unit and equivariance laws. | The government contract cited by the ANA-054 paper is a ShapeOnly, mathematical-WIP description, not a runtime or proof. |
| Planar coloured operad / multicategory | Ordered, coloured, multi-input operations and typed substitution. | No permutation action is implied; an implementation may provide only a partial presentation or some laws. |
| Moscow Lean construction | Concrete coloured planar trees and partial grafting. | ANA-054 reports kernel-checked construction-specific results, not an instance of a formal abstract operad interface or a symmetric operad. |
| Skill operad | Historical executable skill typing, substitution/lookup, residual and invocation surface. | `domain/planar.py` owns executable substitution; `domain/operad.py` is the strict symbolic aggregate; root `coloured_operad.py` owns the historical JSON registry and constructors. The two registry APIs are not equivalent. Associativity on the live historical workflow corpus remains open. |
| Rust general-theory structures | The ANA-054 paper inventories planar and symmetric coloured variants and other constructions. | Constructors and tests are not proofs; competing owners and links to other implementations remain unresolved. Consult the source revision before relying on a named variant. |
| Higher / ∞, cyclic, modular, cooperadic and algebraic variants | Distinct mathematical extensions or related structures, each requiring its own definitions and laws. | Their names are not evidence of an implementation or equivalence; the higher skill-garden refoundation is proposed design only. |
| Runtime operator | Typed runtime step. | An operator is not thereby an operad, and a candidate generator does not establish closure or generativity. |
| Pattern / anti-pattern | Catalog record describing a practice or hazard. | A prose pattern is not automatically an executable morphism, an independently certified contraction, or a proof of a duality law. |

## Further mathematical distinctions

These are classification vocabulary, not claims that every variant is present
or verified in this repository. A concrete definition must state its base
category, allowed arities, composition, symmetries and laws.

| Type | Distinguishing structure |
| --- | --- |
| Single-coloured | All slots and outputs have one sort; distinct arities still matter. |
| Coloured / many-sorted | Each slot and output carries a colour; substitution respects colours. |
| Non-symmetric / planar | Inputs are ordered; no symmetric-group action is required. |
| Symmetric | Permutations act on inputs and satisfy compatibility with composition. |
| Cyclic | Output and inputs participate in a compatible cyclic symmetry; the exact convention must be given. |
| Modular | Allows a graph-based composition including contraction of legs, subject to its genus and stability conventions. |
| Differential graded | Operations live in chain or cochain complexes and composition is compatible with the differential. |
| Topological / simplicial | Operation spaces carry topology or simplicial structure and structural maps respect it. |
| Enriched | Operation objects and structural maps live in a specified monoidal category, rather than merely sets. |
| Free / presented | A free construction is generated with no extra relations beyond its laws; a presentation imposes stated generators and relations. A registry of names alone is neither construction. |
| Algebra over an operad | An interpretation of the operad's operations on a carrier compatible with composition and units; it is not itself automatically the operad. |
| Cooperad | A dual notion organized by decomposition maps under suitable hypotheses; it is not established by calling an anti-pattern an anti-morphism. |
| Higher / ∞-operad | A homotopy-coherent notion whose precise model and coherence data must be stated. |

The same object can occupy several compatible rows: coloured, planar and
differential graded describe different axes. No taxonomy entry proves that an
engine object meets its laws.

## Historical skill colours

The source note names ten colours for its skill signatures. This vocabulary is
local to that surface; it is not an exhaustive ontology for every engine or
Anomalon structure. New colours require an inhabited, explicitly governed
extension rather than inference from a label.

| Colour | Typical carrier |
| --- | --- |
| `State` | Repository, worktree, ref or environment state |
| `Proof` | Proof term, derivation or step-truth assertion |
| `Paper` | Paper package, document source, AST or claim ledger |
| `Code` | Implementation, AST, solver module or schema |
| `Contract` | Governance or API boundary specification |
| `Receipt` | Evidence, CI report or manifest |
| `Ledger` | Claim queue, refusal store or issue entry |
| `Diagram` | Figure or graph artifact |
| `Audit` | Diagnostic, audit or escalation |
| `Post` | Public post or draft |

The patterns README additionally uses `Witness` and `Remediation` as pattern
vocabulary. It does not establish that they are colours of the historical
fixed-ten skill registry. Any bridge must specify its domain, codomain and owner.

## Contract inventory and ownership

The consolidated file retains ten records. Each has kind `rust_file_contract`,
status `active`, crate `omega_operads`, authority effect `none`, evidence ceiling
`LocalReplay`, and an `extends` relation to
`urn:omega:governance:base_contract:v1.0.0`. Each record also preserves its
contract ID, Rust binding, symbols, ownership and exclusions. These are module
contracts, not ten proven operads or a type classification of ten operads.

| Module | Contract concern / role |
| --- | --- |
| `estate` | Identifiers, lifecycle facets, operations and source provenance |
| `graph` | Workflow graph checking and execution-stage planning |
| `immune_guards` | Guard application via workflow-owned ports |
| `immune_ports` | Workflow-owned immune records and application ports |
| `lib` | Workflow/skill domain slices and refusals |
| `operad_runtime` | Bounded planar inventory terms and kernel normalization |
| `planar` | Workflow signatures and delegated substitution |
| `policy` | Policy record and danger-gate parameters |
| `skill_garden` | Nomination-only archival policy |
| `workflow` | Declared workflow validation and findings |

The historical package also assigns `Ok`/`Err` and aliases to `domain/errors.py`,
residual monoid to `domain/evidence.py`, common antibody definitions to
`domain/antibodies.py`, and HoTT-lite path metaphors to `domain/hott.py`.
The engine formal library is a separate surface. Compatibility modules and
aliases do not establish equivalence or discharge obligations.

## Evidence and limits carried forward

- Historical scalar `evidence_trace.json` rows, whether legacy or recorded, are
  diagnostic observations; they do not certify contractivity, equivalence,
  quotienting or promotion. Meta-skills were provisional at the source pin.
- Signature shape is necessary for typed substitution but insufficient for
  interchangeability, behavioral equivalence or deduplication. The historical
  `github` and `0-oe-commit` skills both have `[State] → State` signatures.
- The historical note reports incomplete invocation grading, only one declared
  composition edge, a stale equivariant registry flag and no current frontmatter
  declaration of equivariance. Those are snapshot observations, not current counts.
- The previous associativity witness depended on a deleted workflow operation;
  a replacement needs a supported triple. Zero checked cases do not establish a law.
- Historical bulk ingest is quarantined; inferred colours are unverified and
  residuals remain unknown. The signature JSON and composition-matrix layouts
  were not fully round-trip consistent. Thin skill shells do not establish soundness.
- Higher-operad refoundation and univalent skill minting were proposed design,
  not execution authority. Confidence alone does not mint a skill.
- The pattern README asserts universal contractivity and `A ∘ H = EMPTY`;
  treat these as aspirations requiring specified checkers and scoped witnesses,
  not as established laws. Patterns, anti-patterns and paired identifiers require
  individual review; matching numbers alone do not prove a dual relationship.

## Reconstruction obligations

For each proposed Omega Engine or Anomalon operad, record its owner, version,
kind, colours, operations, ordered signatures, composition domain, units,
symmetry, terms, residual policy, refusal behavior, evidence, and unresolved laws.
State whether a relation is a declaration, implementation, test, or proof. Bind
cross-system translations explicitly; do not infer interoperability from shared
names. Validate changes under their own terms and record the receipt and revision.

## Per-structure records and relocated patterns

The [operad encyclopedia](../../../omega_engine/moscow/operads/encyclopedia/operads/README.md) records each inspected core structure or named builder in a separate file whose name and body identify kind and type. The [pattern catalog](../../../omega_engine/moscow/operads/encyclopedia/patterns/README.md) has moved from `omega_engine_operads/patterns` to the Moscow encyclopedia. This is a scoped source inventory, not a repository-wide census or an interoperability proof.
