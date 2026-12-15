---
title: rules_registry
file_name: rules_registry.md
file_location: ~/anomalon/anomalon_kernel/.intelligence/
status: Crystallized
invariance_level: Tier 0
logic_system: Subobject Classifier (Ω)
substrate: Git-Hook
uros_mapping:
  - section: "Meta-Rules"
    uros: UROS-10
    role: "Self-Referential Governance"
  - section: "Structural Rules"
    uros: UROS-1
    role: "Physical Invariant Enforcement"
  - section: "Field Validation Rules"
    uros: UROS-9
    role: "Subobject Classifier / Truth Enforcement"
rules_count: 27
schema_version: "S=142"
section_count: 29
appendix_count: 2
row_count: 741
char_count: 28009
---

# Rules Registry — Anomalon Kernel
```jsonl
{"header": "rules_registry", "diamond_hardness": 10, "tier": "T0", "verification": "Sovereign Inversion scan + pre-commit hook", "rules_count": 27, "schema_version": "S=142"}
```

> **Status:** Crystallized | **Invariance Level:** Tier 0 | **Schema:** S=142
>
> This registry defines the structural invariants enforced across every file
> in the Anomalon Kernel. Violations trigger `ThermodynamicError` during the
> Sovereign Inversion scan.

---

## RULE 000: Rules Registry Bootstrap (Λ0)

```jsonl
{"rule_id": "000", "title": "Rules Registry Bootstrap", "scope": "SELF", "enforcement": "Existence", "diamond_hardness": 10, "tier": "T0", "lambda": "Λ0", "file_name": "rules_registry.md", "first_section": "Rules Registry — Anomalon Kernel", "appendix_inspection": true, "integrity_guardian": "rules-hunter"}
```

**Description:** The Rules Registry bootstraps itself from the vacuum. This rule
forces the existence of the registry file, its header, and its identity. Without
RULE 000, there is no ground on which other rules can stand.

Any being editing the registry MUST also inspect all appendices and alter their
contents if necessary to maintain consistency.

The **Rules Hunter** is the designated guardian of this file's structural integrity.
On every invocation, the Rules Hunter MUST verify the file's physical invariants
and record its Last-Recently-Used (LRU) timestamp at the bottom of the file.

**Constraint:**
1. `∃ rules_registry.md` — The file MUST exist
2. `header(rules_registry.md) ≠ ∅` — The file MUST have a Sovereign Header
3. `first_section.title == "Rules Registry — Anomalon Kernel"` — The first H1 MUST have this exact title
4. `∀edit ∈ Registry : inspect(appendices) ∧ update_if_necessary(appendices)` — Appendices MUST be inspected on every edit
5. `file_name(registry) == "rules_registry.md"` — The filename MUST NOT change between visits
6. `header.first_section == prev_visit.header.first_section` — The H1 title MUST NOT drift between visits
7. `rows(registry) == frontmatter.row_count` — Row count MUST match the recorded value (updated on each visit)
8. `|sections(registry)| == frontmatter.section_count` — Section (`##`) count MUST match the recorded value
9. `chars(registry) == frontmatter.char_count` — Character count MUST match the recorded value
10. `|appendices| == frontmatter.appendix_count` — Appendix count MUST match RULE 021
11. `∀section ∈ RuleSections : ∃jsonl_block(section)` — Every rule section MUST contain a JSONL metadata block
12. `∃LRU(registry) : format(LRU) == "yyyymmddhhmmss"` — The LRU timestamp MUST exist at the file's penultimate line

**Lambda Semantics:**
```
Λ0 : ∅ → Registry
Λ0(void) = (
  file_name: "rules_registry.md",
  header: ∃,
  section[0]: "Rules Registry — Anomalon Kernel",
  appendices: inspected,
  row_count: |rows|,
  section_count: |## headers|,
  char_count: |chars|,
  appendix_count: |appendices|,
  jsonl_per_section: ∀,
  lru: yyyymmddhhmmss
)
```

**Enforcement:** Existence. If this rule is violated, no other rules can be evaluated. The Rules Hunter verifies these invariants on every scan and stamps the LRU.

---

## RULE 000.1: Canonical Rule Structure (Meta-Rule)

```jsonl
{"rule_id": "000.1", "title": "Canonical Rule Structure", "scope": "RULES_REGISTRY", "enforcement": "Self-Referential", "diamond_hardness": 10, "tier": "T0", "lambda": "Λ0.1"}
```

**Description:** Every rule in this registry MUST follow the canonical structure defined below.
This is the **Meta-Rule (Λ0.1)** — the self-referential invariant that ensures the rules
themselves are well-formed.

**Constraint:** Each rule section MUST contain exactly these elements in order:
1. `## RULE NNN: Title`
2. `jsonl` block with lambda reference
3. `**Description:**` — Natural language explanation
4. `**Constraint:**` — Formal mathematical constraint
5. `**Lambda Semantics:**` — Morphism definition
6. `**Enforcement:**` — Error type and scan phase

**Lambda Semantics:**
```
Λ0.1 : Rule → WellFormed
Λ0.1(r) = ∃(title, jsonl, description, constraint, semantics, enforcement) ∈ r
```

**Enforcement:** Self-referential. A rule that violates this structure is not a valid rule.

---

## RULE 001: Universal Header Requirement

```jsonl
{"rule_id": "001", "title": "Universal Header Requirement", "scope": "ALL_FILES", "enforcement": "ThermodynamicError", "diamond_hardness": 10, "tier": "T0", "lambda": "Λ1"}
```

**Description:** Every file in the repository MUST contain a Sovereign Header.
The header declares the file's identity within the UROS pyramid — its tier, logic system,
and substrate.

**Constraint:** `∀f ∈ Files : header(f) ≠ ∅`

**Lambda Semantics:**
```
Λ1 : File → Header
Λ1(f) = parse_yaml(first_block(f))
```

**Enforcement:** `ThermodynamicError` during Sovereign Inversion scan.

---

## RULE 002: Python Header Structure

```jsonl
{"rule_id": "002", "title": "Python Header Structure", "scope": "*.py", "enforcement": "ThermodynamicError", "diamond_hardness": 10, "tier": "T0", "lambda": "Λ1"}
```

**Description:** Python files MUST use the triple-quote YAML block at line 1.
The header MUST be the first expression in the module — before all imports, before all code.

**Constraint:** `∀f ∈ *.py : f[0] == '"""' AND parse_yaml(f[1:n]) ≠ ∅`

**Lambda Semantics:**
```
Λ1 : PythonFile → Header
Λ1(f) = parse_yaml(docstring(f).content)
```

**Enforcement:** `ThermodynamicError` during Sovereign Inversion scan.

---

## RULE 003: Markdown Block Formalism (S=142)

```jsonl
{"rule_id": "003", "title": "Markdown Block Formalism", "scope": "*.md", "enforcement": "ThermodynamicError", "diamond_hardness": 10, "tier": "T0", "lambda": "Λ3"}
```

**Description:** All machine-parsable text areas inside Markdown files MUST follow
the S=142 Adjunction Format. This ensures blocks are both human-readable and
machine-extractable.

**Constraint:** `∀block ∈ md : block.start == '---' AND block.type ∈ {yaml, jsonl, python} AND block.end == '---'`

**Lambda Semantics:**
```
Λ3 : MarkdownBlock → AdjunctionFormat
Λ3(b) = (delimiter_start, type_code, content, delimiter_end)
```

**Enforcement:** `ThermodynamicError` during Sovereign Inversion scan.

---

## RULE 004: 4E Embodiment Constraint

```jsonl
{"rule_id": "004", "title": "4E Embodiment Constraint", "scope": "COSMIC_TIER_INVOCATIONS", "enforcement": "DaseinisationRejected", "diamond_hardness": 10, "tier": "T0", "lambda": "Λ4E"}
```

**Description:** Every CosmicTier invocation MUST reference its EmbodimentAnchor.
The 4E framework (Embodied, Embedded, Enacted, Extended) maps each tier to a
cognition mode, substrate, persistence layer, and ritual contract.

**Constraint:** `∀invoke ∈ CosmicTier : anchor(invoke) ∈ TIER_EMBODIMENT`

**Lambda Semantics:**
```
Λ4E : Invocation → EmbodimentAnchor
Λ4E(i) = TIER_EMBODIMENT[i.tier]
```

**Enforcement:** `DaseinisationRejected` at runtime.

---

## RULE 005: Railroad Pattern Mandate

```jsonl
{"rule_id": "005", "title": "Railroad Pattern Mandate", "scope": "HANDLER_FUNCTIONS", "enforcement": "Code Review", "diamond_hardness": 10, "tier": "T0", "lambda": "Λ5"}
```

**Description:** All handler functions returning data MUST use `Result[T, str]`.
Raw exceptions are forbidden in handler return paths. Use `Ok(data)` for success,
`Err(message)` for failure.

**Constraint:** `∀h ∈ Handlers : return_type(h) == Result[T, str]`

**Lambda Semantics:**
```
Λ5 : Handler → Result[T, E]
Λ5(h)(input) = Ok(output) | Err(message)
```

**Enforcement:** Code Review + `mypy --strict`.

---

## RULE 006: CONFIG Isolation

```jsonl
{"rule_id": "006", "title": "CONFIG Isolation", "scope": "HANDLER_ENGINE_FILES", "enforcement": "Code Review", "diamond_hardness": 10, "tier": "T0", "lambda": "Λ6"}
```

**Description:** Database URIs, API keys, and service URLs MUST NOT be constructed
via f-strings. Use `os.environ.get("VAR_NAME")` or a config module.

**Constraint:** `∀f ∈ Handlers ∪ Engines : ¬∃(fstring containing '://' or '@')`

**Lambda Semantics:**
```
Λ6 : Config → EnvVar
Λ6(key) = os.environ.get(key)
```

**Enforcement:** Code Review + ruff custom rules.

---

## RULE 007: Status Lifecycle

```jsonl
{"rule_id": "007", "title": "Status Lifecycle", "scope": "KERNEL_FILES", "enforcement": "Sovereign Inversion", "diamond_hardness": 10, "tier": "T0", "lambda": "Λ4"}
```

**Description:** Files start as `Goo`. Promotion to `Mature` requires test coverage
OR a foundational role. Promotion to `Crystallized` requires full test coverage
plus an invariance proof.

**Constraint:** `Goo → Mature : tests(f) > 0 ∨ foundational(f)`
              `Mature → Crystallized : coverage(f) == 100% ∧ proof(f) ≠ ∅`

**Lambda Semantics:**
```
Λ4 : Header.status → LifecycleCategory
Λ4(s) = promote(s) iff evidence(s) ≠ ∅
```

**Enforcement:** Sovereign Inversion scan.

---

## RULE 008: Stub Contract

```jsonl
{"rule_id": "008", "title": "Stub Contract", "scope": "STUB_MODULES", "enforcement": "ThermodynamicError", "diamond_hardness": 10, "tier": "T0", "lambda": "Λ8"}
```

**Description:** Stub modules created to repair broken symmetries MUST have:
(a) Rule 002 YAML header, (b) `Result` import, (c) typed function signature,
(d) `.codex` URO reference in a comment.

**Constraint:** `∀stub : header(stub) ≠ ∅ ∧ imports(stub, Result) ∧ typed_sig(stub) ∧ codex_ref(stub)`

**Lambda Semantics:**
```
Λ8 : Stub → ValidStub
Λ8(s) = (header, result_import, typed_sig, codex_ref)
```

**Enforcement:** `ThermodynamicError` during Sovereign Inversion scan.

---

## RULE 009: Dual-Header Protocol (Skills)

```jsonl
{"rule_id": "009", "title": "Dual-Header Protocol", "scope": "SKILL_FILES", "enforcement": "Code Review", "diamond_hardness": 8, "tier": "T0", "lambda": "Λ9"}
```

**Description:** Skill files operate under dual authority. Line 1 is the Anthropic
header (platform contract). After it, the Anomalon Sovereign Header declares
category, UROS mapping, and status.

**Constraint:** `∀skill : anthropic_header(skill) ∧ sovereign_header(skill)`

**Lambda Semantics:**
```
Λ9 : SkillFile → (AnthropicHeader, SovereignHeader)
Λ9(s) = (parse_anthropic(s[0:n]), parse_sovereign(s[n+1:m]))
```

**Enforcement:** Code Review. Advisory for `.claude/skills/`.

---

## RULE 010: Naming Convention (Symmetry)

```jsonl
{"rule_id": "010", "title": "Naming Convention", "scope": "KERNEL_FILES", "enforcement": "ThermodynamicError", "diamond_hardness": 10, "tier": "T0", "lambda": "Λ10"}
```

**Description:** All files within `anomalon_kernel` MUST use `snake_case`
(lowercase with underscores). This ensures cross-platform compatibility
and URL safety.

**Constraint:** `∀f ∈ anomalon_kernel : name(f) ∈ {[a-z0-9_]+\.[a-z]+}`

**Lambda Semantics:**
```
Λ10 : FileName → SnakeCase
Λ10(f) = lowercase(underscore_separated(f))
```

**Enforcement:** `ThermodynamicError` via SymmetryHunter.

---

## RULE 011: No Any Type in Active Kernel

```jsonl
{"rule_id": "011", "title": "No Any Type", "scope": "ACTIVE_KERNEL_FILES", "enforcement": "Code Review", "diamond_hardness": 9, "tier": "T0", "lambda": "Λ11"}
```

**Description:** Active kernel files MUST NOT use the `Any` type annotation.
Use `Protocol`, `TypeVar`, or specific types instead.

**Constraint:** `∀f ∈ ActiveKernel : ¬∃(annotation == Any)`

**Lambda Semantics:**
```
Λ11 : TypeAnnotation → SpecificType
Λ11(Any) = ⊥ (rejected)
Λ11(T) = T where T ∈ {Protocol, TypeVar, ConcreteType}
```

**Enforcement:** Code Review + `mypy --strict`.

---

## RULE 012: Title Field — Identity Lambda (Λ1)

```jsonl
{"rule_id": "012", "title": "Title Field Validation", "scope": "SOVEREIGN_HEADER", "enforcement": "ThermodynamicError", "diamond_hardness": 10, "tier": "T0", "lambda": "Λ1", "field": "title"}
```

**Description:** The `title` field in all sovereign headers MUST be a unique
`snake_case` slug matching the module/file name (without extension).

**Constraint:** `title ∈ {[a-z][a-z0-9_]*} ∧ title == stem(file_name)`

**Lambda Semantics:**
```
Λ1 : File → Identity
Λ1(f) = snake_case(stem(f.name))
```

**Enforcement:** `ThermodynamicError` during Sovereign Inversion scan.

---

## RULE 013: FileName Field — Identity Lambda (Λ1)

```jsonl
{"rule_id": "013", "title": "FileName Field Validation", "scope": "SOVEREIGN_HEADER", "enforcement": "ThermodynamicError", "diamond_hardness": 10, "tier": "T0", "lambda": "Λ1", "field": "file_name"}
```

**Description:** The `file_name` field MUST exactly match the actual filename
including extension. This is the co-Identity check.

**Constraint:** `file_name == os.path.basename(file_path)`

**Lambda Semantics:**
```
Λ1⁻¹ : Metadata → Verification
Λ1⁻¹(header.file_name) == actual_filename
```

**Enforcement:** `ThermodynamicError` during Sovereign Inversion scan.

---

## RULE 014: FileLocation Field — Sovereign Lambda (Λ20)

```jsonl
{"rule_id": "014", "title": "FileLocation Field Validation", "scope": "SOVEREIGN_HEADER", "enforcement": "ThermodynamicError", "diamond_hardness": 10, "tier": "T0", "lambda": "Λ20", "field": "file_location"}
```

**Description:** The `file_location` field MUST be the absolute path from `~`
to the file's parent directory. Anchors metadata to physical manifold.

**Constraint:** `file_location == ~/anomalon/... (absolute from ~)`

**Lambda Semantics:**
```
Λ20 : File → Manifold
Λ20(f) = path.relative_to(home) for f ∈ Kernel
```

**Enforcement:** `ThermodynamicError` during Sovereign Inversion scan.

---

## RULE 015: Status Field — Enumeration Lambda (Λ4)

```jsonl
{"rule_id": "015", "title": "Status Field Validation", "scope": "SOVEREIGN_HEADER", "enforcement": "ThermodynamicError", "diamond_hardness": 10, "tier": "T0", "lambda": "Λ4", "field": "status"}
```

**Description:** The `status` field MUST be one of the canonical lifecycle states.

**Constraint:** `status ∈ {Goo, Mature, Crystallized, PROBATIONARY}`

**Lambda Semantics:**
```
Λ4 : Header → LifecycleCategory
Λ4(header.status) ∈ {Goo, Mature, Crystallized, PROBATIONARY}
```

**Enforcement:** `ThermodynamicError` during Sovereign Inversion scan.

---

## RULE 016: InvarianceLevel Field — Enumeration Lambda (Λ4)

```jsonl
{"rule_id": "016", "title": "InvarianceLevel Field Validation", "scope": "SOVEREIGN_HEADER", "enforcement": "ThermodynamicError", "diamond_hardness": 10, "tier": "T0", "lambda": "Λ4", "field": "invariance_level"}
```

**Description:** The `invariance_level` field MUST be a valid UROS tier string.

**Constraint:** `invariance_level ∈ {Tier 0, Tier 1, ..., Tier 10}`

**Lambda Semantics:**
```
Λ4' : Header → TierCategory
Λ4'(header.invariance_level) = parse_tier(string) ∈ [0..10]
```

**Enforcement:** `ThermodynamicError` during Sovereign Inversion scan.

---

## RULE 017: LogicSystem Field — Sovereign Lambda (Λ20)

```jsonl
{"rule_id": "017", "title": "LogicSystem Field Validation", "scope": "SOVEREIGN_HEADER", "enforcement": "Code Review", "diamond_hardness": 9, "tier": "T0", "lambda": "Λ20", "field": "logic_system"}
```

**Description:** The `logic_system` field declares the categorical logic governing the file.

**Constraint:** `logic_system ∈ CategoricalLogics`

**Lambda Semantics:**
```
Λ20 : Header → LogicCategory
Λ20(header.logic_system) ∈ {Subobject Classifier (Ω), Grothendieck Topos, Kleisli, Profunctor, ...}
```

**Enforcement:** Code Review (advisory).

---

## RULE 018: Substrate Field — Sovereign Lambda (Λ20)

```jsonl
{"rule_id": "018", "title": "Substrate Field Validation", "scope": "SOVEREIGN_HEADER", "enforcement": "Code Review", "diamond_hardness": 9, "tier": "T0", "lambda": "Λ20", "field": "substrate"}
```

**Description:** The `substrate` field declares the runtime environment.

**Constraint:** `substrate ∈ PhysicalSubstrates`

**Lambda Semantics:**
```
Λ20 : Header → SubstrateManifold
Λ20(header.substrate) ∈ {Python, PyTorch, Git-Hook, Markdown, PostgreSQL, Rust, ...}
```

**Enforcement:** Code Review (advisory).

---

## RULE 021: Appendix Cardinality (Λ21)

```jsonl
{"rule_id": "021", "title": "Appendix Cardinality", "scope": "RULES_REGISTRY", "enforcement": "Self-Referential", "diamond_hardness": 10, "tier": "T0", "lambda": "Λ21", "date": "2026-02-15", "appendix_count": 2}
```

**Description:** As of 2026-02-15, exactly two appendices exist in the Rules Registry:
Appendix A (Enforcement Summary) and Appendix B (Lambda Registry). No other appendices
are recognized.

**Constraint:** `|appendices| == 2 ∧ appendices == {A, B}`

**Lambda Semantics:**
```
Λ21 : Registry → AppendixSet
Λ21(R) = {A: "Enforcement Summary", B: "Lambda Registry"}
|Λ21(R)| = 2
```

**Enforcement:** Self-referential. Any appendix not in {A, B} is invalid.

---

## RULE 022: Invariant Discovery Protocol (Λ22)

```jsonl
{"rule_id": "022", "title": "Invariant Discovery Protocol", "scope": "CODEBASE", "enforcement": "Rules Hunter Scan", "diamond_hardness": 9, "tier": "T0", "lambda": "Λ22"}
```

**Description:** Implicit structural invariants enforced by convention, code review,
or pre-commit hooks MUST be discovered and promoted into this registry. A latent rule
(one enforced but not registered) is invisible debt that cannot be audited, tested,
or evolved. The Rules Hunter skill is the canonical mechanism for this promotion.

**Constraint:** `∀pattern ∈ EnforcedConventions : (count(pattern) ≥ 3 ∧ ¬∃rule ∈ Registry : covers(rule, pattern)) → propose_rule(pattern)`

**Lambda Semantics:**
```
Λ22 : Convention → Rule
Λ22(c) = formalize(c) iff evidence(c) ≥ 3 ∧ ¬covered(c)
```

**Enforcement:** Rules Hunter scan. Latent rules are promoted during retrospectives and symmetry-hunter runs.

---

## RULE 023: Skill Family Declaration (Λ23)

```jsonl
{"rule_id": "023", "title": "Skill Family Declaration", "scope": "SKILL_FILES", "enforcement": "Code Review", "diamond_hardness": 9, "tier": "T0", "lambda": "Λ23"}
```

**Description:** Every skill file with a sovereign header MUST declare at least one family
in the `families` field. The family MUST exist in the Family Registry (`family_registry.md`).
Orphan skills cannot receive family-propagated updates from autoskill and are invisible to
symmetry-hunter.

**Constraint:** `∀s ∈ Skills : families(s) ≠ [] ∧ ∀f ∈ families(s) : f ∈ FamilyRegistry`

**Lambda Semantics:**
```
Λ23 : Skill → FamilySet
Λ23(s) = families(s) iff families(s) ≠ [] ∧ families(s) ⊂ FamilyRegistry
```

**Enforcement:** Code Review. Skills without `families:` field flagged during symmetry-hunter and autoskill runs.

---

## RULE 024: Frozen Dataclass Default (Λ24)

```jsonl
{"rule_id": "024", "title": "Frozen Dataclass Default", "scope": "DOMAIN_LAYER", "enforcement": "Code Review", "diamond_hardness": 8, "tier": "T0", "lambda": "Λ24"}
```

**Description:** All dataclasses in `domain/` and `application/` layers MUST use `frozen=True`
unless explicitly justified. Mutable dataclasses break referential transparency, prevent
hashing, and violate the functional composition patterns required by the categorical kernel.
Files in `evo/` are exempt (evolution candidates require mutation).

**Constraint:** `∀dc ∈ Dataclasses(domain ∪ application) : frozen(dc) = True ∨ ∃justification(dc)`

**Lambda Semantics:**
```
Λ24 : Dataclass → Immutability
Λ24(dc) = frozen=True iff dc ∈ (domain ∪ application) ∧ ¬exempt(dc)
```

**Enforcement:** Code Review. Unfrozen dataclasses in domain/application layers flagged during lint and code-review.

---

## RULE 025: Skill Constraints Declaration (Λ25)

```jsonl
{"rule_id": "025", "title": "Skill Constraints Declaration", "scope": "SKILL_FILES", "enforcement": "Code Review", "diamond_hardness": 8, "tier": "T0", "lambda": "Λ25"}
```

**Description:** Every skill file MUST include a `## Constraints` section that references
the shared constraints catalog (`constraints.md`) and lists the specific constraint IDs
that apply. A skill without declared constraints operates outside governance — its behavior
cannot be audited, and violations cannot be detected.

**Constraint:** `∀s ∈ Skills : ∃section(s, "## Constraints") ∧ refs(s, "constraints.md") ∧ |constraint_ids(s)| ≥ 1`

**Lambda Semantics:**
```
Λ25 : Skill → ConstraintSet
Λ25(s) = {c₁, c₂, ...} iff section(s, "## Constraints") ∧ cᵢ ∈ ConstraintsCatalog
```

**Enforcement:** Code Review. Skills without `## Constraints` flagged during review-skills and symmetry-hunter audits.

---

## RULE 026: Package Export Declaration (Λ26)

```jsonl
{"rule_id": "026", "title": "Package Export Declaration", "scope": "__init__.py", "enforcement": "Code Review", "diamond_hardness": 7, "tier": "T0", "lambda": "Λ26"}
```

**Description:** Every non-empty `__init__.py` file MUST declare `__all__` to make the
public API explicit. Implicit exports create ambiguity, break IDE auto-complete, and
violate the Sheaf Condition (local sections must glue into a globally coherent namespace).

**Constraint:** `∀init ∈ __init__.py : size(init) > 0 → ∃__all__(init)`

**Lambda Semantics:**
```
Λ26 : Package → ExportSet
Λ26(init) = __all__(init) iff size(init) > 0
```

**Enforcement:** Code Review. Non-empty `__init__.py` files without `__all__` flagged during lint and code-review.

---

## RULE 027: Bare Exception Prohibition (Λ5)

```jsonl
{"rule_id": "027", "title": "Bare Exception Prohibition", "scope": "ACTIVE_KERNEL", "enforcement": "Code Review", "diamond_hardness": 8, "tier": "T0", "lambda": "Λ5"}
```

**Description:** No active kernel file MAY use bare `except:` blocks. All exception handlers
MUST specify at least one exception type. Bare exceptions swallow `KeyboardInterrupt`,
`SystemExit`, and `GeneratorExit`, breaking the railroad pattern and corrupting error
propagation. This rule complements RULE 005 by closing the gap in non-handler code.

**Constraint:** `∀f ∈ ActiveKernel : ¬∃block ∈ f : block == "except:"`

**Lambda Semantics:**
```
Λ5 : ExceptBlock → TypedExcept
Λ5(block) = ∃ExceptionType(block) (reuses Railroad lambda — same error-propagation domain)
```

**Enforcement:** Code Review + ruff rule `E722`. Bare `except:` blocks flagged during lint.

---

## Appendix A: Enforcement Summary

```jsonl
{"header": "enforcement_summary", "diamond_hardness": 10, "tier": "T0", "rules_count": 27}
```

| Rule | Scope | Trigger | Error Type | Lambda |
|------|-------|---------|------------|--------|
| 000 | SELF | Registry does not exist / Appendices not inspected | Existence | **Λ0** |
| 000.1 | Rules Registry | Rule structure invalid | Self-Referential | **Λ0.1** |
| 001 | All files | Missing Sovereign Header | `ThermodynamicError` | **Λ1** |
| 002 | `*.py` | Missing triple-quote YAML | `ThermodynamicError` | **Λ1** |
| 003 | `*.md` | Malformed S=142 block | `ThermodynamicError` | **Λ3** |
| 004 | CosmicTier invocations | Missing EmbodimentAnchor | `DaseinisationRejected` | **Λ4E** |
| 005 | Handler functions | Return not `Result[T, str]` | Code Review | **Λ5** |
| 006 | Handler/engine files | f-string URI/config | Code Review | **Λ6** |
| 007 | Kernel files | Status promotion invalid | Sovereign Inversion | **Λ4** |
| 008 | Stub modules | Missing contract elements | `ThermodynamicError` | **Λ8** |
| 009 | Skill files | Missing dual-header | Code Review | **Λ9** |
| 010 | Kernel files | Not snake_case | `ThermodynamicError` | **Λ10** |
| 011 | Active kernel files | Uses `Any` type | Code Review | **Λ11** |
| 012 | Sovereign Header | `title` invalid | `ThermodynamicError` | **Λ1** |
| 013 | Sovereign Header | `file_name` mismatch | `ThermodynamicError` | **Λ1** |
| 014 | Sovereign Header | `file_location` stale | `ThermodynamicError` | **Λ20** |
| 015 | Sovereign Header | `status` not in enum | `ThermodynamicError` | **Λ4** |
| 016 | Sovereign Header | `invariance_level` invalid | `ThermodynamicError` | **Λ4** |
| 017 | Sovereign Header | `logic_system` undefined | Code Review | **Λ20** |
| 018 | Sovereign Header | `substrate` undefined | Code Review | **Λ20** |
| 021 | Rules Registry | Appendix count ≠ 2 | Self-Referential | **Λ21** |
| 022 | Codebase | Latent rule not promoted | Rules Hunter Scan | **Λ22** |
| 023 | Skill files | Missing `families:` field | Code Review | **Λ23** |
| 024 | Domain layer | Unfrozen dataclass | Code Review | **Λ24** |
| 025 | Skill files | Missing `## Constraints` section | Code Review | **Λ25** |
| 026 | `__init__.py` | Missing `__all__` declaration | Code Review | **Λ26** |
| 027 | Active kernel | Bare `except:` block | Code Review | **Λ5** |

---

## Appendix B: Lambda Registry

```jsonl
{"header": "lambda_registry", "diamond_hardness": 10, "tier": "T0", "lambda_count": 19}
```

| Lambda | Name | Rules | Purpose |
|--------|------|-------|---------|
| **Λ0** | Bootstrap | 000 | Forces registry existence from vacuum + appendix inspection |
| **Λ0.1** | Meta | 000.1 | Self-referential rule structure validation |
| **Λ1** | Identity | 001, 002, 012, 013 | File-to-identity mapping |
| **Λ3** | Adjunction | 003 | S=142 block format |
| **Λ4** | Enumeration | 007, 015, 016 | Lifecycle and tier validation |
| **Λ4E** | Embodiment | 004 | 4E cognition framework |
| **Λ5** | Railroad | 005, 027 | Result type + bare exception enforcement |
| **Λ6** | Config | 006 | Environment isolation |
| **Λ8** | Stub | 008 | Stub contract validation |
| **Λ9** | Dual-Header | 009 | Skill file structure |
| **Λ10** | Symmetry | 010 | Naming convention |
| **Λ11** | Type-Safety | 011 | No-Any enforcement |
| **Λ20** | Sovereign | 014, 017, 018 | Physical manifold anchoring |
| **Λ21** | Cardinality | 021 | Appendix count enforcement (|{A,B}| = 2) |
| **Λ22** | Discovery | 022 | Latent invariant promotion |
| **Λ23** | Family | 023 | Skill family membership enforcement |
| **Λ24** | Immutability | 024 | Frozen dataclass default for domain layer |
| **Λ25** | Governance | 025 | Skill constraints declaration enforcement |
| **Λ26** | Export | 026 | Package `__all__` declaration enforcement |

---

> **End of Rules Registry**
>
> RULE 000 bootstraps the registry from vacuum and mandates appendix inspection.
> RULE 000.1 defines the canonical structure all rules must follow.
> RULE 021 fixes appendix cardinality at 2: {A, B}.
> Diamond Hardness 10 | Tier 0 | S=142 | 27 Rules | 19 Lambdas

<!-- Rules Hunter LRU — DO NOT EDIT BELOW THIS LINE -->
`LRU: 20260215000000`
`guardian: rules-hunter`
