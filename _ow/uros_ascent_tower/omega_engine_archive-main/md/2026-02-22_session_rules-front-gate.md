---
date: 2026-02-22T00:00:00Z
branch: main
topics:
  - rules_registry
  - rules_context
  - engine_auto_loader
  - schema_grounding
  - hallucination_prevention
  - promoted_prompts
status: archived
---

# Conversation Export: 2026-02-22

## Summary

Implemented a Rules Front-Gate system that forces every engine process to load and bind to the active ruleset before executing. Added 4 new rules (082-085) for schema grounding verification of promoted prompts, created the RulesContext dataclass and load_rules_context() function, wired it into the engine auto-loader, and updated the Engine base class to accept and expose rules.

## Key Outcomes

- Added rules 082-085 (schema-grounding family) to rules_registry.md
- Added family groupings to registry YAML header (7 families: anomalon, prime, governance, schema-grounding, python-quality, mathematical-rigor, red-team)
- Created RulesContext dataclass and load_rules_context() front-gate function
- Wired RulesContext into engine auto-loader with get_rules_context() singleton
- Updated Engine base class to accept rules_context parameter with self.rules property
- Established grounding verification layers L0-L5 for promoted prompts

## Files Created/Modified

### Created
- `anomalon_kernel/domain/rules/rules_context.py` - RulesContext dataclass and loader

### Modified
- `anomalon_kernel/.rules/rules_registry.md` - Added rules 082-085, family groupings, codex_mapping, enforcement_summary
- `anomalon_kernel/domain/rules/__init__.py` - Added RulesContext exports
- `anomalon_kernel/application/engines/__init__.py` - Added get_rules_context() and rules injection
- `anomalon_kernel/application/services/service_base.py` - Added rules_context parameter to Engine

## Transcript

### User Request

User asked to implement 4 tasks:
1. Add rules 082-085 to the registry with grounding layers as rationale
2. Build the RulesContext dataclass and load_rules_context() function
3. Wire it into the engine auto-loader so every engine gets rules at startup
4. Create the family grouping in the registry YAML header

### Context

The conversation started with analysis of promoted prompt symmetries and the hallucination problem:
- Consistency of schema does not equal correctness of content
- Domain misclassification (e.g., category theory tagged as "machine_learning")
- SBE score fabrication (scores without computation provenance)
- Categorical flag inaccuracy (subobject_classifier applied to any bool function)

This led to proposing 6 grounding layers:
- L0: Schema (field names, types, structure)
- L1: Vocabulary (closed sets like kind, source_kind)
- L2: Syntax (type notation convention)
- L3: Semantics (domain classification accuracy)
- L4: Measurement (score computation linkage)
- L5: Categorical (formal flag justification)

### Implementation

#### Rules 082-085

Added to rules_registry.md:

```yaml
- rule_id: "082"
  title: "Promoted Prompt Schema Compliance"
  scope: "PROMOTED_PROMPTS"
  enforcement: "JSON Schema + CI"
  family: "schema-grounding"
  # Covers L0-L2 validation

- rule_id: "083"
  title: "Domain Classification Grounding"
  scope: "PROMOTED_PROMPTS"
  enforcement: "Human Review Gate"
  family: "schema-grounding"
  # Covers L3 semantic grounding

- rule_id: "084"
  title: "Measurement Provenance"
  scope: "PROMOTED_PROMPTS"
  enforcement: "Provenance Link + CI"
  family: "schema-grounding"
  # Covers L4 computation linkage

- rule_id: "085"
  title: "Categorical Flag Verification"
  scope: "PROMOTED_PROMPTS"
  enforcement: "Formal Justification Gate"
  family: "schema-grounding"
  # Covers L5 formal verification
```

#### Family Groupings

Added to registry YAML header:

```yaml
families:
  anomalon:
    members: ["ANOMALON 00", ..., "ANOMALON 09"]
    loading: always
  prime:
    members: ["PRIME 00", ..., "PRIME 09"]
    loading: always
  governance:
    members: ["004", "009"]
    loading: always
  schema-grounding:
    members: ["082", "083", "084", "085"]
    loading: on_demand
    triggers: ["promoted_prompt", "diamond_press", "sbe_pipeline"]
  python-quality:
    members: ["001", "002", "010", ...]
    loading: on_demand
    triggers: ["python_engine", "green_synthesis", "code_review"]
  mathematical-rigor:
    members: ["078", "079", "080"]
    loading: on_demand
    triggers: ["math_engine", "fsp_pipeline", "proof_validation"]
  red-team:
    members: ["081"]
    loading: on_demand
    triggers: ["jester", "gym", "red_team"]
```

#### RulesContext Dataclass

Created `rules_context.py` with:

```python
@dataclass(frozen=True)
class Rule:
    rule_id: str
    title: str
    scope: str
    enforcement: str
    diamond_hardness: int
    tier: str
    family: Optional[str] = None

@dataclass(frozen=True)
class RuleFamily:
    name: str
    members: Tuple[str, ...]
    loading: str  # "always" | "on_demand"
    triggers: Tuple[str, ...] = ()

@dataclass(frozen=True)
class RulesContext:
    anomalon_axioms: Tuple[Rule, ...]
    prime_rules: Tuple[Rule, ...]
    governance_rules: Tuple[Rule, ...]
    active_rules: Dict[str, Rule]
    families: Dict[str, RuleFamily]
    loaded_families: FrozenSet[str]
    meta9: Meta9Rules
    meta10: Meta10Axioms
    digest: str
    registry_path: Path

def load_rules_context(registry_path=None, triggers=None) -> RulesContext:
    """Front-gate function for loading rules."""
```

#### Engine Integration

Updated `engines/__init__.py`:

```python
_rules_context: Optional[RulesContext] = None

def get_rules_context() -> RulesContext:
    """Singleton accessor for rules context."""
    global _rules_context
    if _rules_context is None:
        _rules_context = load_rules_context()
    return _rules_context

def load_evolved_engines(registry: EngineRegistry) -> Set[str]:
    rules = get_rules_context()  # FRONT-GATE
    for engine_cls in discovered_engines:
        engine = engine_cls(registry=registry, rules_context=rules)
        registry.register(engine)
```

Updated `service_base.py` Engine class:

```python
class Engine(KernelEngine):
    def __init__(self, registry=None, rules_context=None, ...):
        self._rules_context = rules_context
        if rules_context is None:
            logger.warning("Engine initialized without RulesContext")

    @property
    def rules(self) -> Optional[RulesContext]:
        return self._rules_context

    def get_rule(self, rule_id: str) -> Any:
        if self._rules_context is None:
            return None
        return self._rules_context.get_rule(rule_id)
```

### Verification

Tested the implementation:

```
[OK] Loaded 100 rules
[OK] Families: ['anomalon', 'prime', 'governance', 'schema-grounding', 'python-quality', 'mathematical-rigor', 'red-team']
[OK] Loaded families: ['red-team', 'python-quality', 'anomalon', 'mathematical-rigor', 'schema-grounding', 'prime', 'governance']
[OK] schema-grounding members: ('082', '083', '084', '085')
[OK] schema-grounding triggers: ('promoted_prompt', 'diamond_press', 'sbe_pipeline')
[OK] Rule 082: Promoted Prompt Schema Compliance (family=schema-grounding)
[OK] Rule 083: Domain Classification Grounding (family=schema-grounding)
[OK] Rule 084: Measurement Provenance (family=schema-grounding)
[OK] Rule 085: Categorical Flag Verification (family=schema-grounding)
```

### Design Rationale

The Rules Front-Gate pattern ensures:
1. Every engine process loads rules before executing
2. Rules are immutable after loading (frozen dataclasses)
3. Families group related rules with loading policies
4. On-demand families only load when triggered
5. Engines can query rules via self.rules property
6. Backward compatibility maintained (warning if no rules)

This addresses the hallucination problem by establishing verification layers:
- Automated validation catches L0-L2 issues
- Human review gates catch L3 semantic issues
- Provenance links catch L4 measurement issues
- Formal justification gates catch L5 categorical issues
