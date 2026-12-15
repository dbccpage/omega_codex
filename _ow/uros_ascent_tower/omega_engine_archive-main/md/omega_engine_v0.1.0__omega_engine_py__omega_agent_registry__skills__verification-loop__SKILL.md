---
name: lib-verification-loop
description: Comprehensive verification system for Omega Engine sessions. Use after completing features, before PRs, or when ensuring quality gates pass.
---

<!-- sovereign-header -->
```yaml
anomalon:
  category: code-quality
  uros_mapping: UROS-9
  families: [testing]
  status: Goo
  invariance_level: Tier 8
  codex_ref: tiers/t08_meta_architectural
```

# Verification Loop Skill

A comprehensive verification system for Omega Engine sessions.

## When to Activate

Invoke this skill:

- After completing a feature or significant code change
- Before creating a PR
- When you want to ensure quality gates pass
- After refactoring

## Verification Phases

### Phase 0: Import Chain Smoke Test (Python pipelines)

Before running a pipeline end-to-end, verify the entry module imports cleanly:

```bash
python -c "import omega_engine.frontend.ui.woland_cli; print('OK')"
```

Catches orphaned imports, missing files, wrong relative import levels, and
signature mismatches before they cascade during execution. Especially important
after interface removals or file moves.

### Phase 1: Build Verification

```bash
# Check if project builds
npm run build 2>&1 | tail -20
# OR
pnpm build 2>&1 | tail -20
```

If build fails, STOP and fix before continuing.

### Phase 2: Type Check

```bash
# TypeScript projects
npx tsc --noEmit 2>&1 | head -30

# Python projects
pyright . 2>&1 | head -30
```

Report all type errors. Fix critical ones before continuing.

### Phase 3: Lint Check

```bash
# JavaScript/TypeScript
npm run lint 2>&1 | head -30

# Python
ruff check . 2>&1 | head -30
```

### Phase 4: Test Suite

```bash
# Run tests with coverage
npm run test -- --coverage 2>&1 | tail -50

# Check coverage threshold
# Target: 80% minimum
```

Report:

- Total tests: X
- Passed: X
- Failed: X
- Coverage: X%

### Phase 5: Security Scan

```bash
# Check for secrets
grep -rn "sk-" --include="*.ts" --include="*.js" . 2>/dev/null | head -10
grep -rn "api_key" --include="*.ts" --include="*.js" . 2>/dev/null | head -10

# Check for console.log
grep -rn "console.log" --include="*.ts" --include="*.tsx" src/ 2>/dev/null | head -10
```

### Phase 6: Diff Review

```bash
# Show what changed
git diff --stat
git diff HEAD~1 --name-only
```

Review each changed file for:

- Unintended changes
- Missing error handling
- Potential edge cases

### Phase 7: Domain Expert Verification (Physics/Math/Technical Content Only)

**MANDATORY for technical content:** If content changes include physics, mathematics, computer science, chemistry, or linguistics content (lessons, documentation, derivations, proofs), verify domain accuracy.

```bash
# Detect if content contains technical domains
grep -ri "schrödinger\|hamiltonian\|quantum\|field theory\|spacetime\|functor\|topos\|homology\|category theory" \
  {changed_files} 2>/dev/null | head -5
```

**If technical content detected:**

```python
from omega_engine.domain.domain_taxonomy import detect_domains
from omega_engine.application.gates.domain_expert_gate import create_domain_expert_gate, route_to_expert_agent

# Step 1: Detect domain
assignment = detect_domains(content)
print(f"Primary domain: {assignment.primary_domain}")
print(f"Multi-domain: {assignment.is_multidomain}")

# Step 2: Create gate
gate = create_domain_expert_gate("verification-check", content)

# Step 3: Route to experts
experts = route_to_expert_agent(assignment)
print(f"Routing to: {experts}")

# Step 4: Invoke expert verification
for expert in experts:
    # Each expert runs their verification skill
    print(f"Awaiting {expert} verdict...")

# Step 5: Check gate status
if gate.is_approved():
    print("✓ Domain expert approval received")
else:
    print(f"✗ Domain expert gate blocked:")
    print(gate.blockage_reason)
```

**Expert Routing:**

| Domain | Expert | Skill | Checks |
|--------|--------|-------|--------|
| Physics (QM, QFT, QG, CFT, QC, GR) | physics-prof | /physics | conservation laws, causality, relativistic consistency, dimensional analysis |
| Mathematics (category, topos, homology, logic) | math-prof | /mathematics | logical correctness, type consistency, proof rigor, notation |
| Chemistry (organic, inorganic, quantum) | chemistry-prof | /chemistry | stoichiometry, thermodynamics, spectroscopy, mechanisms |
| Computer Science (algorithms, complexity, verification) | cs-prof | /computer-science | correctness proofs, complexity analysis, formal verification |
| Linguistics (syntax, semantics, morphology) | linguistics-prof | /linguistics | linguistic accuracy, cross-linguistic patterns, formalism |

**Verdict Interpretation:**

- **PASS**: Technical content is accurate and ready for publication
- **CONDITIONAL_PASS**: Content passes with flagged corrections (integrate before merging)
- **FAIL**: Content has errors or inconsistencies; do NOT merge until corrections applied

**Failure Protocol:**

```
If domain expert verdict = FAIL:
  → DO NOT COMMIT or create PR
  → Contact author/expert for revision
  → Re-run domain expert verification after fixes
  → Escalate to blackrod if deadlocked
```

**Skip Conditions (domain expert verification not required):**

- Non-technical content (user guides, administrative docs)
- Code that doesn't involve physics/math/domain-specific reasoning
- Documentation updates that don't include factual claims
- Refactoring without logic changes
- Test-only changes

### Phase 8: Obstruction Norm Gate (Authority Claims Only)

**MANDATORY for authority-bearing outputs:** If the verification target includes claims of certified/verified/authority status, check the obstruction norm.

The obstruction norm Φ₁([δ]) at Ω_∂ detects counterfeit descent:

```text
ExactClaim(P_C) ∧ Φ₁([δ_C]) > 0 ⇒ CounterfeitDescent(P_C)
```

**Verification Steps:**

1. **Compute Φ₁([δ])** — the quotient obstruction norm
2. **Check closure trichotomy:**
   - Φ = 0 → Exact (absorbed by repair) → CLEAN
   - Φ > 0, d̄₁ = 0 → Survivor (closed non-exact residual) → STRUCTURAL DEFECT
   - Φ > 0, d̄₁ ≠ 0 → Open (requires repair/lift/refusal) → BULLSHIT DETECTED
3. **Compare to claimed terminal status**
4. **If claim ≠ obstruction signature → REFUSE**

**Counterfeit Descent Indicators:**

- Packet claims `Terminal = Exact` but Φ₁([δ]) > 0
- Authority terminal without descent certificate
- Self-certification (no external oracle)
- Signature/HMAC treated as proof

**Report Format:**

```
Phase 8: Obstruction Norm Gate

Claim type: [Exact | Survivor | Open | None]
Computed Φ₁([δ]): [0 | >0]
Closure status: [Exact | Survivor | Open]
Claim/Signature match: [yes/no]

Gate status: [PASS | COUNTERFEIT_DESCENT_DETECTED]
```

**Skip Conditions:**

- No authority claims in output
- Non-certified outputs (proposals, heuristics)
- Pure code changes without epistemic claims

**Report Format for Technical Content:**

```
Phase 7: Domain Expert Verification

Content type: [Physics | Math | Chemistry | CS | Linguistics]
Primary domain: [domain name]
Multi-domain: [yes/no]
Experts invoked: [expert-prof, ...]

Verdicts:
  - physics-prof: PASS | CONDITIONAL_PASS | FAIL
  - math-prof: PASS | CONDITIONAL_PASS | FAIL

Gate status: [APPROVED | BLOCKED]
Issues found: [list if any]
Corrections needed: [if CONDITIONAL_PASS]
```

## Output Format

After running all phases, produce a verification report:

```
VERIFICATION REPORT
==================

Build:        [PASS/FAIL]
Types:        [PASS/FAIL] (X errors)
Lint:         [PASS/FAIL] (X warnings)
Tests:        [PASS/FAIL] (X/Y passed, Z% coverage)
Security:     [PASS/FAIL] (X issues)
Diff:         [X files changed]
Domain Expert: [PASS/CONDITIONAL_PASS/FAIL/SKIPPED] (if technical content)
Obstruction:  [PASS/COUNTERFEIT_DETECTED/SKIPPED] (if authority claims)

Overall:      [READY/NOT READY] for PR

Issues to Fix:
1. ...
2. ...

Domain Expert Notes (if applicable):
- Expert verdicts: [list]
- Corrections needed: [if CONDITIONAL_PASS]
- Escalation: [if FAIL]
```

## Continuous Mode

For long sessions, run verification every 15 minutes or after major changes:

```markdown
Set a mental checkpoint:
- After completing each function
- After finishing a component
- Before moving to next task

Run: /verify
```

## Integration with Hooks

This skill complements PostToolUse hooks but provides deeper verification.
Hooks catch issues immediately; this skill provides comprehensive review.

## Related Skills

| Skill | Relationship |
|-------|--------------|
| run-tests | Test execution and coverage |
| lint | Lint checks in verification phases |
| code-review | Diff and quality review |
| ci-cd | Pipeline integration |

**Family:** testing / code-quality (see [family_registry.md](../_shared/family_registry.md))

## Example Session

```
User: I just finished the event spine feature. Run verification before I create a PR.

Omega: [Invokes /lib-verification-loop]

Phase 1: Build... PASS
Phase 2: Type Check (mypy)... PASS (0 errors)
Phase 3: Lint (ruff)... PASS (0 warnings)
Phase 4: Tests... PASS (142/142 passed, 87% coverage)
Phase 5: Security... PASS (no secrets, no console.log in src/)
Phase 6: Diff Review... 8 files changed

VERIFICATION REPORT
==================

Build:     PASS
Types:     PASS (0 errors)
Lint:      PASS (0 warnings)
Tests:     PASS (142/142 passed, 87% coverage)
Security:  PASS (0 issues)
Diff:      8 files changed

Overall:   READY for PR

Issues to Fix:
(none)
```

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: MAINTAIN_TESTS, EVIDENCE_BASED

Summary:
- All verification phases must pass before declaring READY (MAINTAIN_TESTS)
- Verification report must cite specific metrics and file counts (EVIDENCE_BASED)

