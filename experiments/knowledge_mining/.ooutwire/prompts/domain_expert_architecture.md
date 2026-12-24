---
title: domain_expert_architecture
file_name:domain_expert_architecture.md
---

# Domain Expert Architecture: Correction Prompt

## Mission

Fix three architectural gaps that make domain expert agents (physics-prof, math-prof, etc.) effective rather than decorative. Currently, when Claude Code spawns a `physics-prof` subagent for a Hardened Lambda audit, the agent receives a 35-line persona prompt with no encoded domain knowledge, no verification checklists, and no connection to the Diamond Press pipeline. The base model's knowledge does the work; the agent framing is cosmetic.

This prompt corrects that by building three interlocking systems:

1. **Domain Skill Files** — Encoded verification checklists per domain
2. **Diamond Press Domain Routing** — Automatic domain detection and expert spawning
3. **Domain Expert Quality Gate** — Hard gate blocking Phase 4 crystallization without domain sign-off

---

## Architectural Context (Read These First)

Before implementing, read these files to understand the current state:

| File | Why |
|------|-----|
| `anomalon_kernel/application/engines/diamond_press.py` | The 4-phase pipeline (EXPAND→PRUNE→COMPRESS→AUDIT). Domain routing goes here. |
| `anomalon_kernel/application/engines/green_synthesis.py` | The Green Synthesis pipeline (ENERGY_AUDIT→CONSTRUCTIVE_PROOF→EMBODIMENT→HARDENING). Domain-specific lexicon checks go here. |
| `anomalon_kernel/application/gates/profunctor_gate.py` | The ProfunctorGate pattern with `dimap()`. New domain gate follows this pattern. |
| `anomalon_kernel/application/gates/test_quality_gate.py` | Example of a concrete gate with AST inspection. Pattern for domain gate. |
| `.claude/agents/physics-prof.md` | Current thin agent (35 lines, no skill connection). |
| `.claude/agents/math-prof.md` | Current thin agent (18 lines, Read-only). |
| `.claude/agents/pedagogy.md` | Shows how domain experts are *referenced* but not *connected*. Lines 70-74 list domain skills that don't exist. |
| `scripts/scaffold_domain_skills.py` | Scaffolded domain skill *templates* but never built the actual SKILL.md files. |
| `anomalon_kernel/domain/rules/quantum_mutation.py` | Example lambda with `diamond_press.auditors: [physics-prof, math-prof]` — currently decorative. |
| `anomalon_kernel/domain/rules/bifurcation_efficiency.py` | Latest lambda — Marcus electron-transfer theory. Audited by physics-prof and math-prof manually (Claude's judgment call, not system routing). |
| `anomalon_kernel/agents/agents.py` | The `search_agents()` function (keyword matching). Domain taxonomy would improve this. |
| `anomalon_kernel/agents/handlers/agent_handlers.py` | MCP tool handlers for `find_expert` and `get_agent_prompt`. |

---

## System 1: Domain Skill Files

### Problem

The `physics-prof` agent YAML frontmatter declares `skills: [physics, mathematics, computation, pedagogy]`, but none of these skill files exist. When physics-prof is spawned, it receives no encoded domain knowledge — no constants to verify, no dimensional analysis checklist, no conservation law tests. All domain expertise comes from the base model.

### Solution

Create actual skill files with **verification checklists** that domain expert agents can execute. These aren't tutorials — they're executable audit protocols.

### Files to Create

#### 1. `.claude/skills/physics/SKILL.md`

```markdown
---
name: physics
description: Physics verification checklists for domain expert agents. Use when auditing Hardened Lambdas involving physical systems, constants, or conservation laws.
---

<!-- sovereign-header -->
```yaml
anomalon:
  category: domain-expertise
  uros_mapping: UROS-1
  families: [domain-expertise]
  status: Goo
  invariance_level: Tier 0
  codex_ref: tiers/t00_physics_constants
```

# Physics Domain Skill

Verification protocols for physics content in Hardened Lambdas, educational content, and domain-specific code.

## Domain Detection Keywords

Terms that indicate this skill should be activated:

```
quantum, hamiltonian, lagrangian, wave function, eigenstate, eigenvalue,
spin, angular momentum, magnetic field, electric field, photon, electron,
proton, neutron, boson, fermion, Planck, Boltzmann, hbar, tunneling,
WKB, Schrodinger, Dirac, Pauli, Heisenberg, Lindblad, density matrix,
singlet, triplet, radical pair, Marcus, electron transfer, reorganization,
bifurcation, thermodynamic, entropy, enthalpy, free energy, Gibbs,
Helmholtz, partition function, Boltzmann factor, activation energy,
Newton, conservation, Noether, symmetry, gauge, Lorentz, relativistic,
Maxwell, Faraday, Coulomb, gravitational, potential, kinetic, work,
force, torque, momentum, impulse, energy, power, frequency, wavelength
```

## Verification Checklists

### A. Physical Constants (CODATA 2018 / SI 2019)

When a lambda uses physical constants, verify against this table:

| Constant | Symbol | Value | Unit | Tolerance |
|----------|--------|-------|------|-----------|
| Boltzmann constant | k_B | 1.380649×10⁻²³ | J/K | exact (SI) |
| Boltzmann in eV | k_B | 8.617333262×10⁻⁵ | eV/K | ±1×10⁻¹⁴ |
| Reduced Planck | ℏ | 1.054571817×10⁻³⁴ | J·s | ±1×10⁻⁴³ |
| Reduced Planck in eV | ℏ | 6.582119569×10⁻¹⁶ | eV·s | ±1×10⁻²⁵ |
| Electron charge | e | 1.602176634×10⁻¹⁹ | C | exact (SI) |
| eV to Joules | - | 1.602176634×10⁻¹⁹ | J/eV | exact (SI) |
| Proton mass | m_p | 1.67262192369×10⁻²⁷ | kg | ±1×10⁻³⁷ |
| Electron mass | m_e | 9.1093837139×10⁻³¹ | kg | ±1×10⁻⁴⁰ |
| Speed of light | c | 299792458 | m/s | exact (SI) |
| Avogadro | N_A | 6.02214076×10²³ | mol⁻¹ | exact (SI) |
| Electron gyromagnetic | γ_e | 1.76085963023×10¹¹ | rad/(s·T) | ±1×10¹ |
| Vacuum permittivity | ε₀ | 8.8541878128×10⁻¹² | F/m | ±1×10⁻²¹ |
| Fine structure | α | 7.2973525643×10⁻³ | dimensionless | ±1×10⁻¹² |

**Verification protocol:**
1. Check each constant against this table
2. Verify units match (J vs eV, rad/s vs Hz)
3. Check unit conversions are consistent (e.g., k_B in eV/K = k_B in J/K ÷ e)
4. Flag any constant not from CODATA 2018 or SI 2019

### B. Dimensional Analysis

For every equation in the lambda:

1. **Write the dimensions** of each term: [M], [L], [T], [Θ], [I], [N], [J]
2. **Verify LHS = RHS** dimensionally
3. **Check exponents are dimensionless** — any exp(x) requires [x] = 1
4. **Check logarithm arguments are dimensionless** — ln(x) requires [x] = 1
5. **Check trig arguments are in radians** (dimensionless)

**Common traps:**
- Mixing eV and Joules in the same expression
- Forgetting ℏ vs h (factor of 2π)
- Temperature in K vs energy in eV (missing k_B)
- Angular frequency ω (rad/s) vs frequency ν (Hz) (factor of 2π)

### C. Conservation Laws

For any physical system modeled:

| Law | Check | Violation Signal |
|-----|-------|-----------------|
| Energy | Total energy constant or accounted for | Untracked dissipation |
| Probability | Σ probabilities = 1, density matrix Tr(ρ) = 1 | Normalization missing |
| Charge | Net charge conserved | Electron created/destroyed without pair |
| Angular momentum | J_total conserved or torque identified | Spin flip without field |
| Unitarity | S†S = I for quantum evolution | Non-Hermitian Hamiltonian without Lindblad |

### D. Quantum Mechanics Specific

When the lambda involves QM:

1. **Hermiticity**: H = H† (all observables must be Hermitian)
2. **Completeness**: Σ|n⟩⟨n| = I (projectors must be complete)
3. **Idempotency**: P² = P (projectors must be idempotent)
4. **Trace preservation**: Tr(ρ) = 1 before and after evolution
5. **Eigenvalue reality**: All eigenvalues of observables must be real
6. **Lindblad form**: Open quantum systems must use Lindblad (not raw non-Hermitian H)
7. **Commutation**: [x, p] = iℏ respected in discretization

### E. Thermodynamics Specific

When the lambda involves thermodynamics:

1. **Second Law**: Entropy production ≥ 0 in irreversible processes
2. **Detailed balance**: Equilibrium rates satisfy k_forward/k_reverse = exp(-ΔG/kT)
3. **Free energy bounds**: 0 ≤ η ≤ 1 for any efficiency
4. **Boltzmann factor**: exp(-E/kT) correctly oriented (negative sign!)
5. **Marcus theory**: Rate peaks at ΔG = -λ (activationless), suppressed for |ΔG| >> λ (inverted region)
6. **WKB validity**: Barrier width >> de Broglie wavelength for WKB to hold

## Verdict Format

```markdown
## Physics Audit: {lambda_name}

### Constants: PASS | FAIL
- [list of constants checked with values]

### Dimensional Analysis: PASS | FAIL
- [list of equations checked]

### Conservation Laws: PASS | CONDITIONAL | N/A
- [which laws apply and whether they're respected]

### Domain-Specific: PASS | CONDITIONAL | FAIL
- [QM / Thermo / Electrodynamics checks as applicable]

### Overall: PASS | CONDITIONAL PASS | FAIL
Conditions: [list any caveats]
```

## Related Skills

| Skill | Relationship |
|-------|--------------|
| mathematics | Formal proof verification for physics derivations |
| chemistry | Molecular/reaction system validation |
| pedagogy-improvement | Educational content accuracy |

**Family:** domain-expertise (see [family_registry.md](../_shared/family_registry.md))

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: EVIDENCE_BASED, ZERO_HALLUCINATION

Summary:

- Every claim must cite a specific constant, equation, or principle (EVIDENCE_BASED)
- No assertions without traceable verification path (ZERO_HALLUCINATION)
```

#### 2. `.claude/skills/mathematics/SKILL.md`

```markdown
---
name: mathematics
description: Mathematics verification checklists for domain expert agents. Use when auditing formal proofs, derivations, and numerical methods.
---

<!-- sovereign-header -->
```yaml
anomalon:
  category: domain-expertise
  uros_mapping: UROS-1
  families: [domain-expertise]
  status: Goo
  invariance_level: Tier 0
  codex_ref: tiers/t00_physics_constants
```

# Mathematics Domain Skill

Verification protocols for mathematical claims, derivations, and numerical methods.

## Domain Detection Keywords

```
proof, theorem, lemma, corollary, conjecture, axiom, postulate,
derivative, integral, differential, gradient, divergence, curl,
Laplacian, eigenvalue, eigenvector, determinant, trace, matrix,
tensor, vector, scalar, norm, inner product, outer product,
Hilbert space, Banach space, metric space, topology, manifold,
group, ring, field, algebra, category, functor, morphism,
isomorphism, homeomorphism, diffeomorphism, bijection, injection,
surjection, convergence, continuity, compactness, completeness,
Cauchy, Lebesgue, Riemann, Fourier, Laplace, Taylor, Laurent,
polynomial, exponential, logarithm, trigonometric, hyperbolic,
optimization, extremum, saddle point, convexity, gradient descent,
numerical, finite difference, Monte Carlo, quadrature, interpolation,
regression, correlation, variance, covariance, probability, distribution,
Gaussian, Poisson, Boltzmann, geometric series, partial sum
```

## Verification Checklists

### A. Derivation Validity

For every mathematical derivation:

1. **State assumptions explicitly** — what is given, what is assumed
2. **Check each step** — does it follow logically from the previous?
3. **Identify the proof technique** — direct, contradiction, induction, construction
4. **Verify boundary conditions** — does the result hold at limits (0, ∞, edge cases)?
5. **Check special cases** — does the general formula reduce correctly for known cases?

### B. Numerical Methods

1. **Convergence**: Does the method converge? What is the convergence rate?
2. **Stability**: Is the method numerically stable? (condition number, overflow/underflow guards)
3. **Precision**: Are guard clauses in place for exp() overflow (exponent < -700)?
4. **Edge cases**: Division by zero, log(0), sqrt(negative), 0/0 indeterminate
5. **Floating point**: Are comparisons using tolerances (atol, rtol) not exact equality?

### C. Linear Algebra

1. **Matrix dimensions**: All multiplications have compatible shapes
2. **Symmetry**: Claimed symmetric/Hermitian matrices verified
3. **Positive definiteness**: Eigenvalues checked when required
4. **Rank**: Invertibility verified before inversion
5. **Numerical conditioning**: Condition number checked for ill-conditioned systems

### D. Probability & Statistics

1. **Normalization**: All probabilities sum/integrate to 1
2. **Non-negativity**: All probabilities ≥ 0
3. **Bayes consistency**: Prior × Likelihood ∝ Posterior
4. **Independence**: Claimed independent events verified
5. **Geometric series**: Partial sums use correct formula: S = a(1-r^n)/(1-r)

### E. Notation Consistency

1. **Symbols defined before use**
2. **No symbol overloading** (same symbol for different quantities)
3. **Units consistent** with symbol definitions
4. **Subscript/superscript conventions** consistent throughout

## Verdict Format

```markdown
## Mathematics Audit: {lambda_name}

### Derivations: PASS | FAIL
- [list of derivations checked]

### Numerical Methods: PASS | FAIL
- [overflow/underflow guards, convergence checks]

### Notation: PASS | FAIL
- [consistency checks]

### Overall: PASS | CONDITIONAL PASS | FAIL
```

## Related Skills

| Skill | Relationship |
|-------|--------------|
| physics | Physical systems requiring mathematical verification |
| chemistry | Reaction kinetics and thermodynamics calculations |

**Family:** domain-expertise (see [family_registry.md](../_shared/family_registry.md))

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: EVIDENCE_BASED, ZERO_HALLUCINATION

Summary:

- Every claim must cite a specific step or equation (EVIDENCE_BASED)
- No assertions without traceable proof path (ZERO_HALLUCINATION)
```

#### 3. `.claude/skills/chemistry/SKILL.md`

```markdown
---
name: chemistry
description: Chemistry verification checklists for domain expert agents. Use when auditing Hardened Lambdas involving molecular systems, reaction mechanisms, or biochemistry.
---

<!-- sovereign-header -->
```yaml
anomalon:
  category: domain-expertise
  uros_mapping: UROS-1
  families: [domain-expertise]
  status: Goo
  invariance_level: Tier 0
  codex_ref: tiers/t00_physics_constants
```

# Chemistry Domain Skill

Verification protocols for chemistry content: reaction mechanisms, molecular systems, biochemistry, and materials science.

## Domain Detection Keywords

```
molecule, atom, bond, orbital, electron configuration, valence,
reaction, mechanism, transition state, intermediate, catalyst,
enzyme, substrate, product, reagent, solvent, solution, pH,
acid, base, buffer, titration, equilibrium, Le Chatelier,
redox, oxidation, reduction, electrode, cell potential, Nernst,
kinetics, rate law, rate constant, Arrhenius, activation energy,
Marcus, electron transfer, reorganization energy, coupling,
cofactor, flavin, NADH, FAD, quinone, semiquinone, radical,
hydrogen bond, van der Waals, hydrophobic, hydrophilic,
protein, enzyme, DNA, RNA, nucleotide, base pair, mutation,
tunneling, proton transfer, tautomer, keto, enol,
bifurcation, electron bifurcation, FBEB, Nfn, ETF,
thermodynamics, Gibbs, enthalpy, entropy, free energy,
exergonic, endergonic, exothermic, endothermic,
spectroscopy, absorption, emission, fluorescence, NMR, IR,
crystallography, diffraction, unit cell, symmetry group,
polymer, monomer, cross-link, molecular weight, viscosity
```

## Verification Checklists

### A. Reaction Mechanism Validity

1. **Electron accounting**: Every step conserves electrons (oxidation states balance)
2. **Charge balance**: Net charge conserved in every step
3. **Mass balance**: Atoms conserved (stoichiometry correct)
4. **Reasonable intermediates**: No 5-coordinate carbon, no impossible oxidation states
5. **Arrow pushing**: Electron flow arrows go from nucleophile to electrophile
6. **Transition state geometry**: Consistent with orbital symmetry (Woodward-Hoffmann)

### B. Thermodynamics of Reactions

1. **Hess's Law**: ΔG_total = Σ ΔG_steps (path independence)
2. **Sign convention**: ΔG < 0 for spontaneous (exergonic), ΔG > 0 for non-spontaneous (endergonic)
3. **Temperature dependence**: ΔG = ΔH - TΔS correctly applied
4. **Equilibrium**: K = exp(-ΔG°/RT) with correct sign and units
5. **Coupled reactions**: Overall ΔG must be < 0 for coupled process to proceed
6. **Efficiency bounds**: 0 ≤ η ≤ 1 for any energy conversion efficiency

### C. Enzyme/Protein Systems

1. **Cofactor chemistry**: Correct oxidation states for flavins (oxidized/semiquinone/hydroquinone)
2. **Binding specificity**: H_AB coupling reflects geometric distance (exponential decay)
3. **Marcus theory application**: λ, ΔG, H_AB consistent with protein environment
4. **Proton-coupled electron transfer**: If protons move, include pKa considerations
5. **Physiological conditions**: T ≈ 310 K (body temp), pH ≈ 7.4, ionic strength matters

### D. Quantum Chemistry

1. **WKB validity**: Barrier width >> de Broglie wavelength
2. **Born-Oppenheimer**: Nuclear and electronic motions separable
3. **Tunneling probability**: 0 ≤ T ≤ 1, exponentially suppressed with barrier width
4. **Spin conservation**: Singlet/triplet transitions require spin-orbit coupling
5. **Selection rules**: Spectroscopic transitions obey symmetry selection rules

## Verdict Format

```markdown
## Chemistry Audit: {lambda_name}

### Reaction Mechanism: PASS | FAIL | N/A
- [electron/charge/mass balance]

### Thermodynamics: PASS | FAIL | N/A
- [Hess's Law, sign conventions, bounds]

### Enzyme/Protein: PASS | FAIL | N/A
- [cofactor chemistry, Marcus theory]

### Quantum Chemistry: PASS | FAIL | N/A
- [WKB, tunneling, spin]

### Overall: PASS | CONDITIONAL PASS | FAIL
```

## Related Skills

| Skill | Relationship |
|-------|--------------|
| physics | Physical principles underlying chemical systems |
| mathematics | Numerical methods for rate calculations |

**Family:** domain-expertise (see [family_registry.md](../_shared/family_registry.md))

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: EVIDENCE_BASED, ZERO_HALLUCINATION

Summary:

- Every claim must cite specific reaction, mechanism, or principle (EVIDENCE_BASED)
- No assertions without traceable verification path (ZERO_HALLUCINATION)
```

### Agent File Updates

After creating the skill files, update the agent definitions to reference them properly:

#### Update `.claude/agents/physics-prof.md`

Replace the current 35-line file with an expanded version that:
1. References the `physics` and `mathematics` skill files by path
2. Includes the instruction: "Before auditing, READ the verification checklists in `.claude/skills/physics/SKILL.md` and execute each applicable section"
3. Adds a structured output mandate: "Your audit MUST use the Verdict Format defined in the physics skill"
4. Adds tools: Task (so it can spawn math-prof for mathematical sub-checks)
5. Keeps the Feynman-esque persona

#### Update `.claude/agents/math-prof.md`

Replace the current 18-line file with an expanded version that:
1. References the `mathematics` skill file by path
2. Includes the instruction: "Before auditing, READ the verification checklists in `.claude/skills/mathematics/SKILL.md` and execute each applicable section"
3. Adds a structured output mandate using the mathematics Verdict Format
4. Keeps Read-only tools (math-prof observes, doesn't modify)

#### Create `.claude/agents/chemistry-prof.md`

New agent following the same pattern:
- Model: opus
- Tools: Read
- Skills: chemistry, physics, mathematics
- Persona: Rigorous biochemist. Linus Pauling-esque. Focus on electron accounting and thermodynamic consistency.
- Mandate: Execute chemistry skill checklists. Approve or Reject with citations.

---

## System 2: Diamond Press Domain Routing

### Problem

When Claude Code runs `/green` to create a Hardened Lambda, the Diamond Press pipeline (EXPAND→PRUNE→COMPRESS→AUDIT) uses hardcoded agents (Monkey, Jester, Sentinel). There is no mechanism to detect the domain of the lambda being created and spawn appropriate domain experts. The `auditors` field in lambda YAML headers is decorative metadata — nothing reads it or enforces it.

### Solution

Add a **Domain Detection** phase between the Green skill's Phase 1 (Energy Audit) and Phase 2 (Constructive Proof). This phase analyzes the specification text, detects which domain(s) are involved, and selects the appropriate domain expert agents.

### Implementation

#### A. Domain Taxonomy

Create a domain taxonomy that maps keywords to expert agents. This lives as data, not code:

Create file `anomalon_kernel/domain/domain_taxonomy.py`:

```python
"""
Domain taxonomy for Diamond Press routing.

Maps specification keywords to domain expert agents.
Used by the Green Skill to auto-detect which domain experts
should audit a Hardened Lambda.
"""

from __future__ import annotations

from dataclasses import dataclass

__all__ = ["DOMAIN_TAXONOMY", "detect_domains", "DomainMatch"]


@dataclass(frozen=True, slots=True)
class DomainMatch:
    """Result of domain detection."""
    domain: str
    agent: str
    skill: str
    confidence: float  # 0.0 - 1.0
    matched_keywords: tuple[str, ...]


# Each domain: (agent_name, skill_path, keywords)
DOMAIN_TAXONOMY: dict[str, dict] = {
    "physics": {
        "agent": "physics-prof",
        "skill": ".claude/skills/physics/SKILL.md",
        "keywords": {
            # Tier 1: Strong signals (3 points each)
            "strong": [
                "hamiltonian", "lagrangian", "schrodinger", "dirac",
                "lindblad", "density matrix", "wave function", "eigenstate",
                "radical pair", "singlet yield", "liouvillian",
                "conservation law", "noether", "lorentz", "maxwell",
                "WKB", "tunneling probability",
            ],
            # Tier 2: Medium signals (2 points each)
            "medium": [
                "quantum", "spin", "photon", "electron", "proton",
                "magnetic field", "electric field", "angular momentum",
                "thermodynamic", "entropy", "enthalpy", "free energy",
                "boltzmann", "planck", "hbar",
            ],
            # Tier 3: Weak signals (1 point each)
            "weak": [
                "energy", "force", "momentum", "frequency", "wavelength",
                "temperature", "pressure", "potential", "kinetic",
                "particle", "field", "symmetry", "invariant",
            ],
        },
        "threshold": 6,  # Minimum score to activate domain
    },
    "mathematics": {
        "agent": "math-prof",
        "skill": ".claude/skills/mathematics/SKILL.md",
        "keywords": {
            "strong": [
                "derivation", "proof", "theorem", "lemma",
                "eigenvalue", "eigenvector", "hilbert space",
                "fourier transform", "laplace transform",
                "geometric series", "partial sum", "convergence",
                "differential equation", "partial differential",
            ],
            "medium": [
                "matrix", "tensor", "vector", "determinant", "trace",
                "integral", "derivative", "gradient", "divergence",
                "optimization", "convex", "extremum",
                "probability", "distribution", "variance",
            ],
            "weak": [
                "equation", "formula", "calculation", "numerical",
                "exponential", "logarithm", "polynomial",
                "sum", "product", "ratio", "bound",
            ],
        },
        "threshold": 6,
    },
    "chemistry": {
        "agent": "chemistry-prof",
        "skill": ".claude/skills/chemistry/SKILL.md",
        "keywords": {
            "strong": [
                "electron transfer", "marcus theory", "reorganization energy",
                "reaction mechanism", "transition state", "cofactor",
                "enzyme", "flavin", "NADH", "quinone", "semiquinone",
                "bifurcation", "FBEB", "radical pair",
                "proton transfer", "hydrogen bond", "tautomer",
                "redox", "oxidation state", "Nernst",
            ],
            "medium": [
                "molecule", "bond", "orbital", "valence",
                "catalyst", "substrate", "product", "reagent",
                "acid", "base", "pH", "equilibrium",
                "kinetics", "rate constant", "Arrhenius",
                "protein", "DNA", "mutation", "base pair",
            ],
            "weak": [
                "reaction", "solution", "concentration",
                "chemical", "molecular", "atomic",
                "organic", "inorganic", "biochem",
            ],
        },
        "threshold": 6,
    },
}


def detect_domains(specification_text: str) -> list[DomainMatch]:
    """Detect which domains a specification belongs to.

    Scans the specification text against the domain taxonomy
    and returns matches above the confidence threshold.

    Parameters
    ----------
    specification_text : str
        The full text of the lambda specification / user prompt.

    Returns
    -------
    list[DomainMatch]
        Domains detected, sorted by confidence (highest first).
        Empty list if no domain detected above threshold.
    """
    text_lower = specification_text.lower()
    results = []

    for domain_name, config in DOMAIN_TAXONOMY.items():
        score = 0
        matched = []

        for keyword in config["keywords"]["strong"]:
            if keyword.lower() in text_lower:
                score += 3
                matched.append(keyword)

        for keyword in config["keywords"]["medium"]:
            if keyword.lower() in text_lower:
                score += 2
                matched.append(keyword)

        for keyword in config["keywords"]["weak"]:
            if keyword.lower() in text_lower:
                score += 1
                matched.append(keyword)

        if score >= config["threshold"]:
            # Normalise confidence to 0-1 range
            # Max realistic score ~30-40 for a well-specified lambda
            confidence = min(1.0, score / 30.0)
            results.append(DomainMatch(
                domain=domain_name,
                agent=config["agent"],
                skill=config["skill"],
                confidence=confidence,
                matched_keywords=tuple(matched),
            ))

    results.sort(key=lambda m: m.confidence, reverse=True)
    return results
```

#### B. Green Skill Integration

Update the Green skill (`.claude/skills/green/SKILL.md`) to include domain routing between Phase 1 and Phase 2. Add this section:

```markdown
### Phase 1.5: Domain Detection (NEW — automatic)

After Phase 1 (Energy Audit) passes, detect the domain(s) of the lambda:

1. Run `detect_domains(specification_text)` against the user's original prompt
2. For each detected domain (confidence > 0.2):
   a. Spawn the domain's agent (e.g., `physics-prof`) as a Task subagent
   b. The agent MUST read its domain skill file first
   c. The agent executes applicable verification checklists
   d. The agent returns a structured Verdict

3. Domain expert verdicts feed into Phase 2 (Constructive Proof):
   - All domains must PASS or CONDITIONAL PASS
   - FAIL from any domain expert blocks Phase 2
   - CONDITIONAL PASS conditions are documented in the lambda header

**Routing table** (auto-populated from domain_taxonomy.py):

| If specification mentions... | Spawn agent | With skill |
|------------------------------|-------------|------------|
| QM, tunneling, Hamiltonian, conservation | physics-prof | physics |
| Derivation, proof, eigenvalue, series | math-prof | mathematics |
| Reaction, enzyme, Marcus, cofactor, redox | chemistry-prof | chemistry |

Multiple domains can fire simultaneously (e.g., bifurcation_efficiency triggers all three).
```

#### C. Diamond Press Engine Integration

In `anomalon_kernel/application/engines/diamond_press.py`, the `_invoke_agent_real()` method (line 119) constructs system prompts per agent. Modify to:

1. Accept an optional `domain_skills: list[str]` parameter
2. When domain skills are provided, prepend to the system prompt:
   ```
   DOMAIN EXPERTISE ACTIVE. Before proceeding, READ these skill files
   and execute their verification checklists:
   {skill_paths}
   ```
3. Add a `detect_and_route_domain()` method that:
   - Takes the specification text
   - Calls `detect_domains()`
   - Returns the list of agents and skills to spawn

**Important**: The domain detection is a **routing decision**, not a new pipeline phase. It tells the existing AUDIT phase which agents to spawn and what checklists to run. It does not add a new sequential step — the domain agents run in parallel during the audit.

---

## System 3: Domain Expert Quality Gate

### Problem

Currently, Phase 4 (Diamond Hardening / Crystallization) can proceed without any domain expert having reviewed the lambda. The `auditors` field in the lambda YAML header is metadata — nothing enforces it. A lambda could pass all structural checks (sheaf condition, embodiment, Result[T,E] compliance) while containing physically incorrect equations.

### Solution

Create a `DomainExpertGate` that blocks Phase 4 crystallization unless all detected domain experts have returned PASS or CONDITIONAL PASS verdicts.

### Implementation

Create file `anomalon_kernel/application/gates/domain_expert_gate.py`:

```python
"""
Domain Expert Quality Gate.

Blocks Diamond Press Phase 4 (crystallization) unless all detected
domain experts have approved the Hardened Lambda.

Follows the ProfunctorGate pattern from profunctor_gate.py.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

__all__ = [
    "DomainExpertGate",
    "DomainVerdict",
    "GateResult",
    "check_domain_expert_approval",
]


@dataclass(frozen=True, slots=True)
class DomainVerdict:
    """Structured verdict from a domain expert agent."""
    domain: str           # "physics", "mathematics", "chemistry"
    agent: str            # "physics-prof", "math-prof", "chemistry-prof"
    status: str           # "PASS", "CONDITIONAL_PASS", "FAIL"
    conditions: tuple[str, ...]  # Conditions for CONDITIONAL_PASS
    evidence: tuple[str, ...]    # Specific checks performed


@dataclass(frozen=True, slots=True)
class GateResult:
    """Result of the domain expert gate check."""
    passed: bool
    verdicts: tuple[DomainVerdict, ...]
    blocking_domains: tuple[str, ...]  # Domains that returned FAIL
    message: str


def check_domain_expert_approval(
    verdicts: list[DomainVerdict],
    required_domains: list[str] | None = None,
) -> GateResult:
    """Check if all domain experts have approved.

    Parameters
    ----------
    verdicts : list[DomainVerdict]
        Verdicts collected from domain expert agents.
    required_domains : list[str] | None
        If provided, these domains MUST have verdicts.
        If None, only verdicts that were submitted are checked.

    Returns
    -------
    GateResult
        Whether the gate passes and details.
    """
    # Check all submitted verdicts
    blocking = []
    for v in verdicts:
        if v.status == "FAIL":
            blocking.append(v.domain)

    # Check required domains have verdicts
    if required_domains:
        submitted = {v.domain for v in verdicts}
        missing = [d for d in required_domains if d not in submitted]
        if missing:
            return GateResult(
                passed=False,
                verdicts=tuple(verdicts),
                blocking_domains=tuple(missing),
                message=f"Missing domain expert verdicts: {', '.join(missing)}",
            )

    if blocking:
        return GateResult(
            passed=False,
            verdicts=tuple(verdicts),
            blocking_domains=tuple(blocking),
            message=f"Domain expert FAIL from: {', '.join(blocking)}",
        )

    conditions = []
    for v in verdicts:
        if v.status == "CONDITIONAL_PASS":
            conditions.extend(v.conditions)

    msg = "All domain experts approved"
    if conditions:
        msg += f" (with {len(conditions)} conditions)"

    return GateResult(
        passed=True,
        verdicts=tuple(verdicts),
        blocking_domains=(),
        message=msg,
    )
```

### Gate Registration

Register the gate in `anomalon_kernel/application/gates/__init__.py` alongside the existing gates:

```python
from anomalon_kernel.application.gates.domain_expert_gate import (
    DomainExpertGate,
    DomainVerdict,
    GateResult,
    check_domain_expert_approval,
)
```

### Integration with Green Skill Workflow

Update the Green skill to enforce the gate:

```markdown
### Phase 4: Diamond Hardening (updated)

Before crystallizing the Hardened Lambda:

1. **HARD GATE: Domain Expert Approval**
   - Collect all DomainVerdict objects from Phase 1.5 agents
   - Run `check_domain_expert_approval(verdicts, required_domains)`
   - If GateResult.passed is False: STOP. Do not crystallize.
   - If GateResult.passed is True with conditions: Document conditions in lambda YAML header

2. Proceed with existing Phase 4 checks:
   - Result[T,E] compliance
   - Frozen dataclass
   - `run()` entrypoint
   - Smoke test
   - Companion test file
```

### Lambda YAML Header Update

The `diamond_press:` section in lambda YAML headers should be updated to include actual verdict data:

```yaml
diamond_press:
  phase_1_energy_audit: PASS
  phase_1_5_domain_routing:
    detected_domains: [physics, mathematics, chemistry]
    verdicts:
      physics: PASS
      mathematics: PASS
      chemistry: CONDITIONAL_PASS
    conditions:
      - "Marcus inverted region not kinetically dominant at default params; Yuly-Beratan reversibility mechanism provides alternative suppression"
  phase_2_constructive_proof: PASS
  phase_3_embodiment_check: PASS
  phase_4_diamond_hardening: PASS
  auditors: [physics-prof, math-prof, chemistry-prof]
  date: 2026-02-15
```

---

## System Integration: Family Registry Update

Add the new `domain-expertise` family to `.claude/skills/_shared/family_registry.md`:

```markdown
### domain-expertise

Skills that encode domain-specific verification knowledge for expert agents.

**Members:**

- `physics` [EXISTS]
- `mathematics` [EXISTS]
- `chemistry` [EXISTS]
- `economics` [PLANNED]
- `philosophy` [PLANNED]
- `linguistics` [PLANNED]

**Shared Constraints:**

- EVIDENCE_BASED required
- ZERO_HALLUCINATION required
- Verification checklists must be executable (not advisory)
- Verdicts must use structured format

**Propagation Patterns:**

| Pattern | Example | Propagate To |
|---------|---------|--------------|
| Constants updates | CODATA revision | physics, chemistry |
| Notation standards | Symbol definitions | All members |
| Verdict format | Structured output | All members |
| Checklist additions | New verification items | Relevant members |

**Related Skills (cross-family):** `green`, `gym`, `pedagogy-improvement`
```

And add to `FAMILY_REGISTRY` dict:

```python
"domain-expertise": [
    "physics", "mathematics", "chemistry"
],
```

---

## Test Plan

After implementation, verify:

### Unit Tests

1. `tests/test_domain_taxonomy.py`:
   - `detect_domains("Calculate tunneling probability using WKB")` returns physics + mathematics
   - `detect_domains("Marcus electron transfer in flavin cofactor")` returns chemistry + physics
   - `detect_domains("sort a list of integers")` returns empty list
   - Confidence scores are in [0, 1]
   - Multiple domains can fire simultaneously

2. `tests/test_domain_expert_gate.py`:
   - Gate passes with all PASS verdicts
   - Gate passes with CONDITIONAL_PASS (conditions documented)
   - Gate fails with any FAIL verdict
   - Gate fails when required domain has no verdict
   - GateResult is frozen

### Integration Test

3. Run `/green` on a new physics lambda and verify:
   - Domain detection fires automatically
   - physics-prof reads the physics skill file
   - physics-prof outputs structured verdict
   - Verdict appears in lambda YAML header
   - Gate blocks crystallization if verdict is FAIL

### Regression Test

4. Re-run existing lambda tests to ensure nothing breaks:
   - `pytest tests/test_quantum_mutation.py` — 29/29
   - `pytest tests/test_quantum_needle.py` — 31/31
   - `pytest tests/test_bifurcation_efficiency.py` — 52/52

---

## Execution Order

1. **Create domain skill files** (physics, mathematics, chemistry) — these are independent
2. **Update agent files** (physics-prof, math-prof, create chemistry-prof) — depends on (1)
3. **Create domain_taxonomy.py** — independent
4. **Create domain_expert_gate.py** — independent
5. **Update Green skill** to integrate routing and gate — depends on (3, 4)
6. **Update Diamond Press engine** if using programmatic routing — depends on (3)
7. **Update family_registry.md** — depends on (1)
8. **Write tests** — depends on (3, 4)
9. **Run regression tests** — depends on all above

Steps 1, 3, 4 can run in parallel. Steps 2, 5, 6, 7 depend on their prerequisites. Steps 8, 9 are final.

---

## What This Does NOT Cover (Explicitly Out of Scope)

- **economics-prof, philosophy-prof**: Not built. The architecture supports adding them later by adding entries to `DOMAIN_TAXONOMY` and creating the skill + agent files.
- **Automated domain skill learning**: The checklists are manually maintained. Autoskill could eventually update them based on audit findings, but that's a separate sprint.
- **Pedagogical content routing**: The pedagogy agent already references domain skills (lines 70-74). This prompt doesn't change pedagogy — it builds the skills pedagogy already expects to exist.
- **MCP tool integration**: The `find_expert` MCP tool could be enhanced with domain taxonomy, but that's infrastructure work beyond this prompt.
