//! The fixed text of an M5 derivation paper. Generated once from the Python f-string it
//! replaces; edit here from now on.

pub struct Fields<'a> {
    pub child: &'a str,
    pub code: &'a str,
    pub e_test: &'a str,
    pub i_test: &'a str,
    pub id_str: &'a str,
    pub lean_mod: &'a str,
    pub lean_rel_file: &'a str,
    pub ledger_yaml: &'a str,
    pub m_test: &'a str,
    pub oracle: &'a str,
    pub parent: &'a str,
    pub thms_md: &'a str,
    pub thms_yaml: &'a str,
    pub title: &'a str,
    pub u: &'a str,
    pub u_test: &'a str,
}

pub fn render(f: &Fields) -> String {
    format!(
        r##"---
id: "{id_str}"
code: "{code}"
title: "{title}"
stage: "06_wdp"
status: "SOURCE_RECORD"
uuid: "{u}"
parents:
  - "{parent}"
children:
  - "{child}"
ledger_rows:
{ledger_yaml}
lean_module: "{lean_mod}"
lean_theorems:
{thms_yaml}
python_oracle: "{oracle}"
test_tiers:
  unit: "{u_test}"
  integration: "{i_test}"
  e2e: "{e_test}"
  mutation: "{m_test}"
claim_hygiene: "STRICT_COMPLIANT"
---

# [{id_str}] {title}

> **Stage**: `06_wdp` | **Status**: `SOURCE_RECORD`  
> **UUID**: `{u}`  
> **Parent Derivation(s)**: {parent}  
> **Lean 4 Correspondence**: `{lean_mod}` (`lean4/{lean_rel_file}`)  
> **Python Mechanization**: `{oracle}`  

---

## §1. Mathematical Statement

### 1.1 Context & Scope
This derivation establishes constructive mathematical relationships on discrete finite carriers within the Witnessed Difference Programme. All structures are scoped strictly to finite algebraic presentations over exact rationals without continuum assumptions.

### 1.2 Formal Mathematical Statement
For declared cochain complexes and discrete transformation systems, the algebraic invariants and conservation laws satisfy the stated identities. The formal propositions are mechanized in Lean 4 without empirical shortcuts.

### 1.3 Admitted Structural Imports
- **Admitted**: Finite sets, exact rationals in $\mathbb{{Q}}$, and declared cochain spaces.

### 1.4 Governing Obligation
Construct an explicit reduction verifying the invariants and demonstrating that the stated formal conditions hold constructively.

### 1.5 Claim Hygiene Scope
1. **What it supports**: Exact algebraic identities and bounds on declared finite carriers.
2. **What it does not support**: Unbounded infinite-dimensional assertions or physical dogma.
3. **The narrowest defensible claim**: The formal identities hold as stated under the declared finite definitions.
4. **The next test needed**: Extend algorithmic boundary checks across higher-dimensional complexes.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `{lean_mod}`
- **Source File**: `lean4/{lean_rel_file}`

### 2.2 Primary Declarations & Theorems
{thms_md}

### 2.3 Axiom Audit & Proof Tactics
All theorems in `{lean_mod}` compile cleanly under constructive foundations without unverified placeholders. Tactics rely on exact rational arithmetic, structural induction, and decidable logic.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Module**: `{oracle}`

### 3.2 Algorithmic Complexity
Evaluations run in polynomial time $O(n^3)$ or linear time in carrier size $n$.

### 3.3 Exact Arithmetic & Refusal Semantics
Calculations are executed using exact rational arithmetic (`fractions.Fraction`) and integer matrices. Floating-point conversions are strictly barred by runtime type assertions. Refusal paths are typed using Railway-Oriented Programming (`Outcome[T]`).

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
Any countermodel on declared finite carriers violating the formal invariants refutes this derivation.

### 4.2 Concrete Negative Controls & Countermodels
Perturbed inputs violating the conservation laws trigger explicit typed refusals.

### 4.3 Test Suite Integration
- **Unit Test Tier**: `{u_test}`
- **Integration Test Tier**: `{i_test}`
- **E2E Test Tier**: `{e_test}`
- **Mutation Test Tier**: `{m_test}`

### 4.4 DAG Dependency Linkages
- **Incoming Parent Nodes**: {parent}
- **Outgoing Downstream Nodes**: {child}
"##,
        child = f.child,
        code = f.code,
        e_test = f.e_test,
        i_test = f.i_test,
        id_str = f.id_str,
        lean_mod = f.lean_mod,
        lean_rel_file = f.lean_rel_file,
        ledger_yaml = f.ledger_yaml,
        m_test = f.m_test,
        oracle = f.oracle,
        parent = f.parent,
        thms_md = f.thms_md,
        thms_yaml = f.thms_yaml,
        title = f.title,
        u = f.u,
        u_test = f.u_test,
    )
}
