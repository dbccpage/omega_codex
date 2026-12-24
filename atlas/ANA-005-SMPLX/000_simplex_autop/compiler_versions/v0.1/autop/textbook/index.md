--- yaml
title: index
file_name: index.md
file_location: ~/anomalon_kernel/docs/autop/autop/textbook/
status: Goo
invariance_level: Tier 8
logic_system: Unclassified
substrate: Markdown
content_hash: 511b651d234228c0961a669f46288cf04632eb7c0d3a1300f1547c15b6882713
version: 1
---
# AutoP Textbook — Lambda Examples L001-L035

This directory contains one `.atp` file per lambda (L001-L035), each demonstrating
its lambda's mathematical domain using valid AutoP syntax that achieves Diamond verdict.

## File Naming Convention

```
l{NNN}_{snake_name}.atp
```

Example: `l001_power_series.atp`

## Adding New Lambda Examples

1. Create `l{NNN}_{snake_name}.atp` in this directory
2. Add an entry to the table below
3. Ensure the file parses without error and achieves Diamond verdict
4. Run `cargo test --test textbook_all` to verify

## Lambda Index

| Lambda | Name | Domain | Tier | File | Status | Primitives Used |
|--------|------|--------|------|------|--------|-----------------|
| L001 | Power Series | Series Analysis | 1 | `l001_power_series.atp` | Active | manifold, morphism, proof |
| L002 | Integral Test | Series Analysis | 1 | `l002_integral_test.atp` | Active | manifold, morphism, sheaf, proof |
| L003 | Comparison | Series Analysis | 1 | `l003_comparison.atp` | Active | manifold, functor, morphism, proof |
| L004 | Alternating Series | Series Analysis | 1 | `l004_alternating_series.atp` | Active | manifold, morphism, proof |
| L005 | Differentiation | Series Analysis | 1 | `l005_differentiation.atp` | Active | manifold, morphism, proof |
| L006 | Asymptotic Extraction | Series Analysis | 1 | `l006_asymptotic_extraction.atp` | Active | category, morphism, proof |
| L007 | Closed Form | Series Analysis | 1 | `l007_closed_form.atp` | Active | manifold, sheaf, morphism, proof |
| L008 | Fourier Analysis | Series Extensions | 2 | `l008_fourier_analysis.atp` | Active | manifold, morphism, adjunction, proof |
| L009 | Complex Analysis | Series Extensions | 2 | `l009_complex_analysis.atp` | Active | manifold, morphism, orbit, proof |
| L010 | Summability | Series Extensions | 2 | `l010_summability.atp` | Active | manifold, functor, morphism, proof |
| L011 | Multivariable Calculus | Advanced Math | 3 | `l011_multivariable_calculus.atp` | Active | manifold, morphism, proof |
| L012 | PDEs | Advanced Math | 3 | `l012_pde.atp` | Active | manifold, sheaf, morphism, proof |
| L013 | Linear Algebra | Advanced Math | 3 | `l013_linear_algebra.atp` | Active | category, functor, morphism, proof |
| L014 | Optimization | Advanced Math | 3 | `l014_optimization.atp` | Active | manifold, morphism, adjunction, proof |
| L015 | Measure & Probability | Advanced Math | 3 | `l015_measure_probability.atp` | Active | sheaf, morphism, tensor, proof |
| L016 | Special Functions | Extended | 4 | `l016_special_functions.atp` | Active | manifold, morphism, sheaf, proof |
| L017 | Numerical Methods | Extended | 4 | `l017_numerical_methods.atp` | Active | manifold, morphism, proof |
| L018 | Dynamical Systems | Extended (Proposed) | 4 | `l018_dynamical_systems.atp` | Active | manifold, morphism, orbit, proof |
| L019 | Variational Calculus | Extended (Proposed) | 4 | `l019_variational_calculus.atp` | Active | manifold, morphism, adjunction, proof |
| L020 | Combinatorics | Extended (Proposed) | 4 | `l020_combinatorics.atp` | Active | category, sheaf, morphism, proof |
| L021 | Higher Category Theory | Foundations | 5 | `l021_higher_category_theory.atp` | Active | category, functor, morphism, adjunction, proof |
| L022 | Topology | Foundations | 5 | `l022_topology.atp` | Active | manifold, morphism, sheaf, proof |
| L023 | Algebraic Topology | Foundations | 5 | `l023_algebraic_topology.atp` | Active | manifold, morphism, functor, proof |
| L024 | Differential Geometry | Foundations | 5 | `l024_differential_geometry.atp` | Active | manifold, morphism, sheaf, proof |
| L025 | Lie Groups | Algebra | 6 | `l025_lie_groups.atp` | Active | manifold, morphism, adjunction, proof |
| L026 | Representation Theory | Algebra | 6 | `l026_representation_theory.atp` | Active | category, functor, morphism, proof |
| L027 | Homological Algebra | Algebra | 6 | `l027_homological_algebra.atp` | Active | category, functor, morphism, proof |
| L028 | Commutative Algebra | Algebra | 6 | `l028_commutative_algebra.atp` | Active | category, morphism, sheaf, proof |
| L029 | Algebraic Geometry | Geometry | 7 | `l029_algebraic_geometry.atp` | Active | manifold, sheaf, morphism, proof |
| L030 | Number Theory | Arithmetic | 7 | `l030_number_theory.atp` | Active | manifold, morphism, sheaf, proof |
| L031 | Functional Analysis | Analysis | 7 | `l031_functional_analysis.atp` | Active | manifold, morphism, adjunction, proof |
| L032 | Operator Algebras | Analysis | 7 | `l032_operator_algebras.atp` | Active | category, morphism, adjunction, proof |
| L033 | Stochastic Processes | Applied | 8 | `l033_stochastic_processes.atp` | Active | manifold, morphism, orbit, proof |
| L034 | Information Theory | Applied | 8 | `l034_information_theory.atp` | Active | manifold, morphism, sheaf, proof |
| L035 | Quantum Mechanics | Applied | 8 | `l035_quantum_mechanics.atp` | Active | manifold, morphism, tensor, proof |

## Tier Structure

- **Tier 1 (L001-L007):** Sevenfold Engine — power series, convergence tests, asymptotics
- **Tier 2 (L008-L010):** Series Extensions — Fourier, complex analysis, summability
- **Tier 3 (L011-L015):** Advanced Mathematics — multivar calc, PDEs, linear algebra, optimization, measure theory
- **Tier 4 (L016-L020):** Extended + Reserved — special functions, numerical methods, dynamical systems, variational calculus, combinatorics
- **Tier 5 (L021-L024):** Foundations — higher category theory, topology, algebraic topology, differential geometry
- **Tier 6 (L025-L028):** Algebra — Lie groups, representation theory, homological algebra, commutative algebra
- **Tier 7 (L029-L032):** Geometry & Analysis — algebraic geometry, number theory, functional analysis, operator algebras
- **Tier 8 (L033-L035):** Applied — stochastic processes, information theory, quantum mechanics

## Dependency Graph (Tier 3)

L013 (Linear Algebra) is the root kernel for Tier 3:

```
L013 ──> L011 (Multivariable Calculus)
L013 ──> L012 (PDEs)
L013 ──> L014 (Optimization)
L013 ──> L015 (Measure & Probability)
```

## Parser Ordering Constraints

See [parser_constraints.md](parser_constraints.md) for rules on declaration
ordering that `.atp` authors must follow to avoid parser pitfalls (e.g.,
category greedy consumption, functor mapping ambiguity).

## Reserved Lambda Domain Rationale (L018-L020)

| Lambda | Domain | Rationale |
|--------|--------|-----------|
| L018 | ODEs & Dynamical Systems | Natural continuation from PDEs (L012); orbits model dynamical flows |
| L019 | Variational Calculus | Bridges optimization (L014) and PDEs (L012); Euler-Lagrange as morphism |
| L020 | Combinatorics & Graph Theory | Transition from continuous to discrete math; simplicial complexes are native to AutoP |
