# Finite to continuum: OWED items

Four open obligations found while carrying `atlas/archive/030_finite_to_continuum` into the DAG. Each is an
OWED node with its own admission. Ids: see `ids.json` beside this file.

| Slice | Admission | What is owed | Carried neighbours | Discharge |
|---|---|---|---|---|
| G1 | `dyadic_integer_thread_selection_admission` (a1), `integer_thread_discrete_topology_admission` (a2) | Two routes, kept apart. (a) Discrete: the dual of the discrete group A = Z[1/2]/Z is Z_2 (the threads), whose dual is A again; the integer threads are a proper subgroup Z. Two admissions, owed separately: (a1) selecting Z inside Z_2, where Z keeps the 2-adic topology, its continuous characters are those trivial on some 2^n Z, and its dual is A again; (a2) giving the selected Z the discrete topology, under which its dual is U(1). (b) Topological: with the topology A inherits inside the circle, continuous characters extend to the completion U(1) and are indexed by Z; A is not locally compact, so locally compact reflexivity does not apply to A, and the dual of Z is the completion U(1), not A. | F4 (inverse-of-three thread is no integer's; prefixes are natural), DER-67, OWE-10 | (a1) Lean statement with the integer selection as a hypothesis, the inverse-of-three thread as countermodel. (a2) Statement that the 2-adically continuous characters of Z are those trivial on some 2^n Z, with the discrete topology a separately named hypothesis giving U(1). (b) The topology, the continuous dual Z and the completion to U(1), as named hypotheses or constructions. |
| G2 | `circle_haar_integral_admission` | The circle U(1), its characters `e_k`, normalized Haar measure, and the integral of `e_k` equal to `[k = 0]`, identified with the normalized sums of F3. | F2, F3; legacy Mathlib `atlas/archive/030_finite_to_continuum/lean4/circle_haar.lean` | Statement over a declared analysis host, plus the identification with F3. |
| G3 | `primitive_dyadic_root_tower_admission` | One scalar ring without zero divisors with a compatible primitive 2^n-th root for every n. | F3 (hypothesis of every statement); fixture: Int has no primitive 2^n-th root for n >= 2 | Core-only construction, e.g. `Z[x]/(x^(2^(n-1)) + 1)` and its direct limit, meeting `PrimitiveRoot` at every n. |
| G4 | `declared_regularity_constant_admission` | A true bound on the defect (e.g. `M2 >= |f''|`) or on the finite-size remainder of a named observable. | F7 (understated constant misses), F8 (proxy label) | For a named observable, its regularity bound or a finite certificate of the constant. |

Written arguments already in the repository for G1:
`atlas/finite_obstruction_calculus/witnessed_difference_programme/docs/01_substantiated/cs_q_presentation_completion.md`
(sections 3 and 4) and `lane_e_character_duality_completion.md` in the same folder.
