---
id: "DER-44988"
code: "COMP-COUNT-DERIV-LOWER-BOUNDS"
title: "count_deriv_lower_bounds"
stage: "29_computation"
status: "DERIVED"
parents:
  - "OWE-01"
  - "DER-44979"
  - "DER-44984"
children: []
ledger_rows:
  - "N01"
  - "N21"
lean_module: "Computation.CountDerivLowerBounds"
lean_theorems:
  - "nodup_subset_length"
  - "countDeriv_ports_le_peakArity"
  - "countDeriv_pow_ports_le_totalEntries"
  - "countDeriv_local"
  - "ContractionDeriv.leaves_nodup"
  - "shared_port_mem_ports"
  - "contraction_balanced_subtree"
  - "contraction_lower_bound_of_balanced_boundary"
  - "ag23Ten_interior_connected"
  - "graphPortNat_injective"
  - "graphAssemblyNat_length"
  - "graphAssemblyNat_get"
  - "graphAssembly_balanced_boundary_from_cut"
  - "chainBlockCountDeriv_eval"
  - "chain_countDeriv_bounded_arity"
  - "finSum_congr"
  - "finSum_zero"
  - "finSum_add"
  - "finSum_mul_left"
  - "finSum_mul_right"
  - "finSum_swap"
  - "finSum_delta"
  - "hasFactorRank_mul"
  - "hasFactorRank_project_left"
  - "hasFactorRank_project_right"
  - "int_linear_dep_of_lt"
  - "identity_factor_rank_ge"
  - "bitsOfFin_finOfBits"
  - "bitsOfFin_injective"
  - "eqAssign_eq_true_iff"
  - "parallel_eq_factor_rank_ge_two_pow"
  - "countDeriv_factorRank_le_left"
  - "countDeriv_factorRank_le_right"
  - "parallel_eq_countDeriv_ports_ge"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-44988: Treewidth / Balanced-Cut and Factor-Rank Lower Bounds on `CountDeriv`

- **Statement** Establishes two complementary natural-number weighted local-replacement lower-bound theorems on `CountDeriv` (`DER-44984`) together with an explicit constant-arity upper bound on chains: (1) **Read-once `ContractionDeriv` treewidth / balanced-vertex-cut lower bound:** every complete read-once contraction derivation absorbing all reports of `rs` (`rs.length ≥ 2`) contains a `1/3–2/3` balanced subtree whose live ports include every port shared between its absorbed reports and the complement (`ContractionDeriv.leaves_nodup`, `shared_port_mem_ports`, `contraction_balanced_subtree`), forcing `peakArity ≥ b` and `totalEntries ≥ 2^b` whenever every balanced report subset has at least `b` boundary ports (`contraction_lower_bound_of_balanced_boundary`); (2) **Graph-assembly boundary lifting & chain upper bound:** because every nonempty proper subset of `ag23TenPatch`'s 10 reports shares an interior port (`ag23Ten_interior_connected`, exhaustively checked over all `1,024` subsets), any bounded-degree graph assembly (`deg ≤ D`, `2E = Dn`) with `[n/16, 15n/16]` cut expansion `≥ cCut` forces at least `min (E / 12) (min (n / 16) (cCut / D))` boundary ports on every balanced report subset (`graphAssembly_balanced_boundary_from_cut`), contrasting sharply with `chainAssembly (t + 1)`, which admits an explicit `CountDeriv` computing endpoint equality with constant `peakArity ≤ 9` and linear `totalEntries ≤ 9020 * (t + 1)` for every `t : Nat` (`chainBlockCountDeriv_eval`, `chain_countDeriv_bounded_arity`); and (3) **General `CountDeriv` factor-rank lower bound (arbitrary report reuse permitted):** defining exact integer `HasFactorRank` and mechanizing exact `Int` Gaussian elimination (`int_linear_dep_of_lt`) to establish `identity_factor_rank_ge` (`I_N` has integer factor-rank `≥ N`), any `CountDeriv` (not restricted to read-once contractions) that computes `k`-wire parallel equality across ports `0..k-1` vs `k..2k-1` has factor-rank `≥ 2^k` (`parallel_eq_factor_rank_ge_two_pow`) while any `CountDeriv` has factor-rank `≤ 2^|leftPorts|` and `≤ 2^|rightPorts|` (`countDeriv_factorRank_le_left`, `countDeriv_factorRank_le_right`), forcing `ports.length ≥ 2k`, `peakArity ≥ 2k`, and `totalEntries ≥ 2^(2k)` (`parallel_eq_countDeriv_ports_ge`).
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** Extends `CountDeriv` (`DER-44984`) and `ag23TenPatch` (`DER-44979`) with both read-once treewidth/balanced-cut lower bounds and arbitrary-reuse exact-`Int` factor-rank lower bounds, feeding directly into `DER-44989` to instantiate `2^Ω(N_t)` lower bounds on explicit constant-degree expanders. Motivates a bridge to `OWE-51` without settling it.
- **Counterexamples / Excluded Scope** countermodel: `chain_countDeriv_bounded_arity` exhibits exact-multiplicity contraction at constant `peakArity ≤ 9` and linear `totalEntries ≤ 9020 * (t + 1)` on arbitrary-length chains, separating low-treewidth assemblies from expander assemblies (`DER-44989`) and high-factor-rank `k`-wire equality interfaces (`parallel_eq_countDeriv_ports_ge`). obstructs: `contraction_lower_bound_of_balanced_boundary` applies to read-once `ContractionDeriv` trees (exact treewidth/branchwidth of contraction orderings), while `parallel_eq_countDeriv_ports_ge` applies to general `CountDeriv` trees with arbitrary report reuse when the final output table itself realizes a high-factor-rank relation (leaving open whether general non-read-once `CountDeriv` with empty output ports `ports = []` can refute expanders below `2^Ω(n)` via intermediate cancellation-free squaring); neither resolves `OWE-51`.
- **Lean / Rust / Receipt Pointers** [Lean declarations](../../../lean4/Computation/CountDerivLowerBounds.lean) · [Lean receipt](evidence/lean_receipts/computation_count_deriv_lower_bounds_verification.json) · [Working paper](../../../experiments/computation/witnessed_difference_erasure/paper.md)

## §1. Formal Content

Checked in `lean4/Computation/CountDerivLowerBounds.lean` (34 public theorems, 2 with 0 axioms, all within `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`):

1. **Read-once `ContractionDeriv` balanced-separator lower bound (`nodup_subset_length`, `countDeriv_ports_le_peakArity`, `countDeriv_pow_ports_le_totalEntries`, `countDeriv_local`, `ContractionDeriv.leaves_nodup`, `shared_port_mem_ports`, `contraction_balanced_subtree`, `contraction_lower_bound_of_balanced_boundary`):** Establishes the `1/3–2/3` balanced-subtree separator lemma and converts any balanced boundary-port lower bound `b` into `peakArity ≥ b` and `totalEntries ≥ 2^b`.
2. **Graph-assembly boundary lifting and chain upper bound (`ag23Ten_interior_connected`, `graphPortNat_injective`, `graphAssemblyNat_length`, `graphAssemblyNat_get`, `graphAssembly_balanced_boundary_from_cut`, `chainBlockCountDeriv_eval`, `chain_countDeriv_bounded_arity`):** Lifts bounded-degree `[n/16, 15n/16]` graph edge expansion to balanced port boundaries on `graphAssemblyNat edges` (handling split blocks via `ag23Ten_interior_connected` without requiring looplessness) and contrasts it with `chainCountDeriv t` (`peakArity ≤ 9`, `totalEntries ≤ 9020 * (t + 1)`).
3. **Exact `Int` factor-rank and general `CountDeriv` factor-rank lower bound (`finSum_congr`, `finSum_zero`, `finSum_add`, `finSum_mul_left`, `finSum_mul_right`, `finSum_swap`, `finSum_delta`, `hasFactorRank_mul`, `hasFactorRank_project_left`, `hasFactorRank_project_right`, `int_linear_dep_of_lt`, `identity_factor_rank_ge`, `bitsOfFin_finOfBits`, `bitsOfFin_injective`, `eqAssign_eq_true_iff`, `parallel_eq_factor_rank_ge_two_pow`, `countDeriv_factorRank_le_left`, `countDeriv_factorRank_le_right`, `parallel_eq_countDeriv_ports_ge`):** Mechanizes zero-choice integer linear dependence (`int_linear_dep_of_lt`), establishes `rank_Int(I_N) ≥ N`, bounds the factor-rank of any `CountDeriv` (arbitrary report reuse allowed) by `2^|leftPorts|` and `2^|rightPorts|`, and derives `peakArity ≥ 2k` and `totalEntries ≥ 2^(2k)` for `k`-wire parallel equality.

The parallel-equality bound uses the specified left/right split of the `2k` endpoint ports. The chain construction gives an upper bound of nine live ports. Whether nine is the minimum remains open here.

## §2. Verification and Open Scope

- **Lean 4.33.0 build:** `lake build Computation.CountDerivLowerBounds` PASS; receipt `dag/derivations/29_computation/evidence/lean_receipts/computation_count_deriv_lower_bounds_verification.json` (34 theorems, 2 with 0 axioms, `[propext, Quot.sound]`).
- **Instantiation:** Combined with `DER-44989` (`ExplicitExpanderFamily`), `contraction_lower_bound_of_balanced_boundary` and `graphAssembly_balanced_boundary_from_cut` immediately yield `peakArity ≥ N_t / 43` and `totalEntries ≥ 2 ^ (N_t / 43)` on an explicit infinite constant-degree expander family (`expander_contraction_lower_bound`).
- **Open:** Extending `CountDeriv` lower bounds to non-read-once scalar (`ports = []`) refutations of UNSAT expanders (where reports may be multiplied repeatedly and projected to a `0`-port scalar) remains an open technical question; `OWE-51` stays `OPEN_PROOF_OBLIGATION`.
