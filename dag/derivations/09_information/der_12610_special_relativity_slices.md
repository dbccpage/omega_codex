# Special Relativity Slices 6.2, 6.3, and 6.5 (`DER-12610`, `DER-12611`, `DER-12612`)

## Source and Scope

- Lean modules and receipts:
  - `fm/lean/Math/WitnessedDifference/CausalOrder.lean` (`dag/derivations/09_information/causal_order/evidence/lean.json`)
  - `fm/lean/Sciences/Physics/Quantum/NoSignallingCore.lean` (`dag/derivations/09_information/no_signalling_core/evidence/lean.json`)
  - `fm/lean/Math/WitnessedDifference/MyrheimMeyer.lean` (`dag/derivations/09_information/myrheim_meyer/evidence/lean.json`)
- Rust kernels and check: `code/rust/src/spine/information/{causal_order,no_signalling_core,myrheim_meyer}.rs`, `code/rust/checks/checks_g07/tests/test_relativity_m6_m7.rs`.

## Results Checked on Terms

1. **`DER-12610` (Slice 6.2 — Causal order, forward-cone boost invariance, and spacelike non-transitivity)**:
   - Establishes bounded walk transitivity and rank-increasing acyclicity on finite graphs (`reachIn_trans`, `acyclic_rank_irrefl`) vs the 3-vertex cycle self-loop (`cyclic_three_step_self_loop`).
   - On `(1+1)` rational event coordinates `(t, x)` (`OWE-10600`), factors `squaredInterval dt dx = (dt - dx)(dt + dx)`, checks strict partial order laws and orthochronous boost invariance of `timelikeLt` (`boost_preserves_timelikeLt`), and exhibits both spacelike non-transitivity (`spacelike_not_transitive`) and coordinate-time order reversal under `(5/4, 3/4)` (`spacelike_time_order_reverses`).
2. **`DER-12611` (Slice 6.3 — Bipartite no-signalling marginals vs PR-box and signalling boxes)**:
   - Formalizes exact integer-weight bipartite boxes `P(a, b | x, y)` (`NoSignalling`), establishes that local product strategies satisfy `NoSignalling` and obey the deterministic CHSH ceiling `<= 2 D` across all 16 local assignments (`local_product_no_signalling`, `all_16_deterministic_boxes_chsh_le_two`), shows the Popescu-Rohrlich box satisfies `NoSignalling` with `CHSH = 4 D` (`prBox_no_signalling`, `prBox_violates_local_bound`), and contrasts it with a signalling box violating Alice marginal independence (`signallingBox_violates_alice_ns`).
3. **`DER-12612` (Slice 6.5 — Myrheim-Meyer ordering fraction, tie-reporting classifier, Hasse cover, and Mobius inversion)**:
   - Establishes for every `n >= 2` that the `n x n` 2D causal diamond (`N = n^2` vertices) has exact ordering fraction `(n + 3) / (2 (n + 1))` (`diamond_ordering_fraction`), bounded in `(1/2, 3/4)` for all `n >= 4` (`diamond_bounds_of_ge4`), so the tie-reporting rational classifier against `[1, 1/2, 8/35, 1/10]` returns `[1]` at `n = 2`, the exact tie `[1, 2]` at `n = 3`, and `[2]` for `n >= 4` (`diamond_classifier_regimes`).
   - Establishes unique Hasse cover generation and minimality (`hasse_generates_poset`, `hasse_minimal_subrelation`) and exact Mobius inversion on the `2 x 2` diamond (`diamond2_mobius_values`).

## Claim Hygiene Summary

1. **What it supports**: Machine-checked `(1+1)` causal cone invariance, bipartite marginal no-signalling vs Bell/PR separation, and exact finite-diamond Myrheim-Meyer ordering fractions on declared Lorentzian/causal terms.
2. **What it does not support**: Derivation of `(3+1)` Lorentzian signature or Einstein clock synchronization without `OWE-10600` / `IMG-02` terms.
3. **Narrowest defensible claim**: All theorems in `CausalOrder`, `NoSignallingCore`, and `MyrheimMeyer` check in Lean 4.33 core within `{propext, Quot.sound}`, and `test_relativity_m6_m7` checks the finite tables and `n = 2..30` diamond series.
4. **Next test needed**: Extend the Myrheim-Meyer counting identity to `(2+1)` causal intervals and check tie regimes across finite grid resolutions.
