FAMILY: cohomology
# Stage 5 Problem 1 (DER-14500): Graph tally cohomology H^0 and H^1, constructive component count, and spanning-forest cycle-basis rank

Freeze this text as `claim_v1` for Stage 5 Problem 1 (`DER-14500` on `R4`). No file in `dag/` or `lean4/` is modified by a `swarm3` run.

## Setting and structures

In `DER-13003` (`OmegaCodex.Reasoning.WalkHolonomy`), a finite directed graph `G : Graph n m` has `n` places, `m` links, endpoints `src, tgt : Fin m -> Fin n`, and link tallies `w : Fin m -> Int`. Stage 5 upgrades `DER-13003` to explicit degree-0 and degree-1 integer cohomology on `Fin n` and `Fin m`:

1. **Cochains, coboundary, and `H^1` quotient:**
   - `Cochain0 n := Fin n -> Int`, `Cochain1 m := Fin m -> Int`, and `coboundary0 (G : Graph n m) (phi : Cochain0 n) : Cochain1 m := fun e => phi (G.tgt e) - phi (G.src e)`.
   - `Cohomologous G w1 w2 : Prop := exists phi : Cochain0 n, forall e : Fin m, w1 e - w2 e = coboundary0 G phi e`, `cohomSetoid G`, quotient `H1Class G := Quotient (cohomSetoid G)`, `classOf G`, `zeroClass G`, `addClass`, and `negClass`.
2. **Constructive component count and spanning-forest chord data:**
   - Reachability within `k` steps on `Fin n`, deciding walk connectivity `Nonempty (Walk G u v)` constructively on `Fin n` and computing `compCount G : Nat` as the count of places `v : Fin n` minimal in index within their walk component.
   - Constructive `SpanningForestData G c k` with `c = compCount G` and `n + k = m + c` (rank `k = m + c - n`), carrying component roots, forest-only root routes `treeRoute v : Walk G (rootOf v) v`, and `k` non-forest chord links `chordLink : Fin k -> Fin m` whose closed chord cycles evaluate `[w] : H1Class G` in `Fin k -> Int`.

## Claim CH1

Establish each part in Lean 4.33.0 core (`#print axioms` within `{propext, Quot.sound}`):
1. **Abelian group structure on `H1Class G`, exactness criterion, and `H^0` kernel:** Establish `addClass_assoc`, `addClass_comm`, `zeroClass_add`, `add_negClass`, `exact_iff_class_zero : Exact G <-> classOf G G.w = zeroClass G`, and `h0_ker_iff_walk_constant : (forall e, coboundary0 G phi e = 0) <-> (forall u v, Nonempty (Walk G u v) -> phi u = phi v)`.
2. **Sound and complete constructive `compCount G`:** Show bounded-step reachability on `Fin n` matches `Nonempty (Walk G u v)`, every component contains a unique minimum-index representative, and `compCount G` counts those canonical component representatives.
3. **Explicit spanning-forest cycle-basis bijection (`Bij (H1Class G) (Fin k -> Int)`):** Given `F : SpanningForestData G c k`, show that closed-chord cycle tallies vanish on `coboundary0 G phi`, descend to `H1Class G -> (Fin k -> Int)`, and admit an explicit two-sided inverse assigning chord tallies on the `k` chord links and `0` on forest links (`h1_chord_basis_bij : Bij (H1Class G) (Fin k -> Int)`).
4. **Decided graph fixtures:** Instantiate on `reunion` (`n = 3, m = 3, c = 1, k = 1`, chord tally `38`, nonzero `H1Class`), `chain` (`n = 3, m = 2, c = 1, k = 0`, trivial `H1Class`), and a disconnected 2-component graph (`n = 4, m = 3, c = 2, k = 1`).

## Finite census (`checked_*` Rust test)

In the standalone integer-only Rust test file (`checked_*` and `try_from` only, zero floats), compute constructive component counts `beta_0 = c`, spanning-forest cycle bases, and `beta_1 = m + c - n` across connected, tree, multi-chord, and disconnected graphs (`reunion`, `chain`, `twoComp`, `K_4`, `C_4`, Petersen-scale small fixtures), checking Euler-Poincare balance `n - m = beta_0 - beta_1` and potential reconstruction on zero-class 1-cochains alongside nonzero chord-holonomy witnesses.

## Deliverable

One exact finite/core statement and its terms; standalone integer-only `checked_*` Rust test file; standalone core-only Lean 4.33.0 file naming all selected declarations in `lean_theorems`; a `statement500` summary; and one required JSON record block.