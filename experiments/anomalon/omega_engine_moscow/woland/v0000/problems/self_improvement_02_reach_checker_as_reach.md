FAMILY: self_improvement
# Stage 10 Problem 2 (DER-14901): Finite Codex rewrite rule system checking ReachCertificate as Reach

Freeze this text as `claim_v1` for Stage 10 Problem 2 (`DER-14901` on `R7`, first derived slice toward `IMG-10`, `holds_on: ["S0_lean_core_host"]`). No file in `dag/` or `lean4/` is modified by a `swarm3` run.

## Setting and structures

On the `Computation.Rewriting` (`DER-182`) and `Computation.ReachCertificate` (`DER-702`, `DER-703`) rewriting model:
- `Word := List Nat`, `Rules := List (Word x Word)`, `Move := Nat x Nat`.
- `Step R w w' := exists u v l r, R l r /\ w = u ++ l ++ v /\ w' = u ++ r ++ v`.
- `Reach R` is the reflexive-transitive closure of `Step R` (`refl`, `tail`), `inRules RL l r := (l, r) in RL`, and `Irreducible R w := forall w', not Step R w w'`.
- `stripPrefix`, `applyMove`, `run`, and `check (RL : Rules) (s t : Word) (c : List Move) : Bool` (together with `swapRules : Rules := [([1, 2], [2, 1])]`).

Construct a **single fixed finite mark alphabet `Mark`**, a **single fixed finite rule list `checkerRules : List (List Mark x List Mark)`**, a **word encoding `encodeCheckerWord (RL : Rules) (s t : Word) (c : List Move) : List Mark`**, and two distinct terminal marks `acceptMark` and `refuseMark` such that:
1. **Unary data and section layout:**
   - Every `n : Nat` is encoded over passive marks `{u, wSep}` as `encodeNat n := List.replicate n .u ++ [.wSep]`, so `encodeWord (a ++ b) = encodeWord a ++ encodeWord b` and `encodeWord` is injective and prefix-free (`encodeWord w = encodeWord l ++ rest <-> exists v, w = l ++ v /\ rest = encodeWord v`).
   - `encodeRule (l, r) := encodeWord l ++ [.rMid] ++ encodeWord r ++ [.rEnd]`, `encodeRules RL := RL.flatMap encodeRule`, `encodeMove (i, k) := encodeNat i ++ encodeNat k`, `encodeCert c := c.flatMap encodeMove`.
   - `encodeCheckerWord RL s t c := [bL] ++ encodeWord t ++ [bTW, curW] ++ encodeWord s ++ [bWR, curR] ++ encodeRules RL ++ [bRC, hStep] ++ encodeCert c ++ [bR]` contains `1` active head mark (`hStep`) and passive tape/cursor delimiters.
2. **Deterministic single-head simulation of `ReachCertificate.check`:**
   - Every rule `(l, r)` in `checkerRules` has LHS of length `2` containing `1` active mark and `1` passive mark (each active mark strictly right-looking `[a, x]` or strictly left-looking `[x, a]`, never both), distinct LHS patterns, and RHS with at most `1` active mark (`0` active marks only when rewriting `[bL, wipeAccL] -> [acceptMark]` or `[bL, wipeRefL] -> [refuseMark]`).
   - The finite rules execute: (a) rule lookup `RL[i]?` via `curR` (refusing via `wipeRefR -> [refuseMark]` if `i >= RL.length`); (b) offset positioning `w.take k` / `w.drop k` via `curW` (clamping `k >= w.length` at `bWR`); (c) prefix matching `stripPrefix l_i (w.drop k)` symbol-by-symbol in `{u, wSep}` (refusing on mismatch or end-of-word); (d) replacement by `r_i` at `curW` and cursor reset; and (e) when `certTape` is empty, erasing `rulesTape` and comparing `currWord` with `targetWord` symbol-by-symbol (`[acceptMark]` on match, `[refuseMark]` on mismatch).

## Claim SI2 (`DER-14901` on `R7`, first derived slice toward `IMG-10`)

Establish each part in Lean 4.33.0 core (kernel dependency footprint within `{propext, Quot.sound}`):
1. **Determinism and unique normal forms:**
   - `step_deterministic_of_active_le_one`: on any word `w` with `activeCount w <= 1`, `Step (inRules checkerRules) w w1 -> Step (inRules checkerRules) w w2 -> w1 = w2`, and `Step` preserves `activeCount <= 1`.
   - `acceptMark_irreducible`, `refuseMark_irreducible`, and `reach_unique_nf`: any two irreducible words reachable from an `activeCount <= 1` configuration coincide.
2. **Completeness for both verdicts:**
   - `checker_accept_of_check_true`: `check RL s t c = true -> Reach (inRules checkerRules) (encodeCheckerWord RL s t c) [acceptMark]`.
   - `checker_refuse_of_check_false`: `check RL s t c = false -> Reach (inRules checkerRules) (encodeCheckerWord RL s t c) [refuseMark]`.
3. **Soundness and self-checking equivalence:**
   - `reach_accept_implies_check_true`: `Reach (inRules checkerRules) (encodeCheckerWord RL s t c) [acceptMark] -> check RL s t c = true` (hence `Reach (inRules RL) s t` via `check_sound`).
   - `reachChecker_iff_check`: `Reach (inRules checkerRules) (encodeCheckerWord RL s t c) [acceptMark] <-> check RL s t c = true`.
   - `exists_reachChecker_iff_reach`: `(exists c, Reach (inRules checkerRules) (encodeCheckerWord RL s t c) [acceptMark]) <-> Reach (inRules RL) s t`.
4. **Executable concrete fixtures:**
   - Kernel-decided `Reach` runs showing `swapRules` `[1, 2, 2] -> [2, 2, 1]` with `[(0, 0), (0, 1)]` reaches `[acceptMark]` under `checkerRules`, while wrong rule index `(1, 0)`, wrong offset `(0, 1)`, wrong target `[2, 1, 2]`, and a truncated certificate move reach `[refuseMark]` and do not reach `[acceptMark]`.

## Finite census (`checked_*` Rust test)

In the standalone integer-only Rust test file (`checked_*` and `try_from` only, zero floats), build the exact finite `checkerRules` table and `encode_checker_word` encoder, replay concrete `Step` sequences to `[acceptMark]` on `swapRules` and `[refuseMark]` on all negative controls (wrong rule index, wrong offset, wrong target, truncated malformed certificate), and run an exhaustive small census over `1`-rule systems (`RL` of 0 or 1 rule with sides over `{0, 1}` up to length 2), start/target words of length at most 2, and certificates of length at most 2 checking `100%` parity between `checkerRules` reachability and `ReachCertificate::check`.

## Deliverable

One exact finite/core statement and its terms; standalone integer-only `checked_*` Rust test file; standalone core-only Lean 4.33.0 file naming all selected declarations in `lean_theorems`; a `statement500` summary; and one required JSON record block.
