FAMILY: relativity
# Stage 7 Problem 4 (DER-14703): Dyadic thread subgroup selection and discrete retopologization prices retiring OWE-47 on R5 as NEEDED

Freeze this text as `claim_v1` for Stage 7 Problem 4 (`DER-14703` on `R5`). No file in `dag/` or `lean4/` is modified by a `swarm3` run.

## Setting and structures

Stage 7 addresses the two main-line `R5` terms supplied by `OWE-47` (`FTC-INTEGER-SELECTION-ON-DYADIC-DUAL`) on top of `DER-177` (`FiniteToContinuum.DyadicDualThreads`):
- `(a1)` `dyadic_integer_thread_selection_terms`: selecting the integer thread subgroup `Z` inside the abelian group `Thread` of compatible dyadic tower indices `t_{n+1} mod 2^n = t_n`;
- `(a2)` `integer_thread_discrete_topology_terms`: replacing the inherited 2-adic subgroup topology on `Z` (where neighbourhoods of `0` are `2^n Z`) with the discrete topology so non-dyadic characters become continuous.

1. **Abelian group structure on `Thread` and `intThread` subgroup embedding (`(a1)`):**
   - Equip `Thread` with extensionality `Thread.ext`, `zeroThread`, `addThread T S` (`(T.t n + S.t n) % 2^n`), and `negThread T` (`(2^n - T.t n) % 2^n`).
   - Define `IsIntegerThread (T : Thread) : Prop := exists m : Int, T = intThread m`.
2. **2-adically locally constant vs discrete modular characters of `Int` (`(a2)`):**
   - For `M : Nat`, define `ModChar M := { chi : Int -> Fin M // 0 < M /\ forall a b : Int, (chi (a + b)).val = ((chi a).val + (chi b).val) % M }`.
   - Define `TwoAdicContinuous {M : Nat} (chi : ModChar M) : Prop := exists n : Nat, forall m : Int, (chi.val (((2 : Int) ^ n) * m)).val = 0` (vanishing on a 2-adic neighbourhood `2^n Z`), versus discrete continuity (satisfied at `n = 0` on `{0}`, hence by every `chi : ModChar M`).

## Claim REL4

Establish each part in Lean 4.33.0 core (`#print axioms` within `{propext, Quot.sound}`):
1. **Group structure on `Thread`, injective homomorphism `intThread`, and prefix-indistinguishable non-integer witness (`(a1)` -> `NEEDED DER-14703`):**
   - Establish `addThread_assoc`, `addThread_comm`, `zeroThread_add`, `add_negThread` on `Thread`, together with `intThread_zero`, `intThread_add`, and `intThread_injective` (`intThread a = intThread b -> a = b`).
   - Show `IsIntegerThread` is a proper subgroup: closed under `zeroThread`, `addThread`, and `negThread`, while `not_isIntegerThread_thirdThread : ¬ IsIntegerThread thirdThread`, yet `thirdThread_prefix_indistinguishable : forall N : Nat, exists T : Thread, IsIntegerThread T /\ forall j, j <= N -> T.t j = thirdThread.t j`.
2. **Separation of 2-adic character continuity from discrete character continuity (`(a2)` -> `NEEDED DER-14703`):**
   - Construct standard modular characters `dyadicModChar (k : Nat) (r : Nat) : ModChar (2 ^ k)` and establish `dyadicModChar_twoAdicContinuous` showing EVERY character in `ModChar (2 ^ k)` is `TwoAdicContinuous` (vanishing on `2^k Z`).
   - Establish `twoAdicContinuous_mod3_trivial`: for every `chi : ModChar 3`, `TwoAdicContinuous chi -> forall m : Int, (chi.val m).val = 0` (because `2^(2q)` or `4^n = 1 mod 3` / `gcd(2^n, 3) = 1`, specifically `2^(2*n) % 3 = 1`, so `chi(2^n * m) = 0` forces `chi(m) = 0` for all `m`).
   - Construct `mod3Generator : ModChar 3` (`m |-> ((m % 3).toNat)`), showing `(mod3Generator.val 1).val = 1 != 0` and `not_twoAdicContinuous_mod3Generator : ¬ TwoAdicContinuous mod3Generator`, establishing that `(a1)` integer selection with its inherited 2-adic topology still kills all mod-3 characters, so `(a2)` discrete retopologization is separately needed (`OWE-47` both terms -> `NEEDED DER-14703`).

## Finite census (`checked_*` Rust test)

In the standalone integer-only Rust test file (`checked_*` and `try_from` only, zero floats), verify `Thread` group laws and `thirdThread` prefix matching up to dyadic level `n = 12` (`2^12 = 4,096`), and run the exact modular-character census for `M = 1..=16`: for each modulus `M`, enumerate all `M` homomorphisms `Int -> Z/M`, count how many vanish on `2^n Z` for some `n <= 16` (`TwoAdicContinuous` count = `2^{v_2(M)}`, the largest power of `2` dividing `M`) versus total discrete characters (`M`), confirming `TwoAdicContinuous = M` iff `M` is a power of `2` (`1, 2, 4, 8, 16`) and `TwoAdicContinuous = 1` (trivial character only) for every odd `M` (`1, 3, 5, 7, 9, 11, 13, 15`), summing across `M = 1..=16` to `43` 2-adic-continuous characters out of `136` discrete characters.

## Deliverable

One exact finite/core statement and its terms; standalone integer-only `checked_*` Rust test file; standalone core-only Lean 4.33.0 file naming all selected declarations in `lean_theorems`; a `statement500` summary; and one required JSON record block.
