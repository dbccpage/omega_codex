---
id: "DER-502"
code: "INFO-INTEGER-SOURCE-CODING-BOUND"
title: "Single-Shot Source Coding over Integer Counts: n^n <= 2^(sum n_i l_i) * prod n_i^n_i for Prefix Codes, Met within One Bit per Symbol by Shannon Lengths"
stage: "09_information"
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "Computation.SourceCoding"
lean_file: "../../../fm/lean/Math/Computation/SourceCoding.lean"
receipt: "dag/derivations/09_information/evidence/lean_receipts/computation_source_coding_verification.json"
parents:
  - "OWE-01"
  - "DER-501"
children:
  - "OWE-59"
rust_checks:
  - "code/rust/math/information_theory/information/source_coding.rs"
rust_checks:
  - "code/rust/checks/checks_g02/bin/check_primitive_difference.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-502: Single-Shot Source Coding over Integer Counts

## §1. Mathematical Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), IMPORTED (a literature result that is cited and not carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Setting. A source is a finite list of positive natural counts `n_1, ..., n_k` with total `n = Σ n_i`. Letter `i` has relative frequency `n_i / n`. A code gives letter `i` a codeword of length `l_i`. The cost of the code on the source is the total length

  cost = Σ n_i l_i   (bits, over the n occurrences the source counts).

How the logarithms are cleared (READING; the Lean statements are the integer inequalities, and the real-number statements on the left are not formalised). Write `H = Σ (n_i/n) log2(n/n_i)`.

| real form | multiply by n, exponentiate base 2 |
|---|---|
| `H ≤ Σ (n_i/n) l_i` | `n^n ≤ 2^cost · Π n_i^n_i` |
| `Σ (n_i/n) l_i < H + 1` | `2^cost · Π n_i^n_i < 2^n · n^n` |

since `2^(nH) = n^n / Π n_i^n_i`. Both sides of each integer form are natural numbers.

Statements.

1. Floor on length vectors (`shannon_bound`). If every `n_i > 0`, every `l_i ≤ L` and `Σ 2^(L − l_i) ≤ 2^L`, then `n^n ≤ 2^cost · Π n_i^n_i`.
2. Floor for prefix codes (`source_coding_bound`). If the codewords form a prefix-free list and every `n_i > 0`, then `n^n ≤ 2^cost · Π n_i^n_i` with `l_i` the codeword lengths.
3. Shannon lengths (`shLen`, `shLen_spec`). For `m > 0`, `shLen N m` is the least `l` with `N ≤ m · 2^l`.
4. Shannon lengths satisfy Kraft (`shannon_lengths_kraft`) and come within one bit per symbol (`shannon_lengths_cost`): `2^cost · Π n_i^n_i < 2^n · n^n` for a non-empty source of positive counts.
5. A code exists (`shannon_code_exists`). For a non-empty source of positive counts there is a list of (count, codeword) pairs whose counts are a permutation of the source, whose codewords form a prefix-free list, whose codeword for count `m` has length `shLen n m`, and with `n^n ≤ 2^cost · Π n_i^n_i < 2^n · n^n`. The statement does not say that the codewords are nonempty. For a one-letter source `[n]` the Shannon length is `shLen n n = 0` and the code is the singleton `[[]]` (boundary example below). For two or more letters every count is below `n`, so every Shannon length is at least 1 by the minimality clause of `shLen_spec`; that consequence is read off `shLen_spec` and is not a separate Lean statement.

Minimum, stated as AGENTS.md requires.

- Task: single-shot lossless coding of the letters of the declared source by a prefix-free binary code, with the symbol counts known to the decoder (they are part of the declared source and excluded from the cost below). Two readings of "lossless" are kept apart. (a) An arbitrary-length stream of codewords parses uniquely by DER-501 `prefix_decode_unique` only when no codeword is empty; this holds for the Shannon code of a source of two or more letters. (b) With the symbol count known from outside the stream, the singleton code `[[]]` of a one-letter source is also admitted; that reading is by inspection, not a Lean statement.
- Comparison class: every prefix-free list of `Bool` codewords (statement 2), the singleton `[[]]` included; more widely every length vector that satisfies Kraft at some level (statement 1).
- Cost measure: total length `Σ n_i l_i` in bits.
- Excluded costs: the codebook (the table from letters to codewords), the counts themselves (and with them the symbol count `n` a decoder of reading (b) uses), and any running cost of an encoder or decoder.
- Singleton convention: a one-letter source has one symbol, Shannon length 0, codeword `[]`, Kraft sum `1 = 2^0` at level 0, cost 0, and the floor holds with equality, `n^n = 2^0 · n^n`.
- Value: the floor is statement 1. Shannon lengths meet it within the factor `2^n`, strictly. The exact minimum of the cost over the class (Huffman's code) is not computed.

### Boundary example

Source `[n]` with one letter, `n > 0`. `shLen n n = 0`, since `n ≤ n · 2^0`. Any code that `shannon_code_exists` gives for this source has one pair (its counts are a permutation of `[n]`) whose codeword has length `shLen n n = 0`, so it is `[(n, [])]`: one codeword, of length 0. It is prefix-free; its Kraft sum at level 0 is 1; its cost is 0; the floor `n^n ≤ 2^0 · n^n` holds with equality and the upper side `n^n < 2^n · n^n` holds strictly. DER-501 `prefix_decode_unique` does not apply, because its hypothesis `[] ∉ C` fails: one and two occurrences of the empty codeword both concatenate to the empty string, so the stream does not carry `n`. The coded message is recovered only because the decoder is given `n` with the source, which is a cost excluded above. The Rust checker `code/rust/checks/checks_g07/bin/check_source_coding.rs` carries this example as a finite check.

Layer: structural obstruction (1, 2) and operational specification (3, 4, 5). No physical reading.

## §2. Derivation

### 2.1 Integer AM-GM

`amgm`: for a list `y` of `n` naturals, `n^n · Π y ≤ (Σ y)^n`.

The proof is an induction on the list. With `S` and `P` the sum and product of the first `n` entries and `x` the new one, the hypothesis is `n^n · P ≤ S^n`, and the step needs

  (n+1)^(n+1) · S^n · x ≤ n^n · (S + x)^(n+1)        (`amgm_step`).

Given that, `n^n · [(n+1)^(n+1) · x · P] ≤ (n+1)^(n+1) · x · S^n ≤ n^n · (S+x)^(n+1)`, and `n^n > 0` cancels (`pow_self_pos`; `0^0 = 1`).

`amgm_step` comes from Bernoulli's inequality in homogeneous form,

  (n+1) · a · b^n ≤ a^(n+1) + n · b^(n+1)             (`bernoulli`),

applied at `a = n(S + x)`, `b = (n+1)S`. `bernoulli` is an induction on `n` whose step multiplies the hypothesis by `a` and adds `(n+1) · b^n` times `2ab ≤ a² + b²` (`two_mul_le_sq`). No subtraction is used anywhere; every step is an inequality between sums of monomials.

### 2.2 Integer Gibbs inequality

`gibbs`: for pairs `(n_i, q_i)` with `n_i > 0`,

  n^n · Π q_i^n_i ≤ (Σ q_i)^n · Π n_i^n_i.

With logarithms this is `Σ (n_i/n) log(q_i / (n_i/n)) ≤ log Σ q_i`. The two-point case `gibbs_two`,

  (N+m)^(N+m) · Q^N · q^m ≤ (Q+q)^(N+m) · N^N · m^m,

is `amgm` applied to the list of `N` copies of `Q·m` followed by `m` copies of `q·N` (sum `N·m·(Q+q)`, product `(Qm)^N (qN)^m`), after cancelling `m^N · N^m`. The general case is an induction on the list that merges the first pair into the rest by `gibbs_two` and cancels `N^N`. No division occurs: the rational values `q_i/n_i` of the textbook proof never appear.

### 2.3 The floor

Take `q_i = 2^(L − l_i)` (`weights`). Then `Σ q_i` is the Kraft sum, at most `2^L` by hypothesis, so `(Σ q_i)^n ≤ 2^(Ln)`. And `Π q_i^n_i · 2^cost = 2^(Ln)` (`wprod_cost`), since `(L − l_i) n_i + n_i l_i = L n_i`. Multiplying `gibbs` by `2^cost`:

  n^n · 2^(Ln) ≤ 2^(Ln) · 2^cost · Π n_i^n_i,

and `2^(Ln) > 0` cancels. That is `shannon_bound`. `source_coding_bound` takes `L` to be the largest codeword length and gets the Kraft hypothesis from DER-501 `kraft`.

### 2.4 Attainment

`shLen N m` searches `l = 0, 1, ...` for the first `l` with `N ≤ m · 2^l`, with fuel `N`; since `N < 2^N ≤ m · 2^N` for `m > 0` the search succeeds (`shLen_spec`). Minimality gives `m · 2^l < 2N` when `0 < m ≤ N` (`shLen_upper`).

Kraft: from `n ≤ n_i · 2^(l_i)`, `n · 2^(L − l_i) ≤ n_i · 2^L`; summing, `n · Σ 2^(L − l_i) ≤ 2^L · n` (`kraft_of_dominated`), and `n > 0` cancels (`shannon_lengths_kraft`).

Cost: `2^cost · Π n_i^n_i = Π (n_i · 2^(l_i))^n_i`, and each factor is below `(2n)^n_i`, strictly because `n_i > 0`, so the product is below `(2n)^n = 2^n · n^n` (`cost_upper_le`, `cost_upper_lt`, `shannon_lengths_cost`).

Code: DER-501 `kraft_converse` turns the Shannon lengths into a prefix-free code whose (count, length) pairs are a permutation of the Shannon pairs; cost and `Π n_i^n_i` do not depend on the order (`lsum_perm`, `lprod_perm`), which gives `shannon_code_exists`.

## §3. Lean Correspondence

Module `Computation.SourceCoding` in `../../../fm/lean/Math/Computation/SourceCoding.lean`, receipt `dag/derivations/09_information/evidence/lean_receipts/computation_source_coding_verification.json` (62 theorems for the module; 38 bound to this node, the other 24 to DER-501). Axiom tally for the 38: Quot.sound, propext: 21; propext: 5; none: 12. No `Classical.choice`, no `sorry`, no Mathlib.

Main statements (DERIVED), as written in Lean, with `total src = Σ n_i`, `cost src = Σ n_i l_i`, `selfProd src = Π n_i^n_i` for a list `src` of (count, length) pairs, and `lens cs` the (count, length) pairs of a list `cs` of (count, codeword) pairs:

- `amgm : ∀ y : List Nat, y.length ^ y.length * lprod y ≤ lsum y ^ y.length`
- `gibbs : ∀ (src : List (Nat × Nat)), (∀ p ∈ src, 0 < p.1) → total src ^ total src * wprod src ≤ wsum src ^ total src * selfProd src`
- `shannon_bound (L : Nat) (src : List (Nat × Nat)) (hpos : ∀ p ∈ src, 0 < p.1) (hL : ∀ p ∈ src, p.2 ≤ L) (hk : kraftL L (src.map Prod.snd) ≤ 2 ^ L) : total src ^ total src ≤ 2 ^ cost src * selfProd src`
- `source_coding_bound (cs : List (Nat × List Bool)) (hpos : ∀ p ∈ cs, 0 < p.1) (hpf : PrefixFree (cs.map Prod.snd)) : total (lens cs) ^ total (lens cs) ≤ 2 ^ cost (lens cs) * selfProd (lens cs)`
- `shLen_spec {N m : Nat} (hm : 0 < m) : N ≤ m * 2 ^ shLen N m ∧ ∀ j, j < shLen N m → m * 2 ^ j < N`
- `shannon_lengths_kraft (ns : List Nat) (hne : ns ≠ []) (hpos : ∀ m ∈ ns, 0 < m) (L : Nat) (hL : ∀ p ∈ shannonSrc ns, p.2 ≤ L) : kraftL L ((shannonSrc ns).map Prod.snd) ≤ 2 ^ L`
- `shannon_lengths_cost (ns : List Nat) (hne : ns ≠ []) (hpos : ∀ m ∈ ns, 0 < m) : 2 ^ cost (shannonSrc ns) * selfProd (shannonSrc ns) < 2 ^ lsum ns * lsum ns ^ lsum ns`
- `shannon_code_exists (ns : List Nat) (hne : ns ≠ []) (hpos : ∀ m ∈ ns, 0 < m) : ∃ cs : List (Nat × List Bool), (cs.map Prod.fst).Perm ns ∧ PrefixFree (cs.map Prod.snd) ∧ (∀ p ∈ cs, p.2.length = shLen (lsum ns) p.1) ∧ lsum ns ^ lsum ns ≤ 2 ^ cost (lens cs) * selfProd (lens cs) ∧ 2 ^ cost (lens cs) * selfProd (lens cs) < 2 ^ lsum ns * lsum ns ^ lsum ns`

Supporting statements bound to this node: `lsum_append`, `lprod_append`, `lsum_replicate`, `lprod_replicate`, `lprod_perm`, `le_lsum_of_mem`, `pow_self_pos`, `two_mul_le_sq`, `bernoulli`, `amgm_step`, `gibbs_two`, `total_weights`, `selfProd_weights`, `wsum_weights`, `wprod_cost`, `le_maxLen`, `lens_snd`, `shAux_spec`, `shLen_upper`, `total_shSrc`, `shSrc_fst`, `kraft_of_dominated`, `cost_upper_le`, `cost_upper_lt`.

Decided fixtures (by `decide`):

- `fixture_dyadic_equality`: counts (2, 1, 1), lengths (1, 2, 2): `4^4 = 2^6 · 4`, equality.
- `fixture_dyadic_shannon`: the Shannon lengths of (2, 1, 1) are (1, 2, 2) and the canonical code is `0, 10, 11`.
- `fixture_three_one`: counts (3, 1): Shannon lengths (1, 2), cost 5, `256 ≤ 864 < 4096`; the code `0, 1` has cost 4 and `256 ≤ 432`. Shannon lengths are inside the window and are not the minimum.
- `fixture_kraft_needed`: lengths (1, 1, 2) fail Kraft, the code `0, 1, 10` is not prefix-free, and for counts (2, 1, 1) the conclusion fails: `256 > 128`. The Kraft hypothesis of `shannon_bound` is used.
- `fixture_uniform_eight`: eight letters, one occurrence each: Shannon lengths all 3 and `8^8 = 2^24`, the fixed-width count of DER-184 at `N = 2^3`.
- `fixture_zero_count`: `shLen 4 0 = 4` without meeting `4 ≤ 0 · 2^4`; positivity of the counts is used.

## §4. Rust Counterpart

`code/rust/math/information_theory/information/source_coding.rs`: `shannon_length`, `shannon_lengths`, `total_cost`, `bound_sides`, `floor_holds`, `within_one_bit`, with an exact unsigned integer `Big` for the powers (the crate has no big-integer dependency on this branch). Finite checks, not proofs:

- `floor_on_all_small_sources`: every source of 1 to 4 letters with counts in 1..4 and every length vector in 1..4 that satisfies Kraft meets the floor; some length vectors that fail Kraft break it.
- `shannon_lengths_on_all_small_sources`: every source of 1 to 5 letters with counts in 1..6: Shannon lengths are least, satisfy Kraft, give a prefix-free canonical code, meet the floor and stay strictly inside the one-bit window.
- `equality_on_dyadic_sources`: counts `2^(L − l_i)` with a Kraft sum of exactly `2^L` give equality in the floor. This is a finite check only; the general equality case is not a Lean theorem here.
- the Lean fixtures, repeated.

## §5. Admissions, Neighbours and Labelled Claims

Admissions in the DAG: `S0_lean_core_host`. Named in the Lean file and not priced: `integer_count_source` (the source is a list of positive natural counts; a source with irrational probabilities is outside the statement), `two_separated_marks` (binary code alphabet).

Edges:

- from `OWE-01` (requires_admission): DER-502 names S0_lean_core_host, provided by OWE-01.
- from `DER-501` (derives): `source_coding_bound` uses `kraft`; `shannon_code_exists` uses `kraft_converse`; both nodes share the module Computation.SourceCoding.
- from `DER-184` (extends_to): at a uniform source of `N = 2^k` letters the floor is `N^N ≤ 2^cost`, met with equality by fixed width `k` (`fixture_uniform_eight`); the fixed-width count is the uniform case. Cited, not imported beyond what DER-501 imports.
- to `OWE-59` (motivates_bridge): the single-shot source coding theorem named in OWE-59 (expected code length at least H, achievable within one bit) is carried for sources given by integer counts, with the logarithms cleared; no real-number host is used. What OWE-59 still owes: entropy as a real-valued function, sources with irrational probabilities, block coding and limits, and the noisy channel coding theorem.

IMPORTED, not carried: Shannon 1948 (the asymptotic source coding theorem and the channel coding theorem), Huffman 1952 (the exact minimum), McMillan 1956 (the floor for every uniquely decodable code).

## §6. Legacy Differences and Falsification Boundary

New derivation; no legacy Lean or Rust is reconstructed. The legacy entropy code keeps the logarithm and encloses it: anomalon@cdbd787a9f011d6e3391db12a04d3c9e5436e8a5 `omega_engine/crates_rs/omega_finite_probability/src/log_form.rs` writes the entropy of a rational distribution as a rational combination of logarithms of primes with interval enclosures, and TFQM@e45ed2e133920aa3790af8c5e072ee9829898490 `code/rust/math/finite_probability/entropy_exact.rs` gives rational series bounds for a spectrum's entropy. Neither states a coding bound. Here the logarithm is cleared, so nothing of theirs is reused.

What is not recovered:

- No limit theorem. Nothing is said about coding blocks of length `N` as `N` grows, about typical sets, or about rates.
- No real-valued entropy. `H` appears only in the reading of §1; the Lean statements are inequalities between natural numbers. Two sources cannot be compared by entropy with these statements except through such inequalities.
- No source with an irrational probability.
- No statement about the exact minimum cost (Huffman), and no statement of when the floor is met with equality beyond the decided fixtures and the finite Rust check on dyadic sources.
- The floor is over prefix-free codes (or Kraft length vectors), not over every uniquely decodable code.
- "Single-shot" here means: one letter is coded at a time, and the cost is summed over the `n` occurrences the source counts. No probabilistic model of a source emitting letters is formalised; `n_i / n` is a relative frequency of a declared list of counts.
- The codebook is not priced. A code built from the counts must be shared with the decoder, and that cost is outside the measure.
- Stream decoding is claimed only for codes without the empty codeword (DER-501 `prefix_decode_unique`). `shannon_code_exists` does not state that its codewords are nonempty; for a one-letter source the code is `[[]]`, and only the single-shot reading with an externally known symbol count applies (boundary example, §1).
- No channel coding, no physical or thermodynamic reading.

Falsification boundary: the receipt fails if a theorem is removed, renamed or gains an axiom. `fixture_kraft_needed` and `fixture_zero_count` show that the Kraft hypothesis and the positivity of counts are used.
