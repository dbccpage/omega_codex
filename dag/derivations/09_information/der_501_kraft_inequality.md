---
id: "DER-501"
code: "INFO-KRAFT-PREFIX-CODES"
title: "Kraft's Inequality for Prefix-Free Binary Codes, Its Converse by the Canonical Code, and Unique Decoding"
stage: "09_information"
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "Computation.SourceCoding"
lean_file: "../../../fm/lean/Math/Computation/SourceCoding.lean"
receipt: "dag/derivations/09_information/evidence/lean_receipts/computation_source_coding_verification.json"
parents:
  - "OWE-01"
  - "DER-184"
children:
  - "DER-502"
  - "OWE-59"
rust_checks:
  - "code/rust/math/information_theory/information/source_coding.rs"
rust_checks:
  - "code/rust/checks/checks_g02/bin/check_primitive_difference.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-501: Kraft's Inequality for Prefix-Free Binary Codes, Its Converse by the Canonical Code, and Unique Decoding

## §1. Mathematical Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), IMPORTED (a literature result that is cited and not carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Setting. A code is a finite list `C` of codewords, each a list of `Bool`. It is prefix-free (`PrefixFree C`) when, for any two positions of the list, neither codeword is a prefix of the other. Two equal codewords at different positions are therefore excluded. For a level `L` the Kraft sum of a list of lengths is the natural number

  kraftL L ls = Σ 2^(L − l) over l in ls,

and `kraftSum L C` is the Kraft sum of the lengths of the codewords of `C`. Dividing by `2^L` gives the usual `Σ 2^(−l)`; the scaled form keeps every term a natural number.

Statements.

1. Kraft's inequality (`kraft`). If `C` is prefix-free and every codeword has length at most `L`, then `kraftSum L C ≤ 2^L`.
2. Converse (`kraft_converse`). If labelled lengths `(x_i, l_i)` have every `l_i ≤ L` and `kraftL L (l_1..l_k) ≤ 2^L`, then `kraftCode L` returns labelled codewords that are prefix-free and whose (label, length) pairs are a permutation of the input.
3. Both directions (`kraft_iff`). For lengths at most `L`: some prefix-free code has those lengths (up to the order of the list) exactly when `kraftL L ls ≤ 2^L`.
4. Lossless decoding (`prefix_decode_unique`). If `C` is prefix-free and does not contain the empty word, two sequences of codewords of `C` with the same concatenation are the same sequence.

`PrefixFree` alone does not exclude the empty word: the singleton code `[[]]` is prefix-free (a list of one entry has no two positions to compare), and by `prefixFree_nil_mem` it is the only prefix-free code that contains `[]`. Statements 1 to 3 include it. Statement 4 carries the extra hypothesis `[] ∉ C`, and the uniqueness of the parse of an arbitrary-length stream of codewords is stated only under that hypothesis.

### Boundary example

- The code `C = [[]]`: one codeword, of length 0. `PrefixFree C` holds, and at level `L = 0` the Kraft sum is `2^(0 − 0) = 1 = 2^0`, so `kraft` holds with equality.
- The hypothesis `[] ∉ C` of `prefix_decode_unique` fails. The sequences `u = [[]]` and `v = [[], []]` are both sequences of codewords of `C`, and `u.flatten = v.flatten = []`, yet `u ≠ v`. A stream over this code does not determine how many codewords it holds.
- What remains is a single-shot reading: if the number of symbols is known to the decoder from outside the stream, the only sequence of that length over `[[]]` is the one sent. That reading is not a Lean statement in this module; it follows from `prefixFree_nil_mem` by inspection.

So two readings are kept apart in this paper and in DER-502: (a) uniquely parsed streams of arbitrary length, which need nonempty codewords (`prefix_decode_unique`), and (b) a single-shot code, or a stream whose symbol count is known externally, where the singleton `[[]]` is admitted.

Layer: structural obstruction (1) and operational specification (2, 4). No physical reading.

## §2. Derivation

### 2.1 Kraft's inequality by splitting on the first bit

`branch b C` keeps the codewords of `C` that start with the bit `b` and removes that bit. Three facts carry the proof.

- `mem_branch`: `t ∈ branch b C` exactly when `b :: t ∈ C`.
- `prefixFree_branch`: a branch of a prefix-free code is prefix-free, because `b :: s` is a prefix of `b :: t` exactly when `s` is a prefix of `t`.
- `prefixFree_nil_mem`: a prefix-free code that contains the empty word is `[[]]`, because the empty word is a prefix of every word.

If the empty word is not in `C`, every codeword starts with a bit, and a codeword of length `l + 1` contributes `2^((L+1) − (l+1)) = 2^(L − l)` to the Kraft sum of its branch one level down. So (`kraftSum_split`)

  kraftSum (L+1) C = kraftSum L (branch false C) + kraftSum L (branch true C).

`kraft` is then an induction on `L`. If the empty word is in `C`, then `C = [[]]` and the sum is `2^L`. Otherwise, at `L = 0` the code is empty and the sum is 0; at `L + 1` the two branches are prefix-free with lengths at most `L`, so each has Kraft sum at most `2^L`, and the total is at most `2^L + 2^L = 2^(L+1)`.

This is the counting argument of the usual proof (the length-`L` extensions of distinct codewords are disjoint) arranged so that no set of words is ever built.

### 2.2 The converse by the canonical code

A word `w` of length at most `L` owns the block of length-`L` words that extend it. Reading words big-endian (`bval`), the block starts at `start L w = bval w · 2^(L − |w|)` and has `2^(L − |w|)` members. If `c` is a prefix of `d` then the block of `d` lies inside the block of `c` (`start_of_prefix`):

  start L c ≤ start L d < start L c + 2^(L − |c|).

The proof writes `d = c ++ e`, uses `bval (c ++ e) = bval e + 2^|e| · bval c` (`bval_append`, from `ofBits_append`) and `bval e < 2^|e|` (`bval_lt`).

`canon L a` reads labelled lengths in the given order and hands out consecutive blocks: the length `l` gets the word of length `l` with value `a / 2^(L − l)` and the next free position becomes `a + 2^(L − l)`. `canon_spec` states that when the lengths are sorted ascending, each `2^(L − l)` divides `a`, and `a` plus the Kraft sum is at most `2^L`, then

- the word lengths are the requested lengths, in order,
- every word of the output has `start` at least `a`, and
- the output is prefix-free.

Sorting matters for the divisibility: after a block of size `2^(L − l)` is handed out, the next position is a multiple of every later, smaller block size. Prefix-freeness follows from `start_of_prefix`: the head word's block is `[a, a + 2^(L − l))` and every later word starts at or after its end, so neither can be a prefix of the other.

`isort` is insertion sort by length; `isort_perm` and `isort_sorted` say it permutes and sorts. The Kraft sum does not depend on the order (`kraftL_perm`, from `lsum_perm`). `kraftCode L src = canon L 0 (isort src)` and `kraft_converse` put these together.

### 2.3 Unique decoding

`prefixFree_eq`: in a prefix-free code, a codeword that is a prefix of a codeword is that codeword. If `a ++ u' = b ++ v'` with `a`, `b` codewords, both are prefixes of the same word, so one is a prefix of the other, so `a = b`, and the tails agree. Induction on the sequence gives `prefix_decode_unique`. The empty word is excluded because `[[]]` is prefix-free and its stream carries no count: one, two or any number of empty codewords concatenate to the empty word (see the boundary example in §1).

## §3. Lean Correspondence

Module `Computation.SourceCoding` in `../../../fm/lean/Math/Computation/SourceCoding.lean`, receipt `dag/derivations/09_information/evidence/lean_receipts/computation_source_coding_verification.json` (62 theorems for the module; 24 bound to this node, the other 38 to DER-502). Axiom tally for the 24: Quot.sound, propext: 17; propext: 6; none: 1. No `Classical.choice`, no `sorry`, no Mathlib.

Main statements (DERIVED), as written in Lean:

- `kraft : ∀ (L : Nat) (C : List (List Bool)), PrefixFree C → (∀ c ∈ C, c.length ≤ L) → kraftSum L C ≤ 2 ^ L`
- `kraft_converse {α : Type} (L : Nat) (src : List (α × Nat)) (hL : ∀ p ∈ src, p.2 ≤ L) (hk : kraftL L (src.map Prod.snd) ≤ 2 ^ L) : PrefixFree ((kraftCode L src).map Prod.snd) ∧ ((kraftCode L src).map (fun p => (p.1, p.2.length))).Perm src`
- `kraft_iff (L : Nat) (ls : List Nat) (hL : ∀ l ∈ ls, l ≤ L) : (∃ C : List (List Bool), PrefixFree C ∧ (C.map List.length).Perm ls) ↔ kraftL L ls ≤ 2 ^ L`
- `prefix_decode_unique {C : List (List Bool)} (hpf : PrefixFree C) (hnil : [] ∉ C) : ∀ (u v : List (List Bool)), (∀ w ∈ u, w ∈ C) → (∀ w ∈ v, w ∈ C) → u.flatten = v.flatten → u = v`

Supporting statements bound to this node: `lsum_perm`, `kraftL_cons`, `kraftL_perm`, `mem_branch`, `prefixFree_branch`, `prefixFree_nil_mem`, `kraftSum_split`, `prefixFree_eq`, `ofBits_append`, `word_length`, `bval_word`, `bval_lt`, `bval_append`, `start_of_prefix`, `canon_spec`, `ins_perm`, `isort_perm`, `ins_sorted`, `isort_sorted`.

Decided fixture: `fixture_code_prefix_free` (the code `0, 10, 11` is prefix-free and its Kraft sum at level 2 is exactly `2^2`).

## §4. Rust Counterpart

`code/rust/math/information_theory/information/source_coding.rs`: `is_prefix_free`, `kraft_sum`, `kraft_holds`, `canonical_code`. Finite checks, not proofs:

- `kraft_on_all_small_codes`: every list of 1 to 3 codewords of length at most 3 (15 words); each prefix-free list satisfies Kraft.
- `canonical_code_on_all_small_length_vectors`: every length vector with up to 5 entries in 0..4; the canonical code is built exactly when Kraft holds, is prefix-free and has the given lengths.

The Rust builder returns codewords in the input order; the Lean statement returns them in sorted order with their labels.

The Rust checker `code/rust/checks/checks_g07/bin/check_source_coding.rs` carries the boundary example of §1 as a finite check: `[[]]` is prefix-free with Kraft sum `1 = 2^0`, and the sequences `[[]]` and `[[], []]` have the same concatenation.

## §5. Admissions, Neighbours and Labelled Claims

Admissions in the DAG: `S0_lean_core_host`. Named in the Lean file and not priced: `two_separated_marks` (the code alphabet is `Bool`, as in DER-184).

Edges:

- from `OWE-01` (requires_admission): DER-501 names S0_lean_core_host, provided by OWE-01.
- from `DER-184` (derives): imports Computation.BinaryCoding and uses `toBits`, `ofBits`, `ofBits_toBits`, `ofBits_lt`, `toBits_length` for the big-endian words of the canonical code.
- to `DER-502` (derives): `source_coding_bound` uses `kraft`; `shannon_code_exists` uses `kraft_converse`.
- to `OWE-59` (motivates_bridge): OWE-59 names Kraft's inequality as its first discharge step and notes it is rational; this node carries it, in both directions, for prefix-free codes.

IMPORTED, not carried: McMillan 1956, the same inequality for every uniquely decodable code. Here the comparison class is prefix-free codes only.

## §6. Legacy Differences and Falsification Boundary

New derivation; no legacy Lean or Rust is reconstructed. Read and found to carry no Kraft sum or prefix code: anomalon@cdbd787a9f011d6e3391db12a04d3c9e5436e8a5 `omega_engine/crates_rs/omega_finite_probability` and TFQM@e45ed2e133920aa3790af8c5e072ee9829898490 `code/rust/src/finite_probability`.

What is not claimed:

- Nothing for codes that are uniquely decodable and not prefix-free.
- Nothing for alphabets other than two marks.
- No infinite code and no countable Kraft sum.
- `kraft_iff` matches lengths up to the order of the list; it does not say which codeword goes to which letter beyond the labelled form in `kraft_converse`.
- `prefix_decode_unique` is uniqueness of the parse, for codes without the empty word. No decoder is run and no cost of decoding is stated.
- Nothing is stated in Lean for the singleton `[[]]` beyond Kraft (equality at level 0); its single-shot reading with an externally known symbol count is by inspection (boundary example, §1).

Falsification boundary: the receipt fails if a theorem is removed, renamed or gains an axiom. The fixture `fixture_kraft_needed` (bound to DER-502) records lengths `(1, 1, 2)` with Kraft sum 5 > 4 and a non-prefix-free code of those lengths.
