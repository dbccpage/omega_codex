# Involution primitive and WIR primitive: research record

Copied on 2026-11-11 from the project Library folder `involution_primitive`, byte for byte,
at Jeremy's request, so that the education wiki can link to files in this repository.
This folder is a research record. It is not itself a DAG node. Pieces taken from it are
registered elsewhere: the pointing floor is DER-331, the exchange sign character is DER-330,
located cell prices are DER-400, unordered pointings (section E) are DER-704, the one-way reading against the nine readings (section B) is DER-705, and the one-way rebuild agreement (N8) is DER-706. The fixture names `oLoop_o`, `d2Bare_o`, `d2Merged_o`, `s2_back` and `uhom_ext` are already theorems of DER-705 and DER-704; OWE-3977 records that citation. The
involution trial, this review prompt, and the 50-step reading order are not nodes. The Lean
files named below live in `lean4/Handoffs/InvolutionPrimitive/`.

| File | What it is |
|---|---|
| `WIR_PRIMITIVE_PROMPT.md` | The question: what is primitive in the pointed witnessed irreflexive relation. Defines K1 to K6 and cites E1 to E12. |
| `WIR_PRIMITIVE_ANSWER_fable.md` | The referee answer of 2026-11-11, written against omega_codex `f74d69d`. |
| `WirPrimitiveChecks.lean` | Lean check file for that answer. Imports `WitnessedDifference.NineReadings` (DER-103) and `WitnessedDifference.PointedInitiality` (DER-102). |
| `evidence/WirPrimitiveChecks.axioms.txt` | The axiom report recorded with the answer. |
| `FINDINGS.md` | Earlier findings: the involution is derived, not primitive. |
| `EXISTING_WORK_AUDIT.md` | What the repositories already held on the involution. |
| `InvolutionPrimitiveTrial.lean` | Trial Lean file for the findings. No imports. |
| `GEMINI_PROMPT_round3.md` | A review prompt used in that discussion. |
| `evidence/InvolutionPrimitiveTrial.axioms.txt` | Added in the post-merge review: the axiom report for all 26 theorems of the trial file. |
| `PostMergeReviewChecks.lean` | Added in the post-merge review: one counterexample to a sentence of `FINDINGS.md` (see the review section below). |
| `sign_slice/sign_register.py` | An early draft of the registration script for DER-330, the exchange sign character. DER-330 and its module `WitnessedDifference.ExchangeSignCharacter` are on main since PR #52. The draft differs from what was registered (it names 15 theorems and omits `scripts/check_exchange_sign_character.py`; the registered module has more theorems, including the three-point statements). The record of DER-330 is its DAG node and receipt, not this script, and the script should not be run. |

## Check run on 2026-11-11

On main `ac02099`, Lean 4.33.0, after `lake build WitnessedDifference.NineReadings WitnessedDifference.PointedInitiality`:

```text
lake env lean research/involution_primitive/WirPrimitiveChecks.lean      exit 0
lake env lean research/involution_primitive/InvolutionPrimitiveTrial.lean exit 0
```

`WirPrimitiveChecks.lean` printed 85 axiom lines: 49 with no axioms, 35 with `propext`,
1 with `Quot.sound`, and no other axiom. This is one local compile on a Windows checkout.
It is not a receipt, and no mutation test was run.

## Post-merge review, 2026-11-11

Run on main `2deba4b` with Lean 4.33.0 on Linux, after PR #56 was merged. The files copied
from the Library are left as they were. Corrections are recorded here.

What was checked and holds:

- `WirPrimitiveChecks.lean` compiles with exit 0. Its 85 theorems all have a `#print axioms`
  line, and the output is identical to `evidence/WirPrimitiveChecks.axioms.txt`: 49 with no axioms,
  35 with `propext`, 1 with `Quot.sound`.
- `InvolutionPrimitiveTrial.lean` compiles with exit 0. All 26 theorems were checked, not
  only the 9 the file prints: 17 with no axioms, 5 with `propext`, 3 with `propext` and
  `Quot.sound`, 1 with `Quot.sound` (`evidence/InvolutionPrimitiveTrial.axioms.txt`).
- Neither file contains `sorry`, `Classical`, `native_decide` or a declared axiom.
- Every Lean name cited in `WIR_PRIMITIVE_ANSWER_fable.md` exists with the statement the
  table gives, and the Axioms column of its N-table matches the compiler for N1 to N38.
- The eighteen cells of reading O are all present: 2 implications and 16 countermodels.
- Every DAG id cited in the four documents exists with the content described.

Corrections:

1. `FINDINGS.md` line 3 and the wiki said the trial file has 21 theorems. It has 26.
2. `FINDINGS.md` section 2, item 3, says that passing from `s ≠ id` to a moved point "needs"
   decidable equality and a listed carrier. Only sufficiency is proved
   (`moved_of_ne_id_list`). Read "needs" as "is obtained here from".
3. `FINDINGS.md` section 3 says that without `DecidableEq` "the swap can't be defined". For
   a particular carrier this is false: `PostMergeReviewChecks.lean` gives a fixed-point-free
   involution on `Nat → Bool` that exchanges two distinct points, with no decidable equality
   assumed (`involution_without_decidable_eq`). What decidable equality pays for is the
   transposition that fixes every other point, uniformly in the carrier. The verdict
   "derived, not primitive" does not rest on this sentence and is unchanged.
4. The trial file's comment on `nfMul` calls the two normal forms "the initial model". No
   initiality statement is proved there; the three lemmas are the XOR law on `Bool`.
5. `FINDINGS.md` section 6 cites `Occ`, `relation_is_truncation`, `no_observer_free_criterion`
   and `occurrence_not_decodable`. Those names belong to a Library file (`PreWitnessLadder`)
   that is not in this repository. The registered statements are `W_is_truncation`,
   `no_readout_uniform_criterion` and `occurrence_not_decodable_from_W_Q` in
   `fm/lean/Aleph/1.2.0.0.63.OccurrenceLadder.lean` (DER-86). ASS-05 is a ledger entry of the source repository
   19L57G1 and is not carried here.
6. `WIR_PRIMITIVE_PROMPT.md`, E7, places the Genesis `Breaking.lean` results "in
   LocalGlobalObstruction". That module carries only the selector statement in a specialised
   form (`natural_section_exists_iff_fixed_pair`). The sentence "a fixed-point-free
   involution on three points does not exist" was in no module of this repository when the
   prompt was written. It is `no_free_three_involution` in
   `fm/lean/Math/WitnessedDifference/ExchangeSignCharacter.lean` (DER-330) since PR #52. The
   two-cycle, no-inhabitance and no-single-orbit statements are in the atlas copy of
   Genesis only (`atlas/finite_obstruction_calculus/genesis/lean4/Derivation/Breaking.lean`).
   The answer uses E7 once, for a bound, and no Lean statement of the check file depends on it.
7. Three statements are out of date: the answer's Owed item 10 ("DER-330 is on an open
   branch"), `FINDINGS.md` section 1 and section 5 on ASS-01 to ASS-03 ("REFERENCE, not
   integrated", "integrate ASS-01..03"), and the last line of `EXISTING_WORK_AUDIT.md`
   ("Next free ids: DER-196, OWE-64"). DER-330 is merged and carries ASS-01 to ASS-03, and
   those ids are taken.
8. E1 and DER-103 say each of the four OPEN cells "holds under excluded middle". The check
   file proves each cell equivalent to excluded middle together with unique choice into
   `Bool` (`cell_a_bl_iff`, `boolComp_iff`). So excluded middle as a bare `Prop` schema is
   not shown to be enough; Lean's `Classical` is enough because it brings choice. The answer
   says this in its section 5, item 3. The wording of DER-103 is not changed here.

Not checked: no mutation test was run on either file, and the two metatheoretic lines of the
answer (N39, N40) remain ARGUED.

## What is owed before any of this is a derived node

The answer lists its own open items in its sections 5 and 6 (among them OWE-44, a tenth
reading for DER-103, and the Genesis S9.2 morphism classes). Registering any statement
from this folder needs an agreed slice under `AGENTS.md`.
