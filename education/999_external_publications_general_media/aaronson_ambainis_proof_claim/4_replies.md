# Replies on the Aaronson–Ambainis proof claim

The question, on Threads (8 November 2026): does the claimed proof of the Aaronson–Ambainis conjecture hold up to scrutiny?

**How to post.** Post the four replies in order, as one thread. Post 4 links to this folder. Every post is at most 500 characters; `8_checks.py` tests this. The claim ids after each post are nodes in `2_dag.json`.

## 1. Check the statement first

> With a proof checked by a computer, the first question is not "does it compile?" but "what exactly was proved?" A proof assistant certifies whatever statement it is given, so a slightly weaker statement can pass for the real one. We read the Lean statement line by line. It is the conjecture as Aaronson and Ambainis printed it: any number of variables, any degree, bounded on 0/1 inputs, variance at least ε, some variable with influence at least (ε/d)^7.

Rests on: S1, S2.

## 2. Then check for gaps

> Next, look for places where a formal proof could skip a step: "sorry" (an unfinished step), new axioms, or switches that bypass the checker. We found none. We rebuilt everything from source, and the main theorem rests only on the three standard axioms every Mathlib proof uses. We also applied it to a real polynomial, to confirm the hypotheses can actually be met. A theorem whose hypotheses can never hold would prove nothing.

Rests on: L1, L2, L3, L4.

## 3. Then try to break the math

> Formal proofs settle the logic, but it is still worth testing each step. The argument has six links. We tested each on every 0/1 function of 3 variables and on many random functions of up to 5. All held. Two held with exact equality, and making them 5% stricter broke them, so the tests were sharp enough to catch a false step. The proof also sidesteps the one step of an earlier plan that is known to be false, and replaces it with a true one.

Rests on: C1, C2, C3, C4, C5, B2.

## 4. So, does it stand?

> On the evidence, yes, and it is careful work: the author published the exact statement, the axiom report and tests of the checker, which made this easy to verify. Experts are still reading the prose, and the exponents can likely be improved. Our checks are here: https://github.com/dbccpage/omega_codex/tree/main/education/999_external_publications_general_media/aaronson_ambainis_proof_claim

Rests on: V1.
