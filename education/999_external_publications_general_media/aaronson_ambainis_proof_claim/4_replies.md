# Replies on the Aaronson–Ambainis proof claim

The question, on Threads (8 November 2026): does the claimed proof of the Aaronson–Ambainis conjecture hold up to scrutiny?

**How to post.** Post the four replies in order, as one thread. Replace `[link]` in post 4 with the address of the write-up (`5_dissection.md`); post 4 leaves room for an address of up to 100 characters. Every post is at most 500 characters; `8_checks.py` tests this. The claim ids after each post are nodes in `2_dag.json`.

## 1. Check the statement first

> With a claimed proof checked by a computer, the first question is not "does it compile?" but "what exactly was proved?" A proof assistant certifies whatever statement it is given, so a slightly weaker statement can pass for the real one. Here I read the Lean statement line by line. It is the conjecture as Aaronson and Ambainis printed it: any number of variables, any degree, bounded on 0/1 inputs, variance at least ε, some variable with influence at least (ε/d)^7.

Rests on: S1, S2.

## 2. Then check for gaps

> Next, look for places where a formal proof can cheat: "sorry" (an unfinished step), new axioms, or switches that skip the checker. The library has none. I built it myself, and the main theorem rests only on the three standard axioms every Mathlib proof uses. I also fed it a real polynomial to confirm the hypotheses can actually be met, so it is not true just because nothing satisfies them. A statement that can never apply proves nothing.

Rests on: L1, L2, L3, L4.

## 3. Then try to break the math

> Formal proofs settle the logic, but it is still worth testing each step yourself. The argument has six links. I tested each on every 0/1 function of 3 variables and many random functions of up to 5. All held. Two held with exact equality, and making them 5% stricter broke them, so the tests were sharp enough to catch a false step. The proof also avoids the one step of an earlier plan that is known to be false, and replaces it with a true one.

Rests on: C1, C2, C3, C4, C5, B2.

## 4. So, does it stand?

> On the evidence, yes. The statement is the real conjecture, the formal proof is complete, and each step survives attempts to break it. The idea that does the work, weights on coordinates compared across every pair of inputs, uses tools already established for this kind of problem. The prose still needs expert reading, which is under way, and the exponents can likely be improved. Full write-up: [link]

Rests on: V1.
