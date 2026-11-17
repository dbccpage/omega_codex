# TARGET C (Rounds 13–17): certified equivalence of presentations (2026-11-16)

Core Lean 4.33.0, axioms ⊆ {propext, Quot.sound} (`report/lean_output_equiv.txt`,
`report/lean_output_circequiv.txt`).

## Receipts
* `Equiv.equivAQ_correct`: two AQ presentations (Z4 phase on affine support) denote the same map on
  `allVecs n` iff `2Re⟨A|B⟩ = ⟨A|A⟩ + ⟨B|B⟩`. Each inner product is one run of the verified
  evaluator on an AQ presentation (`ipA`). No canonical form or row reduction is needed, so the
  planned Round 14 was skipped.
* `CircEquiv.ipPS_correct`: the inner product of two compiled Clifford path sums is one AQ
  amplitude on h1+h2 variables.
* `CircEquiv.equivCirc_correct`: decides equality of the **unnormalised output states on |0^q⟩** of
  two H/S/CX circuits. Fixtures: SWAP, Bell, and an H S S H counterexample.

## Referees (Round 17, independent): both sound; scope corrections
* **It compares states, not maps** (both). `equivCirc 1 [S 0] [] = true` and
  `equivCirc 2 [CX 0 1] [] = true`. The headline is now "equality of unnormalised output states on
  |0^q⟩".
* **It is unnormalised** (both). `[H 0, H 0]` and `[]` are judged different (2 vs 1), so acceptance
  effectively needs equal H counts.
* **Global phase is exact** (both). (S·H)^6 and H^6 are the same physical state but are rejected.
* **`n` is a free parameter** (Fable). `equivAQ 1` accepts i^{x_3} vs 1, because forms truncate.
  The theorem is correct, but n must cover the presentations' variables.
* **Cost is partly formal** (both). `steps_le` counts term visits of `eval` only. Compile, `ipPS`,
  form lengths and integer bit-length are uncounted.
* **Novelty** (both): none. The inner-product reduction via Z4 exponential sums is standard
  (Dehaene–De Moor, Bravyi–Gosset, Amy, Aaronson–Gottesman; from memory). The value is the
  axiom-light formal artifact.
* **Verdict:** Astra NO-GO as scoped. Fable GO for one closing round. Both point to the same next
  target.

## Next: target D (Rounds 18–22): map equivalence up to scalar, on all inputs
This removes the three limits above together:
```
projEquiv_correct : projEquiv q C1 C2 = true ↔
  ∃ a b : GI, a ≠ 0 ∧ b ≠ 0 ∧ ∀ x y, a · ⟨y|C1|x⟩ = b · ⟨y|C2|x⟩     (unnormalised entries)
```
Route:
* a Choi prefix (`H` on q reference qubits plus CX copies), so that map equality becomes state
  equality on 2q qubits;
* the integer Cauchy–Schwarz equality case, |⟨1|2⟩|² = ⟨1|1⟩⟨2|2⟩ iff proportional, via the
  Lagrange identity.

Scalars in GI absorb global phases and √2 factors up to a unit, since 1+i = √2·e^{iπ/4}.
