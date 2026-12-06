# What does an oracle query cost?

AuthorityEffect None

## Statement

On the Omega Codex oracle tape, deciding whether any of the \(2^n\) binary words of length \(n\) is marked costs **at least \((n+1)2^n\) actual transitions on the all-false oracle**. This holds for one bounded deterministic reader required to be correct for every Boolean oracle at that width, starting with an empty query tape. The earlier abstract query result charges one operation per address. The tape instruction must also write every bit of each address. [New Lean theorem on the imported machine](../../lean4/OracleCosts.lean) · [Abstract witness and query budgets](witness_queries.md)

## Holds On (Terms)

The caller fixes a finite program, initial work-tape input, clock, verdict function and target width **before** varying the oracle. A write appends one bit to the pending address. A query consumes one transition, returns one Boolean and clears that buffer. A tape move and an explicit clear each cost a transition. The oracle's internal computation is supplied. The bound counts only the caller's transitions. The Lean statement permits the verdict to read the entire terminal configuration, with a fixed verdict on timeout. [Oracle instructions and bounded trace](../../../../../../fm/lean/Math/Computation/OracleTapeBGS.lean) · [Cost terms](cmp-013.md)

## Discharges / Extends

Let \(q_1,\ldots,q_j\) be the queries actually submitted. The new proof establishes, even at timeout,

\[
\sum_{i=1}^j (|q_i|+1) \le |\text{initial query buffer}| + \text{steps used}.
\]

One write increases the buffer by one. Submitting an address releases its buffered bits and costs the query tick. Clearing discards unused bits. These one-step inequalities add over the trace. If a width-\(n\) address is missing from the all-false trace, switch exactly that address to true. The source's transcript-agreement theorem preserves every subsequent adaptive choice, terminal configuration and step count, yet the new oracle has a mark. Thus all \(2^n\) addresses must appear, giving the stated bound. For \(n=3\) the eight addresses need 24 writes and eight submissions. A fixed-width reader with the addresses unrolled in its control states attains 32 on the all-false path. Lean replays the 34-state reader on that tape. Rust checks the stopping point on all 256 three-bit tables. Selecting a uniform program and paying to enumerate addresses as \(n\) varies is an additional task. [Finite schedule and verifier replay](../../code/src/oracle_costs.rs)

**What DER-44987 actually proves.** The 2,679-line source extends the ordinary single-tape classes conservatively at the constant-false oracle. For separation, it encodes every machine and polynomial clock, selects a new length where the clock leaves an address unqueried, and freezes all lengths seen in that stage. If the candidate accepts, the new slice stays empty. If it rejects, the construction marks a missed word. A timeout contradicts the claimed clock. For collapse, it uses a different oracle to evaluate bounded verifier runs over candidate witnesses. The query contains unary padding longer than the verifier budget. Every inner query is shorter, which makes the recursive answer stabilize. Constructing and sending the padded word costs polynomial time for the caller under the imported stack and tape routines. The clean-program postlude alone costs \(2|\mathrm{output}|+2\). [Project derivation](../../../../../../dag/derivations/29_computation/der_44987_oracle_tape_bgs.md) · [Baker, Gill and Solovay, 1975](https://doi.org/10.1137/0204037)

**Two clocks for the 20-state verifier.** On a word of length \(m\), the public Lean proof selects \(12(m+1)^2\). Its introduction gives \(10(m+1)^2\). For a nonempty input the intermediate scan estimate, including the initial move, is at most \(3m+7+5(m+1)^2\), which fits the tighter clock. The empty input takes one step. The local Lean checks that inequality and the actual empty run. The independent Rust machine tested every word through length twelve under two complementary parity oracles, including malformed words. For valid equal-length pairs of component length \(j\) in that test, it also checked exactly \(3j^2+17j+11\) transitions. That last formula is a finite replay here. [Lean and Rust receipt](oracle_costs.json)

### What an integer table query supplies

Anthropic’s counted-operation hypothesis for Theorem D(a) gives a machine access to signed integer entries. Its encoded state size and the number of operations each have a bound. Materializing the tables produces a different simulation. A lookup in that simulation costs three plugged steps including dispatch and return. Looking up the entry is itself a polynomial-time function of the supplied table and address. For a padding string of length \(p\) and table word of length \(L\), the capped runner allows \(7p+14L+2\) symbols of room. Its correctness theorem needs enough fuel **and** enough room. This is where a claim about query counts acquires assumptions about the size and representation of data. [Counted-to-padded definitions](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/rates/CountedToPadded/Defs.lean) · [Simulation proof](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/rates/CountedToPadded/Levels.lean)

The solver computes the bracketed rate and clips it to one. Positivity forces a nonzero denominator. The computed rate lies between \(e\) and \(2e\), and the time bound for the original rate follows by doubling the constant. The machine and its state coding precede the choice of the final time constant. The proposition for “every machine” specifies a counting function, exponent and polynomial simulation contract. The seventeen full readings cover every file in CountedToPadded and ThmVariables. The [source receipt](oracle_costs.json) records their revision, declaration lines, direct imports and paths from named entry points. In the formal package, Solution reaches fifteen of these files. The named every-machine wrapper and its final theorem are reached from ThmVariables.Main. Anthropic’s release credits the manuscript to Claude (Anthropic). [Theorem D(a) and its precise machine hypotheses](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/variables/ThmVariables/Defs.lean)

## Counterexamples / Excluded Scope

Under the integer solver's convention, exceeding a cutoff can produce an absent result that is displayed as zero. A completed calculation of zero produces the same displayed integer. The local Lean proof shows that reading this integer alone cannot tell whether a result was present. Likewise a permitted entry of absolute value \(2^B\) needs \(B+1\) magnitude bits for a strict bound. The equality case prevents silently replacing the source's inclusive bound with the machine's strict one. [Proof and finite checks](../../lean4/OracleCosts.lean) · [Upstream table bounds](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/rates/CountedToPadded/Tables.lean)

The new all-oracles lower bound leaves the ordinary P versus NP question open. A single fixed separating oracle needs the source's additional diagonal construction. Deriving a physical oracle, simulating it efficiently on an ordinary tape, or transporting the signed-table algorithm to this bit-query interface each requires new terms. [P versus NP](cmp-017.md) · [ETH research obligation](cmp-029.md)

## Lean / Rust / Receipt Pointers

The upstream project receipt covers 37 public and 56 private Lean theorems. Recompiling the pinned module and its 27 dependencies on Windows reproduced the archived axiom sets for all 93 theorems. Its three direct imports and the complete transitive dependency list are pinned in the [local receipt](oracle_costs.json), along with the separate local proofs, compiler identities and Rust checks. The external ETH package contributes attributed source readings and dependency paths. Its Mathlib development was read here at the pinned revision. [Local checker](../../code/claims/oracle_costs.py)
