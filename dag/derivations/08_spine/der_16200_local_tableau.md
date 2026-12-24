# DER-16200: Clocked local Boolean machine reduces to CNF

- **Statement** For any bounded-tap Boolean tape, the compiled CNF has a model iff a branch sequence accepts after the declared clock. Its clause count is at most \(w+t\cdot w\cdot 2^{k+1}+1\) with gate clauses of width at most \(k+2\). The Rust census below reads gate clause counts and widths on input lists of length 0, 1, and 2, and on one machine of width 2, tap length at most 1, and clock at most 2.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** OWE-52 is the historical obligation discharged on its stated terms by the Lean module. This note records the finite census. It does not replace `gate_iff`, `tableau_iff`, or `polynomial_tableau_size`.
- **Counterexamples / Excluded Scope** countermodel: an input list of length 3 or more. obstructs: reading the counts \(1, 2, 4\) and the widths \(1, 2, 3\) as every gate. countermodel: a machine whose width is above 2, a tap list longer than 1, or a clock above 2. obstructs: reading the twelve rows as `tableau_iff` for every machine, and reading \(3, 9, 15 \le 3, 11, 19\) as `polynomial_tableau_size` for every tap bound.
- **Lean / Rust / Receipt Pointers** [Lean](../../../fm/lean/Math/Computation/LocalTableau.lean) · [Rust census](../../../code/rust/math/information_theory/succession/local_tableau.rs) · [test target](../../../code/rust/tests/spine/succession.rs) · [receipt](obligation_derivations/evidence/LocalTableau.json)

## Census

A gate clause forbids one input pattern together with the wrong output bit. On an input list of length \(n\), Lean `gate_clauses` gives \(2^n\) clauses, and `gate_width` gives width \(n+1\). The census stops at \(n \le 2\):

\[
2^0 = 1,\qquad 2^1 = 2,\qquad 2^2 = 4.
\]

The widths are \(1\), \(2\), and \(3\). There are \(2^{2^n}\) Boolean functions: \(2\), \(4\), and \(16\). The clauses read are \(2\cdot 1 + 4\cdot 2 + 16\cdot 4 = 74\). Each function is also checked on every assignment of its inputs and its output bit, \(2\cdot 2 + 4\cdot 4 + 16\cdot 8 = 148\) assignments. The output matches the table exactly when the clauses are modeled. The table is least-significant bit first. A missing entry would be false; these tables are complete. An input list of length \(3\) is not a row. This does not replace `gate_iff`.

The one machine has width \(w = 2\). Site \(0\) reads site \(0\). Site \(1\) reads no site, so the tap bound in the comparison is \(k = 1\). The branch is the first input bit. Site \(0\) returns the XOR of the branch and its tap, with table \([\bot,\top,\top,\bot]\). Site \(1\) copies the branch, with table \([\bot,\top]\). The accepted cell is site \(0\). The clocks are \(t \in \{0,1,2\}\), and the start row runs through all four pairs.

One layer writes \(2^2 = 4\) clauses for site \(0\) and \(2^1 = 2\) clauses for site \(1\). With the \(w\) start units and the accept unit, the clause count is

\[
2 + 6t + 1 = 3 + 6t.
\]

The three counts are \(3\), \(9\), and \(15\). The Lean bound at this \(k\) is

\[
w + t\cdot w\cdot 2^{k+1} + 1 = 2 + t\cdot 2\cdot 4 + 1 = 3 + 8t,
\]

that is \(3\), \(11\), and \(19\). Each counted formula lies under that bound. Gate clauses for site \(0\) have width \(3 = k+2\), and those for site \(1\) have width \(2\). The start units and the accept unit are not gate clauses.

The cost is one assignment per mask of the formula variables and one run per branch list. A clock \(t\) has \((t+1)w + t\) bits and \(2^t\) branch lists. Across four starts the assignment count is

\[
4\bigl(2^2 + 2^5 + 2^8\bigr) = 4(4 + 32 + 256) = 1168,
\]

and the run count is \(4(1+2+4) = 28\). On each of the twelve rows, a model exists exactly when some branch list accepts, an accepting run's own row assignment models the formula, and every model agrees with the run of its branch bits. The two rejecting rows are clock \(0\) with site \(0\) false. From clock \(1\) onward the last branch can set site \(0\). A clock above \(2\) is not a row, and no second machine is read.

The receipt `LocalTableau.json` records Lean 4.33.0 and allows `propext` and `Quot.sound`. This note does not add a theorem.

## Atlas summary

Source: [der_16200_local_tableau.md](atlas_summaries/der_16200_local_tableau.md).

The Lean module `Computation.LocalTableau` is unchanged. `gate_iff` says a gate CNF is modeled exactly when the output bit equals the Boolean function on the input bits. `gate_clauses` counts \(2^n\) clauses on an input list of length \(n\). `gate_width` says each of those clauses has width \(n+1\). `tableau_iff` says the compiled CNF of a clocked machine has a model exactly when some branch sequence accepts. `polynomial_tableau_size` bounds the clause count by \(w + t \cdot w \cdot 2^{k+1} + 1\) when every tap list has length at most \(k\), and each gate clause then has width at most \(k+2\). The Rust census does not range over every machine, so it does not show those three statements as host-wide theorems.

The Rust census is `code/rust/math/information_theory/succession/local_tableau.rs`, compiled by the existing test target `code/rust/tests/spine/succession.rs`.

- Task: count gate clauses and read their widths. Comparison class: input lists of length \(0\), \(1\), and \(2\), and every Boolean function on those lists. Cost: one clause per input pattern. The counts are \(2^0 = 1\), \(2^1 = 2\), and \(2^2 = 4\), so the widths are \(1\), \(2\), and \(3\). Across \(2\), \(4\), and \(16\) functions that is \(74\) clauses. The same \(148\) assignments of inputs and output match the gate equation. A list longer than \(2\) is not a row.
- Task: compare models of one compiled CNF with accepting branch sequences. Comparison class: one machine of width \(2\), tap length at most \(1\), clocks \(0\), \(1\), and \(2\), and all four start rows. Site \(0\) reads itself and returns the XOR of the branch and that bit. Site \(1\) copies the branch. The accepted cell is site \(0\). Cost: \(1168\) assignments of the formula variables and \(28\) branch runs. The clause counts are \(3\), \(9\), and \(15\), and the stated bound at \(k = 1\) is \(3\), \(11\), and \(19\). The longest gate clause has width \(3 = k+2\). A model exists exactly when some branch sequence accepts. Two of the twelve rows reject, both at clock \(0\) with site \(0\) false. No other machine is read.

The dossier is `dag/derivations/08_spine/der_16200_local_tableau.md`. The Lean receipt is `dag/derivations/08_spine/obligation_derivations/evidence/LocalTableau.json`. The equivalence for every bounded-tap machine, and the clause bound for every such machine, remain the Lean proofs.
