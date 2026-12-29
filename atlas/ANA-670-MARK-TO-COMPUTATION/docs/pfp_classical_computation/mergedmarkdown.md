# What is a classical computation?

Status: draft for Jeremy to accept or reject. AuthorityEffect: None.

This note sits beside `what_is_computation.md`. It does not replace that draft, and it does not open questions 2 through 5. The campaign runs in this folder did not certify either note.

## The claim

Computation is the proceeding. From the two-ended floor upward, the cosmos proceeds by finite local rewrites of witnessed distinctions. A classical computation is that same proceeding under a reading whose sum does not cancel: if a history lands on the boundary, the reading is not zero.

The machines named below are descriptions of that proceeding. A description can be exact, useful, and still miss what it describes. General relativity is the standing example. The four-dimensional spacetime with a metric is a description of gravitational phenomena. It is not a container that the phenomena have to inhabit before they occur. The same mistake is already familiar as the split between a classical world and a quantum world. Those are two descriptions. The founders of computational science made the twin of that mistake. They wrote a description of computation, and the field then treated the description as the foundation.

A tape and a head are one priced computation. A stored-program organ is one priced computation. A bit, a gate, and a Hilbert-space vector are parameters and readings. Their absence is not the absence of computation.

## What Turing said

In 1936, in *On Computable Numbers, with an Application to the Entscheidungsproblem*, Alan Turing answered Hilbert's decision problem by saying what a human clerk can do. The clerk has a finite number of states of mind, looks at one square of a one-dimensional tape, writes or erases one symbol, and moves one square left or right. The finite table of those steps is the machine. A number is computable when a machine of that kind writes its digits.

That is a description of a clerk under a severe price: one square in view, a finite alphabet, a finite table, and a supply of fresh squares. The computation in Turing's paper is the run of that table. The paper does not say that a cosmos without a tape has failed to compute. It says which sequences a clerk of that kind can produce, and it shows that the general decision problem for first-order logic is not among them.

Alonzo Church, in the same year, gave another description: the functions definable in the lambda calculus. Kurt Gödel's general recursive functions, Stephen Kleene's equational calculus, and Emil Post's production systems are further descriptions. Kleene showed that the descriptions define the same class of functions on the natural numbers. The Church–Turing thesis says that this class is what people had meant by an effective method. The thesis identifies a shared description. It does not install the tape as the thing the cosmos is doing.

## What von Neumann said

In the 1945 *First Draft of a Report on the EDVAC*, John von Neumann described a machine as organs: a memory that holds both numbers and instructions, an arithmetic organ, a control organ that fetches the next instruction, and input and output. The stored-program computer is that organization. Later, in *The Computer and the Brain*, he compared the logical description of a digital machine with the nervous system and kept the logical account separate from the physical one.

The computation in that report is the sequence of organ operations on words in the memory. It is a price and a grammar: random access to a finite store, an instruction word, a clocked control cycle. It is a good description of one family of machines. It is not the condition under which computation begins.

## Who else stood at the start

Each of these people fixed a description. None of the descriptions is the proceeding.

- Charles Babbage designed a mill and a store. Ada Lovelace wrote that the Analytical Engine weaves algebraic patterns. The mill is a machine. The pattern is closer to the computation, and even the pattern is still a description of which rewrites are underway.
- George Boole gave an algebra of propositions. Claude Shannon, in 1937, showed that relay circuits realize that algebra. A gate is a priced local rewrite with a fixed reading. The algebra does not precede the rewrite.
- Andrey Markov gave normal algorithms: a finite list of string substitutions. Andrei Kolmogorov and the Kolmogorov–Uspensky machines replaced the tape with a graph of bounded degree. Those are other prices. The class of functions stays in the same description family.
- Alonso Church's lambda calculus and Haskell Curry's combinators describe computation as substitution. The substitution is a local rewrite. The variable-binding syntax is a grammar.
- David Hilbert set the decision problem that Turing and Church answered. The problem asks whether a proof exists. It does not ask what a cosmos does when it proceeds.
- Stephen Cook and Richard Karp later priced the same descriptions by time and by reduction. P and NP are readings of cost inside a chosen grammar. Naming them says which priced computation is under discussion.

## Where the description was mistaken for the thing

The textbook sentence now says that a classical computation is bits, a deterministic Turing machine or a von Neumann architecture, Boolean gates, and transistors, held apart from qubits. That sentence is recorded in `experiments/z_jhc/classical_computation_definitions.md`. It is a stack of descriptions, and it adds a split.

The split is the same one that treats the classical world and the quantum world as different worlds. A non-cancelling sum and a cancelling sum are two readings of histories that land on a boundary. A tape and a register of qubits are two grammars and two prices. Deutsch's quantum Turing machine is another description in the family Turing started, with a different reading of the sum. It does not open a second cosmos, and the 1936 machine does not close the first one.

So the founders did not fail as engineers of descriptions. Turing's table, Church's terms, Post's productions, and von Neumann's organs are sharp. The error comes after them, when the field says that computation is the table, and that a computation without the table is either missing or quantum. Computation was already underway. The table is how a clerk, a circuit, or a stored-program organ is described.


