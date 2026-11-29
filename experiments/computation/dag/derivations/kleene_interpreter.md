# What does a bounded interpreter report?

AuthorityEffect None

## Statement

One numerical input carries both a program and its argument. For the eight constructors of the repository’s Kleene language, a Lean reader returns the value exactly when there is a finite evaluation derivation with that value. The budget bounds the height of that derivation. A finite run that returns nothing leaves two possibilities open. [Lean interpreter](../../lean/ComputationReview/KleeneInterpreter.lean) · [Source credit and native results](kleene_interpreter_evidence.json)

## Holds On (Terms)

Supply natural numbers, the numerical pairing and its inverse, a constructor numbering, and the rules of `KleeneDeciders.Eval`. The direct Lean import is `Computation.KleeneArithmetic`. The five pinned module hashes and eleven theorem dependency reports are recorded in the receipt. From the witnessed irreflexive relation alone we still owe how to represent numbers, retain the program, choose an instruction, provide more storage and observe a return. [Primitive](cmp-002.md) · [Universal interpreter](cmp-011.md)

## Discharges / Extends

Write $e$ for a program, $x$ for its input, and $v$ for a requested value. Then

$$
\operatorname{Eval}(e,x,v)\quad\Longleftrightarrow\quad
\exists h,\quad \operatorname{interpret}\bigl(h,\operatorname{pair}(\operatorname{encode}(e),x)\bigr)=\operatorname{some}(v).
$$

A finite evaluation tree supplies one height that works at every larger budget. Conversely, each successful return reconstructs an evaluation tree. Taking a common height proves that two successful results for the same input agree. The numerical decoder and encoder are inverse on all natural numbers and all programs. In particular, an unbounded search begins at the candidate in the input pair. It tests the body at that candidate and advances only after a positive result. [Theorems and construction](../../lean/ComputationReview/KleeneInterpreter.lean)

For the machine question, Carroll’s *Computation in the Finite Models* gives three different interfaces. At TM2 the compiled evaluation passes the value on a stack. At TM0 its stated machine law answers whether execution halts. The local interpreter above returns the numerical value at the language level. To read that value from this particular TM0 terminal tape, the start word, compiler invariant and tape decoder must be connected for the same execution. A fixed-width binary code for symbols also needs an aligned simulation of the update rule. [Machine evidence](machine_interpreter.md) · [Tape and class review](tape_classes.md)

## Counterexamples / Excluded Scope

Fix any height $h$. Build a program from zero by pairing the previous program with itself $h$ times. At height $h$ the report is `none`. At height $h+1$ it returns zero. The program that searches the successor function for a zero also reports `none` at height $h$. It does so at **every** height because each candidate yields a positive successor. The predicate “will eventually return” differs between two inputs with the same report. This gives a direct application of Jeremy H. Carroll’s projection question, formalized here as `cutoff_report_insufficient`. Its quantifiers even allow a different reader for each chosen height. A reader with access to the original program receives more information. The broader halting question has its own computability argument. [Projection paper and computation examples](projection_obstruction.md) · [Halting](cmp-012.md)

Height and work differ within this very example. A full tree with $h$ levels has $2^h-1$ constructor calls. The Rust test counts every entered call on duplicated trees through five levels. Operating on a single encoded natural also has a representation cost. The Anthropic ETH sources independently illustrate a related issue. A binary endpoint for a loop can be quick to compute while the loop visits exponentially many indices. Their tape fold asks for an accumulator-size bound on **every prefix**. Leaf checks, exponent witnesses and whole-run time bounds have separate terms. The receipt identifies the 21 source modules and their direct imports. [Cost](cmp-013.md) · [ETH review](external_complexity.md)

## Lean / Rust / Receipt Pointers

The Lean proof uses unbounded naturals. Rust uses an explicit stack, checked `u64` pairing and three different errors for height, total calls and integer overflow. The cross-language test supplies one paired numerical input to each interpreter. Codes 0–95, arguments 0–8 and heights 0–4 give 4,320 comparisons. Both implementations returned the same value in 1,809 cases and exhausted the height in 2,511. Three Rust tests also exercise recursive evaluation, search at a positive lower bound, arithmetic boundaries and separate call budgets. The sampled agreement leaves arbitrary Rust executions and a priced tape simulation open. All eleven Lean declarations report `propext` and `Quot.sound`. [Rust](../../rust/src/kleene_interpreter.rs) · [Replay command implementation](../../code/claims/kleene_interpreter.py) · [Receipt](kleene_interpreter_evidence.json)

From the repository root, run `python -B experiments/computation/code/review_corpus.py replay` with the pinned Lean toolchain and Rust available.
