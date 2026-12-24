--- yaml
title: lambda_inspector_plt_linguistics_reference
file_name: lambda_inspector_plt_linguistics_reference.md
file_location: ~/anomalon/anomalon_kernel/.vault/.ooutwire/lambda-engine/lambda-references/lambda_inspector_plt_linguistics_reference.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# The Inspector: Programming Language Theory, Compilers, Automata & Linguistics Reference

**Lambda Kernels:** Lambda_plt, Lambda_compiler, Lambda_automata, Lambda_ling, Lambda_rus
**Role:** Classify programming language constructs, verify type system properties, analyze compiler transformations, determine language class membership, and characterize linguistic structures including Russian morphosyntax.
**Version:** 1.0
**Status:** CANONICAL
**Part of:** Sixtyfold Engine Expansion (Lambdas 46-60)

---

## Standard Lambda Hierarchy

See: [Lambda hierarchy](../../_shared/lambda_hierarchy.md) for tier stack, roles, and CODEX index.

---

## LAMBDA 56 — MASTER PROGRAMMING LANGUAGE THEORY KERNEL

### I. SYNTAX: FORMAL GRAMMARS

#### Definition 56.1 (Context-Free Grammar)
A **context-free grammar** is a 4-tuple G = (V, T, P, S) where:
- V is a finite set of **non-terminal symbols** (variables)
- T is a finite set of **terminal symbols** (disjoint from V)
- P is a finite set of **production rules** of the form A -> alpha where A in V and alpha in (V union T)*
- S in V is the distinguished **start symbol**

#### Definition 56.2 (BNF and EBNF Notation)
**Backus-Naur Form (BNF):**
```
<expr>   ::= <term> | <expr> "+" <term> | <expr> "-" <term>
<term>   ::= <factor> | <term> "*" <factor> | <term> "/" <factor>
<factor> ::= <number> | "(" <expr> ")"
<number> ::= <digit> | <number> <digit>
<digit>  ::= "0" | "1" | "2" | "3" | "4" | "5" | "6" | "7" | "8" | "9"
```

**Extended BNF (EBNF)** adds:
- `[ ... ]` for optional elements (0 or 1)
- `{ ... }` for repetition (0 or more)
- `( ... )` for grouping

```
expr   = term { ("+" | "-") term } ;
term   = factor { ("*" | "/") factor } ;
factor = number | "(" expr ")" ;
number = digit { digit } ;
```

#### Definition 56.3 (Parse Tree)
A **parse tree** (derivation tree) for a string w in L(G) is a tree where:
1. The root is labeled with S
2. Each interior node is labeled with a non-terminal
3. Each leaf is labeled with a terminal or epsilon
4. If node A has children X_1, ..., X_k, then A -> X_1 ... X_k is a production
5. Reading leaves left-to-right yields w

#### Definition 56.4 (Ambiguity)
A grammar G is **ambiguous** if there exists a string w in L(G) with two or more distinct parse trees.

**Example:** The grammar `E ::= E + E | E * E | n` is ambiguous. The string `n + n * n` has two parse trees:
- `((n + n) * n)` — left associative grouping
- `(n + (n * n))` — multiplication binds tighter

**Resolution techniques:**
1. **Precedence:** Higher-precedence operators deeper in grammar
2. **Associativity:** Left-recursive for left-associative, right-recursive for right-associative

```
E ::= E + T | T          (+ is left-associative, lower precedence)
T ::= T * F | F          (* is left-associative, higher precedence)
F ::= ( E ) | n
```

---

### II. OPERATIONAL SEMANTICS

#### Definition 56.5 (Small-Step Semantics)
**Structural Operational Semantics (SOS)** defines a transition relation `e -> e'` ("e steps to e' in one step").

For a simple arithmetic language with let-bindings:
```
e ::= n | e + e | e * e | x | let x = e in e
v ::= n                    (values are numerals)
```

**Evaluation Rules (Small-Step):**

```
       e1 -> e1'
  ─────────────────────  (E-Add-Left)
  e1 + e2 -> e1' + e2

       e2 -> e2'
  ─────────────────────  (E-Add-Right)
  v1 + e2 -> v1 + e2'

  ─────────────────────  (E-Add)
  n1 + n2 -> n3          where n3 = n1 + n2

       e1 -> e1'
  ─────────────────────────────────  (E-Let)
  let x = e1 in e2 -> let x = e1' in e2

  ─────────────────────────────────  (E-LetV)
  let x = v in e -> e[v/x]          (substitution)
```

#### Definition 56.6 (Big-Step Semantics)
**Natural Semantics** defines a relation `e => v` ("e evaluates to v").

```
  ─────────  (B-Num)
  n => n

  e1 => n1    e2 => n2
  ─────────────────────  (B-Add)
  e1 + e2 => n3          where n3 = n1 + n2

  e1 => v1    e2[v1/x] => v
  ─────────────────────────  (B-Let)
  let x = e1 in e2 => v
```

#### Theorem 56.1 (Equivalence of Small and Big Step)
For the language above: `e =>* v` (multi-step small) if and only if `e => v` (big-step).

#### Theorem 56.2 (Determinism)
If `e -> e1` and `e -> e2`, then `e1 = e2`. Evaluation is deterministic.

**Proof Sketch:** By induction on the derivation of `e -> e1`. Each rule uniquely determines which sub-expression steps, and primitive operations are deterministic.

---

### III. TYPE SYSTEMS

#### Definition 56.7 (Simply Typed Lambda Calculus)
**Types:** `T ::= Base | T -> T`

**Terms:** `e ::= x | lambda x:T. e | e e`

**Typing Context:** Gamma = {x1:T1, ..., xn:Tn}

**Typing Judgment:** `Gamma |- e : T`

#### Typing Rules

```
  x:T in Gamma
  ────────────────  (T-Var)
  Gamma |- x : T

  Gamma, x:T1 |- e : T2
  ──────────────────────────────  (T-Abs)
  Gamma |- (lambda x:T1. e) : T1 -> T2

  Gamma |- e1 : T1 -> T2    Gamma |- e2 : T1
  ──────────────────────────────────────────  (T-App)
  Gamma |- e1 e2 : T2
```

#### Theorem 56.3 (Type Safety)
Type safety is the conjunction of two properties:

**Progress:** If `empty |- e : T` and e is not a value, then there exists e' such that `e -> e'`.

**Preservation (Subject Reduction):** If `Gamma |- e : T` and `e -> e'`, then `Gamma |- e' : T`.

**Proof of Preservation (sketch):** By induction on the typing derivation.
- Case T-App: `e = e1 e2` where `Gamma |- e1 : T1 -> T` and `Gamma |- e2 : T1`.
  - If `e1 -> e1'`, by IH `Gamma |- e1' : T1 -> T`, so `Gamma |- e1' e2 : T`.
  - If e1 is a value `lambda x:T1. e1'` and `e2 -> e2'`, by IH `Gamma |- e2' : T1`, done.
  - If both values, `e -> e1'[e2/x]`. By substitution lemma, `Gamma |- e1'[e2/x] : T`.

#### Definition 56.8 (Hindley-Milner Type System)
**Types:**
```
tau ::= alpha | Base | tau -> tau           (monotypes)
sigma ::= tau | forall alpha. sigma         (polytypes/type schemes)
```

**Let-polymorphism:** In `let x = e1 in e2`, the type of e1 is generalized (quantified) before being used in e2.

**Algorithm W (sketch):**
1. Generate fresh type variables for unknowns
2. Traverse expression, generating constraints
3. Unify constraints (Robinson's algorithm)
4. At let-bindings, generalize type variables not free in environment

**Unification:** Find substitution S such that S(T1) = S(T2).
```
unify(alpha, T) = [alpha := T]   if alpha not in FV(T)
unify(T1 -> T2, T3 -> T4) = S2 compose S1
    where S1 = unify(T1, T3), S2 = unify(S1(T2), S1(T4))
```

#### Definition 56.9 (System F — Polymorphic Lambda Calculus)
Extends STLC with type abstraction and type application:
```
e ::= ... | Lambda alpha. e | e [T]
T ::= ... | forall alpha. T
```

Typing rules:
```
  Gamma |- e : T    alpha not free in Gamma
  ─────────────────────────────────────────  (T-TAbs)
  Gamma |- Lambda alpha. e : forall alpha. T

  Gamma |- e : forall alpha. T1
  ─────────────────────────────  (T-TApp)
  Gamma |- e [T2] : T1[T2/alpha]
```

---

### IV. LAMBDA CALCULUS FOUNDATIONS

#### Definition 56.10 (Untyped Lambda Calculus)
**Syntax:**
```
e ::= x           (variable)
    | lambda x. e (abstraction)
    | e e         (application)
```

**Free variables:** `FV(x) = {x}`, `FV(lambda x. e) = FV(e) \ {x}`, `FV(e1 e2) = FV(e1) union FV(e2)`

#### Definition 56.11 (Reduction Relations)

**Alpha-equivalence (~_alpha):** Renaming of bound variables
```
lambda x. e ~_alpha lambda y. e[y/x]    if y not in FV(e)
```

**Beta-reduction (->_beta):** The computational rule
```
(lambda x. e1) e2 ->_beta e1[e2/x]
```

**Eta-reduction (->_eta):** Extensionality
```
lambda x. e x ->_eta e    if x not in FV(e)
```

#### Definition 56.12 (Substitution)
```
x[e/x] = e
y[e/x] = y                     if y != x
(e1 e2)[e/x] = e1[e/x] e2[e/x]
(lambda y. e1)[e/x] = lambda y. (e1[e/x])    if y != x and y not in FV(e)
```

#### Theorem 56.4 (Church-Rosser / Confluence)
If `e ->* e1` and `e ->* e2` (where ->* is the reflexive-transitive closure of ->_beta), then there exists e3 such that `e1 ->* e3` and `e2 ->* e3`.

```
        e
       / \
      *   *
     /     \
    e1      e2
     \     /
      *   *
       \ /
        e3
```

**Corollary:** If e has a normal form, it is unique (up to alpha-equivalence).

#### Definition 56.13 (Normal Forms)
A term e is in **normal form** if no beta-reduction applies to e or any subterm.
A term e is **strongly normalizing** if all reduction sequences from e terminate.
A term e is **weakly normalizing** if some reduction sequence from e terminates.

**Example (non-terminating):** `Omega = (lambda x. x x)(lambda x. x x) ->_beta Omega`

#### Definition 56.14 (Church Encodings)

**Booleans:**
```
true  = lambda t. lambda f. t
false = lambda t. lambda f. f
if b then e1 else e2 = b e1 e2
```

**Church Numerals:**
```
0 = lambda f. lambda x. x
1 = lambda f. lambda x. f x
2 = lambda f. lambda x. f (f x)
n = lambda f. lambda x. f^n x

succ = lambda n. lambda f. lambda x. f (n f x)
plus = lambda m. lambda n. lambda f. lambda x. m f (n f x)
mult = lambda m. lambda n. lambda f. m (n f)
```

**Pairs:**
```
pair = lambda a. lambda b. lambda f. f a b
fst  = lambda p. p (lambda a. lambda b. a)
snd  = lambda p. p (lambda a. lambda b. b)
```

---

## LAMBDA 57 — MASTER COMPILER KERNEL

### V. LEXICAL ANALYSIS

#### Definition 57.1 (Regular Expression to DFA Pipeline)
```
Regex -> [Thompson] -> NFA -> [Subset] -> DFA -> [Minimize] -> Minimal DFA
```

#### Algorithm 57.1 (Thompson Construction: Regex -> NFA)
Construct NFA inductively on regex structure:

**Base cases:**
- Empty string epsilon: `(q0) --epsilon--> ((qf))`
- Single character a: `(q0) --a--> ((qf))`

**Inductive cases:**

**Concatenation (r1 r2):**
```
NFA(r1): q0 --...--> qf1
NFA(r2): q0' --...--> qf2
Result: q0 --...--> qf1 --epsilon--> q0' --...--> qf2
```

**Alternation (r1 | r2):**
```
         ┌─ epsilon ─> NFA(r1) ─ epsilon ─┐
new_q0 ──┤                                 ├──> new_qf
         └─ epsilon ─> NFA(r2) ─ epsilon ─┘
```

**Kleene star (r*):**
```
                    ┌── epsilon ──┐
new_q0 ─ epsilon ─> q0 ─ NFA(r) ─> qf ─ epsilon ─> new_qf
   │                      ↑         │
   └────── epsilon ───────┴─────────┘
```

#### Algorithm 57.2 (Subset Construction: NFA -> DFA)
```python
def subset_construction(nfa):
    start_state = epsilon_closure({nfa.start})
    dfa_states = {start_state}
    worklist = [start_state]
    transitions = {}

    while worklist:
        S = worklist.pop()
        for a in alphabet:
            T = epsilon_closure(move(S, a))
            if T not in dfa_states:
                dfa_states.add(T)
                worklist.append(T)
            transitions[(S, a)] = T

    final_states = {S for S in dfa_states if S & nfa.final_states}
    return DFA(start_state, dfa_states, transitions, final_states)

def epsilon_closure(states):
    closure = set(states)
    worklist = list(states)
    while worklist:
        q = worklist.pop()
        for r in nfa.epsilon_transitions[q]:
            if r not in closure:
                closure.add(r)
                worklist.append(r)
    return frozenset(closure)

def move(states, symbol):
    return {r for q in states for r in nfa.transitions.get((q, symbol), [])}
```

#### Algorithm 57.3 (DFA Minimization — Hopcroft's Algorithm Sketch)
**Idea:** Partition states into equivalence classes; states are equivalent iff they are indistinguishable by any input string.

```python
def minimize_dfa(dfa):
    # Initial partition: final vs non-final
    P = {dfa.final_states, dfa.states - dfa.final_states}
    W = {dfa.final_states}  # worklist of splitters

    while W:
        A = W.pop()
        for c in alphabet:
            # X = states that transition to A on c
            X = {q for q in dfa.states if dfa.delta(q, c) in A}
            for Y in list(P):
                intersection = Y & X
                difference = Y - X
                if intersection and difference:
                    P.remove(Y)
                    P.add(intersection)
                    P.add(difference)
                    if Y in W:
                        W.remove(Y)
                        W.add(intersection)
                        W.add(difference)
                    else:
                        W.add(min(intersection, difference, key=len))

    return construct_minimal_dfa(P, dfa)
```

**Complexity:** O(n log n) where n = |Q|.

---

### VI. PARSING

#### Definition 57.2 (FIRST and FOLLOW Sets)

**FIRST(alpha):** Set of terminals that can begin strings derived from alpha.
```
FIRST(epsilon) = {epsilon}
FIRST(a) = {a}                              for terminal a
FIRST(A) = Union of FIRST(rhs) for all A -> rhs
FIRST(X Y) = FIRST(X) if epsilon not in FIRST(X)
           = (FIRST(X) - {epsilon}) union FIRST(Y) otherwise
```

**FOLLOW(A):** Set of terminals that can appear immediately after A.
```
FOLLOW(S) includes $                        (end marker)
If A -> alpha B beta:
    FOLLOW(B) includes FIRST(beta) - {epsilon}
    If epsilon in FIRST(beta), FOLLOW(B) includes FOLLOW(A)
If A -> alpha B:
    FOLLOW(B) includes FOLLOW(A)
```

#### Definition 57.3 (LL(1) Grammar)
A grammar G is **LL(1)** iff for every pair of productions A -> alpha | beta:
1. `FIRST(alpha) intersection FIRST(beta) = empty`
2. If `epsilon in FIRST(alpha)`, then `FIRST(beta) intersection FOLLOW(A) = empty`

**LL(1) Parsing Table Construction:**
For each production A -> alpha:
- For each terminal a in FIRST(alpha), add A -> alpha to M[A, a]
- If epsilon in FIRST(alpha), for each b in FOLLOW(A), add A -> alpha to M[A, b]

#### Definition 57.4 (LR Parsing Family)

**LR(0) Item:** A production with a dot indicating parsing progress.
`A -> alpha . beta` means "we have seen alpha, expecting beta"

**Closure:**
```
closure(I) =
    repeat
        for each item A -> alpha . B beta in I
            for each production B -> gamma
                add B -> . gamma to I
    until no change
```

**Goto:**
```
goto(I, X) = closure({A -> alpha X . beta | A -> alpha . X beta in I})
```

**LR(0) Automaton:** States = sets of items, transitions via goto.

**SLR(1):** Use FOLLOW sets to resolve reduce actions.
- Reduce A -> alpha on input a only if a in FOLLOW(A)

**LALR(1):** Merge LR(1) states with same LR(0) core.

**LR(1) Item:** (A -> alpha . beta, a) where a is a lookahead terminal.

#### Algorithm 57.4 (Shift-Reduce Parsing)
```
stack = [0]                 # state stack
input = w$                  # input with end marker
while true:
    s = stack.top()
    a = input.lookahead()
    if action[s, a] == shift t:
        stack.push(a)
        stack.push(t)
        input.advance()
    else if action[s, a] == reduce A -> beta:
        pop 2*|beta| symbols from stack
        t = stack.top()
        stack.push(A)
        stack.push(goto[t, A])
        output production A -> beta
    else if action[s, a] == accept:
        return success
    else:
        error()
```

---

### VII. INTERMEDIATE REPRESENTATION AND OPTIMIZATION

#### Definition 57.5 (Three-Address Code)
Instructions with at most three addresses (operands):
```
x = y op z      (binary operation)
x = op y        (unary operation)
x = y           (copy)
goto L          (unconditional jump)
if x relop y goto L   (conditional jump)
param x         (parameter passing)
call p, n       (procedure call with n arguments)
return x        (return value)
x = y[i]        (indexed load)
x[i] = y        (indexed store)
```

#### Definition 57.6 (Control Flow Graph)
A **CFG** is a directed graph where:
- Nodes are **basic blocks** (maximal sequences of straight-line code)
- Edges represent control flow between blocks
- Entry and exit nodes are distinguished

**Basic Block Identification:**
1. Leaders: first instruction, targets of jumps, instructions after jumps
2. Block = sequence from leader to next leader (exclusive)

#### Definition 57.7 (Static Single Assignment Form)
In **SSA form**, each variable is assigned exactly once. At join points, **phi-functions** select values:
```
Original:           SSA:
x = 1               x1 = 1
if (...) {          if (...) {
  x = 2               x2 = 2
}                   }
y = x               x3 = phi(x1, x2)
                    y1 = x3
```

**Dominance Frontier** algorithm places phi-functions at minimal necessary points.

#### Optimization 57.1 (Constant Folding)
Evaluate constant expressions at compile time:
```
x = 3 + 5    -->    x = 8
```

#### Optimization 57.2 (Constant Propagation)
Replace variable uses with known constant values:
```
x = 5           x = 5
y = x + 3  -->  y = 8
```

#### Optimization 57.3 (Dead Code Elimination)
Remove code whose results are never used:
```
x = y + z       // remove if x is never used
```

#### Optimization 57.4 (Common Subexpression Elimination)
Compute repeated expressions once:
```
a = b + c       a = b + c
d = b + c  -->  d = a
```

#### Optimization 57.5 (Loop-Invariant Code Motion)
Move computations that don't change within a loop to before the loop:
```
for i in range(n):      t = x + y
    a[i] = x + y   -->  for i in range(n):
                            a[i] = t
```

#### Optimization 57.6 (Inlining)
Replace function call with function body:
```
def square(x): return x * x
y = square(5)    -->    y = 5 * 5    -->    y = 25
```

---

### VIII. CODE GENERATION (BRIEF)

#### Instruction Selection
Map IR operations to target machine instructions. Techniques:
- Tree pattern matching (tiling)
- BURS (Bottom-Up Rewrite System)

#### Register Allocation
Assign unlimited virtual registers to limited physical registers.

**Graph Coloring Approach:**
1. Build interference graph (variables that are live simultaneously share an edge)
2. Color graph with K colors (K = number of registers)
3. If coloring fails, spill variables to memory

**Linear Scan:** Faster alternative for JIT compilers; process live intervals in order.

#### Instruction Scheduling
Reorder instructions to minimize pipeline stalls and maximize parallelism, respecting data dependencies.

---

## LAMBDA 58 — MASTER AUTOMATA AND FORMAL LANGUAGES KERNEL

### IX. CHOMSKY HIERARCHY

| Type | Name | Automaton | Grammar Form | Example |
|------|------|-----------|--------------|---------|
| 3 | Regular | DFA/NFA | A -> aB, A -> a | a*b* |
| 2 | Context-Free | PDA | A -> gamma | a^n b^n |
| 1 | Context-Sensitive | LBA | alpha A beta -> alpha gamma beta | a^n b^n c^n |
| 0 | Recursively Enumerable | TM | alpha -> beta | Halting problem |

**Theorem 58.1 (Proper Containment)**
```
Regular strictsubset Context-Free strictsubset Context-Sensitive strictsubset Recursively Enumerable
```

Each inclusion is proper (strict).

---

### X. REGULAR LANGUAGES

#### Definition 58.1 (Deterministic Finite Automaton)
A **DFA** is a 5-tuple M = (Q, Sigma, delta, q0, F) where:
- Q is a finite set of states
- Sigma is the input alphabet
- delta: Q x Sigma -> Q is the transition function
- q0 in Q is the start state
- F subset Q is the set of accepting (final) states

**Language:** L(M) = {w in Sigma* | delta*(q0, w) in F}

where delta*(q, epsilon) = q and delta*(q, wa) = delta(delta*(q, w), a)

#### Definition 58.2 (Nondeterministic Finite Automaton)
An **NFA** is a 5-tuple M = (Q, Sigma, delta, q0, F) where:
- delta: Q x (Sigma union {epsilon}) -> P(Q) (power set)
- All other components as in DFA

#### Theorem 58.2 (NFA-DFA Equivalence)
For every NFA N, there exists a DFA D such that L(N) = L(D).
**Proof:** Subset construction (Algorithm 57.2).

#### Theorem 58.3 (Pumping Lemma for Regular Languages)
If L is regular, then there exists p >= 1 (pumping length) such that:
For every w in L with |w| >= p, there exist x, y, z with w = xyz such that:
1. |y| > 0
2. |xy| <= p
3. For all i >= 0: xy^i z in L

**Proof Technique (to show L is not regular):**
1. Assume L is regular with pumping length p
2. Choose w in L with |w| >= p (adversarial choice)
3. Consider all valid decompositions w = xyz
4. Find i such that xy^i z not in L
5. Contradiction; L is not regular

**Example:** L = {a^n b^n | n >= 0}
- Choose w = a^p b^p
- Any decomposition has y = a^k for some k >= 1 (since |xy| <= p)
- xy^0 z = a^(p-k) b^p not in L (unequal a's and b's)
- Contradiction: L is not regular

#### Theorem 58.4 (Closure Properties of Regular Languages)
Regular languages are closed under:
- Union: L1 union L2 (NFA construction)
- Intersection: L1 intersection L2 (product construction)
- Complement: Sigma* - L (swap final/non-final in DFA)
- Concatenation: L1 . L2 (NFA construction)
- Kleene star: L* (NFA construction)
- Reversal, homomorphism, inverse homomorphism

#### Theorem 58.5 (Myhill-Nerode Theorem)
L is regular iff the equivalence relation ~_L has finite index, where:
```
x ~_L y  iff  (for all z in Sigma*: xz in L <=> yz in L)
```

The number of equivalence classes equals the number of states in the minimal DFA.

---

### XI. CONTEXT-FREE LANGUAGES

#### Definition 58.3 (Pushdown Automaton)
A **PDA** is a 7-tuple M = (Q, Sigma, Gamma, delta, q0, Z0, F) where:
- Q = finite set of states
- Sigma = input alphabet
- Gamma = stack alphabet
- delta: Q x (Sigma union {epsilon}) x Gamma -> P(Q x Gamma*) = transition function
- q0 = start state
- Z0 in Gamma = initial stack symbol
- F subset Q = accepting states

**Acceptance:** By final state or by empty stack.

#### Theorem 58.6 (PDA-CFG Equivalence)
For every CFG G, there is a PDA M with L(G) = L(M), and vice versa.

#### Theorem 58.7 (Pumping Lemma for Context-Free Languages)
If L is context-free, there exists p >= 1 such that:
For every w in L with |w| >= p, there exist u, v, x, y, z with w = uvxyz such that:
1. |vy| > 0
2. |vxy| <= p
3. For all i >= 0: uv^i xy^i z in L

**Example:** L = {a^n b^n c^n | n >= 0} is not context-free.
- Choose w = a^p b^p c^p
- In any decomposition, vxy spans at most two distinct symbols
- Pumping disturbs the balance: uv^2 xy^2 z cannot have equal a's, b's, and c's
- L is not context-free

#### Algorithm 58.1 (CYK Algorithm)
For any CFG G in **Chomsky Normal Form** (productions: A -> BC or A -> a), determine w in L(G)? in O(n^3) time.

```python
def cyk(grammar, w):
    n = len(w)
    # table[i][j] = set of nonterminals deriving w[i:j+1]
    table = [[set() for _ in range(n)] for _ in range(n)]

    # Base case: single characters
    for i in range(n):
        for A -> a in grammar.productions:
            if a == w[i]:
                table[i][i].add(A)

    # Inductive case: substrings of increasing length
    for length in range(2, n + 1):
        for i in range(n - length + 1):
            j = i + length - 1
            for k in range(i, j):
                for A -> BC in grammar.productions:
                    if B in table[i][k] and C in table[k+1][j]:
                        table[i][j].add(A)

    return grammar.start_symbol in table[0][n-1]
```

#### Theorem 58.8 (Closure Properties of CFLs)
**Closed under:** union, concatenation, Kleene star, reversal, intersection with regular languages, homomorphism.

**NOT closed under:** intersection, complement.

**Example:** L1 = {a^n b^n c^m} and L2 = {a^m b^n c^n} are CFLs.
L1 intersection L2 = {a^n b^n c^n} is not context-free.

#### Definition 58.4 (Deterministic CFL)
Language accepted by a **deterministic PDA** (DPDA): at each step, at most one move is possible.

DCFLs are a proper subset of CFLs. DCFLs are closed under complement (but CFLs are not).

---

### XII. COMPUTABILITY

#### Definition 58.5 (Turing Machine)
A **TM** is a 7-tuple M = (Q, Sigma, Gamma, delta, q0, q_accept, q_reject) where:
- Q = finite set of states
- Sigma = input alphabet (not containing blank)
- Gamma = tape alphabet (Sigma subset Gamma, blank in Gamma)
- delta: Q x Gamma -> Q x Gamma x {L, R} = transition function
- q0 = start state
- q_accept = accepting state
- q_reject = rejecting state (q_reject != q_accept)

#### Definition 58.6 (Church-Turing Thesis)
Any function computable by an "effective procedure" is computable by a Turing machine.
This is a thesis (not a theorem) — it cannot be formally proven.

#### Definition 58.7 (Decidability)
- A language L is **decidable** (recursive) if some TM halts on all inputs and accepts exactly L.
- A language L is **recognizable** (recursively enumerable) if some TM accepts exactly L (may not halt on non-members).

#### Theorem 58.9 (Halting Problem is Undecidable)
**HALT** = {<M, w> | TM M halts on input w} is undecidable.

**Proof (Diagonalization):**
Assume H decides HALT. Construct D:
```
D on input <M>:
    Run H on <M, <M>>
    If H accepts, loop forever
    If H rejects, accept
```

What does D do on input <D>?
- If D halts on <D>, then H(<D, <D>>) accepts, so D loops. Contradiction.
- If D doesn't halt on <D>, then H(<D, <D>>) rejects, so D accepts (halts). Contradiction.

Therefore, H cannot exist.

#### Definition 58.8 (Mapping Reducibility)
A **reduces to** B (written A <=_m B) if there exists a computable function f such that:
```
x in A  iff  f(x) in B
```

If A <=_m B and B is decidable, then A is decidable.
If A <=_m B and A is undecidable, then B is undecidable.

#### Theorem 58.10 (Rice's Theorem)
Every non-trivial semantic property of Turing machines is undecidable.

A property P is **semantic** if it depends only on the language recognized, not on the machine's structure.
A property is **non-trivial** if some TMs have it and some don't.

**Examples of undecidable questions:**
- Does M accept the empty string?
- Is L(M) regular?
- Is L(M) = Sigma*?

---

## LAMBDA 59 — MASTER LINGUISTICS KERNEL

### XIII. PHONOLOGY

#### Definition 59.1 (Phoneme vs Allophone)
A **phoneme** is a contrastive sound unit that distinguishes meaning.
An **allophone** is a phonetic variant of a phoneme occurring in complementary distribution.

**Test:** Minimal pairs — words differing in exactly one sound.
- English /p/ vs /b/: "pat" vs "bat" — distinct phonemes
- English [p] vs [p^h]: "spin" [p] vs "pin" [p^h] — allophones of /p/

#### Definition 59.2 (Distinctive Features — Chomsky & Halle 1968)
Phonemes decompose into binary features:

| Feature | Description | Examples |
|---------|-------------|----------|
| [+/- voice] | Vocal cord vibration | [b] = +voice, [p] = -voice |
| [+/- nasal] | Airflow through nose | [m] = +nasal, [b] = -nasal |
| [+/- continuant] | Continuous airflow | [s] = +cont, [t] = -cont |
| [+/- anterior] | Produced in front of mouth | [t] = +ant, [k] = -ant |
| [+/- coronal] | Tongue blade raised | [t] = +cor, [k] = -cor |

#### Definition 59.3 (Phonological Rules)
Standard notation: **A -> B / C _ D**
"A becomes B in the environment after C and before D"

**Examples:**
- Aspiration: /p/ -> [p^h] / # _ (word-initially before vowel)
- Flapping: /t/ -> [r] / V _ V (between vowels in American English)
- Nasal assimilation: /n/ -> [m] / _ [+labial] ("input" -> [imput])

#### Definition 59.4 (Syllable Structure)
```
        Syllable (sigma)
       /         \
    Onset       Rhyme
              /       \
          Nucleus    Coda
```

**Phonotactic Constraints:** Language-specific restrictions on sound sequences.
- English: /str/ is valid onset, */tsr/ is not
- Japanese: CV structure strongly preferred (few codas)

---

### XIV. MORPHOLOGY

#### Definition 59.5 (Morpheme Types)

| Type | Definition | Examples |
|------|------------|----------|
| Free | Can stand alone | book, run, happy |
| Bound | Must attach to another morpheme | -ed, -ing, un-, re- |
| Root | Core meaning | teach in teacher |
| Affix | Attaches to root | -er in teacher |

**Affix Types:**
- Prefix: before root (un-happy)
- Suffix: after root (happi-ness)
- Infix: within root (Tagalog: sulat "write" -> s-um-ulat "wrote")
- Circumfix: around root (German: ge-mach-t "made")

#### Definition 59.6 (Inflectional vs Derivational Morphology)

| Inflectional | Derivational |
|--------------|--------------|
| Changes grammatical category | Changes meaning or word class |
| Productive, regular | Less productive, may be irregular |
| Outer layer | Inner layer |
| Examples: -s (plural), -ed (past) | Examples: -ness, -ize, un- |

**Ordering:** Derivation applies before inflection.
`nation -> national -> nationalize -> nationalizes`
(root -> deriv -> deriv -> inflect)

#### Definition 59.7 (Morphological Processes)

1. **Affixation:** Adding morphemes (most common)
2. **Compounding:** Combining roots (blackboard, sunflower)
3. **Reduplication:** Repeating all or part (Indonesian: anak "child" -> anak-anak "children")
4. **Ablaut/Apophony:** Vowel change (sing-sang-sung)
5. **Suppletion:** Irregular forms (go-went, good-better)

#### Definition 59.8 (Morphophonological Alternations)
Phonological changes at morpheme boundaries:
- English plural: /s/, /z/, /iz/ depending on final sound
  - cats /s/, dogs /z/, watches /iz/
- Russian: consonant mutations before certain suffixes

---

### XV. SYNTAX

#### Definition 59.9 (Phrase Structure Rules)
```
S  -> NP VP
NP -> (Det) (AdjP) N (PP)
VP -> V (NP) (PP) (AdvP)
PP -> P NP
AdjP -> (Adv) Adj
AdvP -> (Adv) Adv
```

#### Definition 59.10 (X-bar Theory)
All phrases have uniform structure:

```
        XP (maximal projection)
       /  \
    Spec   X' (X-bar)
          /  \
         X    Complement
       (head)
```

**Parameters:**
- Head position: head-initial (English: V NP) vs head-final (Japanese: NP V)
- Specifier position: Spec-head-Comp order

**Examples:**
```
        NP                          VP
       /  \                        /  \
    Spec   N'                   Spec   V'
    (the)  |                          /  \
           N'                        V    NP
          / \                      (eat) (apples)
         N   PP
      (student)
```

#### Definition 59.11 (Constituency vs Dependency Grammar)

**Constituency (Phrase Structure):**
- Hierarchical grouping into phrases
- Trees with phrasal nodes
- "The big dog" forms an NP constituent

**Dependency:**
- Binary relations between words
- Head-dependent relationships
- No phrasal nodes, only lexical

```
Constituency:           Dependency:
      S                   saw
    /   \                / | \
   NP    VP            I  dog  the
   |    / \                |
   I   V   NP            big
      saw  |
          NP
         / \
       Det  N
       the dog
```

#### Definition 59.12 (Movement and Traces)
Elements can move from base position, leaving a **trace** (t):

**Wh-movement:**
```
Base: You saw [who]
Surface: [Who]_i did you see t_i
```

**Constraints on movement:**
- Subjacency (island constraints)
- Empty Category Principle (ECP)

#### Definition 59.13 (Universal Grammar — Chomsky)
Innate linguistic faculty with:
- **Principles:** Universal constraints (e.g., structure dependence)
- **Parameters:** Binary switches set by exposure (e.g., head direction)

The **Poverty of the Stimulus** argument: children acquire complex grammar from limited data, suggesting innate structure.

---

### XVI. SEMANTICS (BRIEF)

#### Principle 59.1 (Compositionality — Frege)
The meaning of a complex expression is determined by the meanings of its parts and the rules combining them.

```
[[the big dog]] = [[the]]([[big]]([[dog]]))
```

#### Definition 59.14 (Truth Conditions)
The meaning of a sentence = conditions under which it is true.

```
[[Snow is white]] = 1 iff snow is white
```

#### Definition 59.15 (Lambda Calculus in Semantics)
**Type Theory:**
- e = entity type
- t = truth value type
- <e,t> = function from entities to truth values (predicates)
- <e,<e,t>> = two-place relations

**Example:**
```
[[dog]] = lambda x. dog(x) : <e,t>
[[big]] = lambda P. lambda x. big(x) and P(x) : <<e,t>,<e,t>>
[[big dog]] = [[big]]([[dog]]) = lambda x. big(x) and dog(x)
```

#### Principle 59.2 (Grice's Maxims of Pragmatics)
1. **Quantity:** Be informative, not more than needed
2. **Quality:** Be truthful, have evidence
3. **Relation:** Be relevant
4. **Manner:** Be clear, brief, orderly

**Implicature:** Inferences arising from maxim adherence/violation.

---

## LAMBDA 60 — MASTER RUSSIAN LANGUAGE ABSTRACTION KERNEL

### XVII. VERBAL ASPECT

#### Definition 60.1 (Aspectual Opposition)
Russian verbs come in **aspectual pairs**:
- **Imperfective (несовершенный вид / nesovershonnyy vid):** Unbounded, ongoing, repeated
- **Perfective (совершенный вид / sovershonnyy vid):** Bounded, completed, single event with result

#### Formation of Aspectual Pairs

| Method | Imperfective | Perfective | Meaning |
|--------|--------------|------------|---------|
| Prefixation | писать (pisat') | написать (napisat') | to write |
| Suffixation | решать (reshat') | решить (reshit') | to solve |
| Suppletion | говорить (govorit') | сказать (skazat') | to say |
| Stress shift | разрезать (razrezat') | разрезать (razrezat') | to cut |

#### Aspect Selection Rules

| Context | Aspect | Example |
|---------|--------|---------|
| Ongoing action | Imperfective | Я читал книгу (I was reading a book) |
| Habitual/repeated | Imperfective | Я часто читал книги (I often read books) |
| General truth/ability | Imperfective | Он хорошо плавает (He swims well) |
| Completed single event | Perfective | Я прочитал книгу (I read/finished the book) |
| Result achieved | Perfective | Я написал письмо (I wrote [completed] a letter) |
| Sequential events | Perfective | Он встал и вышел (He got up and left) |

#### Aspect in Different Tenses

| Tense | Imperfective | Perfective |
|-------|--------------|------------|
| Past | читал / читала / читало / читали | прочитал / -а / -о / -и |
| Present | читаю / читаешь / ... | (no present — would be future) |
| Future | буду читать | прочитаю |
| Imperative | читай(те) | прочитай(те) |
| Infinitive | читать | прочитать |

**Note:** Perfective verbs have no present tense; their conjugated forms express future meaning.

#### Definition 60.2 (Biaspectual Verbs)
Some verbs (especially borrowings) can be either aspect:
- телефонировать (telefonirovat') — to telephone
- организовать (organizovat') — to organize

Context determines aspect; some speakers add prefixes for explicit perfectivity.

---

### XVIII. CASE SYSTEM

#### The Six Cases of Russian

| Case | Russian Name | Question | Primary Functions |
|------|--------------|----------|-------------------|
| Nominative | Именительный (Imenitel'nyy) | Кто? Что? | Subject, predicate nominal |
| Genitive | Родительный (Roditel'nyy) | Кого? Чего? | Possession, negation, quantity, partitive |
| Dative | Дательный (Datel'nyy) | Кому? Чему? | Indirect object, experiencer, recipient |
| Accusative | Винительный (Vinitel'nyy) | Кого? Что? | Direct object, destination |
| Instrumental | Творительный (Tvoritel'nyy) | Кем? Чем? | Instrument, means, accompaniment, predicate |
| Prepositional | Предложный (Predlozhnyy) | О ком? О чём? | Location, topic (always with preposition) |

#### Masculine Noun Declension (студент / student)

| Case | Singular | Plural |
|------|----------|--------|
| Nom | студент | студенты |
| Gen | студента | студентов |
| Dat | студенту | студентам |
| Acc | студента* | студентов* |
| Inst | студентом | студентами |
| Prep | студенте | студентах |

*Accusative = Genitive for animate nouns; = Nominative for inanimate.

#### Feminine Noun Declension (книга / kniga / book)

| Case | Singular | Plural |
|------|----------|--------|
| Nom | книга | книги |
| Gen | книги | книг |
| Dat | книге | книгам |
| Acc | книгу | книги |
| Inst | книгой | книгами |
| Prep | книге | книгах |

#### Neuter Noun Declension (окно / okno / window)

| Case | Singular | Plural |
|------|----------|--------|
| Nom | окно | окна |
| Gen | окна | окон |
| Dat | окну | окнам |
| Acc | окно | окна |
| Inst | окном | окнами |
| Prep | окне | окнах |

#### Case Government

**Verbs governing specific cases:**
- Genitive: бояться (to fear), избегать (to avoid), хотеть (with partitive)
- Dative: помогать (to help), верить (to believe), звонить (to call)
- Instrumental: управлять (to govern), интересоваться (to be interested in)

**Prepositions:**
| Preposition | Case(s) | Meaning |
|-------------|---------|---------|
| в (v) | Acc / Prep | into / in |
| на (na) | Acc / Prep | onto / on |
| с (s) | Gen / Inst | from / with |
| о (o) | Prep | about |
| к (k) | Dat | toward |
| от (ot) | Gen | from |
| без (bez) | Gen | without |
| для (dlya) | Gen | for |

---

### XIX. WORD ORDER AND INFORMATION STRUCTURE

#### Definition 60.3 (Basic Word Order)
Russian has relatively free word order with SVO as the neutral/unmarked pattern.

```
Canonical: Студент читает книгу.
           Student reads  book.
           S       V      O
```

#### Topic-Comment Structure
**Theme (topic):** Known/old information — tends to come first
**Rheme (comment):** New information — tends to come last

```
Neutral: Студент читает книгу.
         (Student is reading a book — neutral statement)

OSV:     Книгу читает студент.
         (It's a student who's reading the book — emphasis on "student")

OVS:     Книгу студент читает.
         (The book, the student is reading — topic = book)
```

#### Definition 60.4 (Clitic Placement)
Short-form pronouns and particles tend toward second position (Wackernagel's Law):

```
Он мне её дал.     (He gave it to me)
He me.DAT it.ACC gave
```

#### Negative Constructions
Russian uses **multiple negation**:

```
Никто   ничего    не   знает.
Nobody  nothing   not  knows
"Nobody knows anything."

Я никогда никому   ничего    не   говорил.
I never   to.nobody nothing  not  said
"I never said anything to anyone."
```

**Genitive of Negation:** Direct objects of negated verbs often take genitive:
```
Affirmative: Я читаю книгу (Acc)
Negative:    Я не читаю книги (Gen)  — formal/literary
             Я не читаю книгу (Acc)  — colloquial
```

---

### XX. MORPHOSYNTACTIC INTERACTIONS

#### Agreement Patterns
Russian exhibits rich agreement in **gender**, **number**, and **case**:

```
Adjective-Noun Agreement:
новый   студент    (new.MASC.NOM.SG student.MASC.NOM.SG)
новая   книга      (new.FEM.NOM.SG book.FEM.NOM.SG)
новое   окно       (new.NEUT.NOM.SG window.NEUT.NOM.SG)
новые   студенты   (new.PL.NOM students.PL.NOM)
```

#### Verb Conjugation

**Present Tense (Imperfective only):**

| Person | читать (I conj.) | говорить (II conj.) |
|--------|------------------|---------------------|
| я | читаю | говорю |
| ты | читаешь | говоришь |
| он/она/оно | читает | говорит |
| мы | читаем | говорим |
| вы | читаете | говорите |
| они | читают | говорят |

**Past Tense (Gender Agreement, not person):**

| Gender/Number | читать | говорить |
|---------------|--------|----------|
| Masc Sg | читал | говорил |
| Fem Sg | читала | говорила |
| Neut Sg | читало | говорило |
| Plural | читали | говорили |

#### Participles (Причастия / Prichastiya)

Four participial forms from the intersection of voice and tense:

| | Active | Passive |
|---|--------|---------|
| **Present** | читающий (reading) | читаемый (being read) |
| **Past** | читавший (having read) | прочитанный (read/having been read) |

**Formation:**
- Present Active: stem + -ущ/-ющ (I) or -ащ/-ящ (II) + adj endings
- Past Active: past stem + -вш/-ш + adj endings
- Present Passive: 1pl stem + -ем/-им + adj endings (imperfective only)
- Past Passive: infinitive stem + -нн/-енн/-т + adj endings (perfective only)

#### Verbal Adverbs (Деепричастия / Deeprichastiya)

| Type | Formation | Meaning |
|------|-----------|---------|
| Imperfective | stem + -а/-я | Simultaneous action |
| Perfective | past stem + -в/-вши | Prior action |

```
Читая книгу, он заснул.
Reading a book, he fell asleep (while reading)

Прочитав книгу, он заснул.
Having read the book, he fell asleep (after reading)
```

---

## XXI. WORKED EXAMPLES

### Example A: Type Derivation in Simply-Typed Lambda Calculus

**Problem:** Derive the type of `lambda f. lambda x. f (f x)` (the composition function applied twice).

**Solution:**

Assume we want to find type T such that `empty |- lambda f. lambda x. f (f x) : T`.

Step 1: Apply T-Abs twice
```
f:T1 |- lambda x. f (f x) : T2 -> T3
means
f:T1, x:T2 |- f (f x) : T3
```

Step 2: Apply T-App to `f (f x)`
```
f:T1, x:T2 |- f : T4 -> T3
f:T1, x:T2 |- f x : T4
```

Step 3: From T-Var, `f:T1 |- f : T1`, so `T1 = T4 -> T3`.

Step 4: Apply T-App to `f x`
```
f:T1, x:T2 |- f : T5 -> T4
f:T1, x:T2 |- x : T5
```

Step 5: From T-Var, `x:T2 |- x : T2`, so `T5 = T2`.
Also, `f : T1 = T5 -> T4 = T2 -> T4`.

Step 6: Unify constraints:
```
T1 = T4 -> T3
T1 = T2 -> T4
Therefore: T4 -> T3 = T2 -> T4
Therefore: T4 = T2 and T3 = T4 = T2
```

Step 7: Substitute back:
```
T1 = T2 -> T2
T = T1 -> (T2 -> T3) = (T2 -> T2) -> (T2 -> T2)
```

**Final Type:**
```
lambda f. lambda x. f (f x) : (A -> A) -> (A -> A)
```

This is the "twice" combinator — it takes a function and returns its twofold composition.

---

### Example B: Pumping Lemma Proof that {a^n b^n : n >= 0} is Not Regular

**Problem:** Prove that L = {a^n b^n | n >= 0} is not regular.

**Proof:**

Assume for contradiction that L is regular. Then by the Pumping Lemma, there exists a pumping length p >= 1.

**Step 1:** Choose a string in L with length >= p.
Let w = a^p b^p. Clearly |w| = 2p >= p and w in L.

**Step 2:** By the Pumping Lemma, w = xyz where:
1. |y| > 0
2. |xy| <= p
3. For all i >= 0: xy^i z in L

**Step 3:** Analyze possible decompositions.
Since |xy| <= p and w starts with p a's, the substring xy consists entirely of a's.
Therefore y = a^k for some k >= 1.

**Step 4:** Pump down (i = 0).
```
xy^0 z = xz = a^(p-k) b^p
```

Since k >= 1, we have p - k < p, so the number of a's is less than the number of b's.

**Step 5:** Check membership.
a^(p-k) b^p not in L because (p - k) != p.

**Step 6:** Contradiction.
This violates condition 3 of the Pumping Lemma.

**Conclusion:** Our assumption that L is regular must be false. Therefore, L is not regular. QED.

---

### Example C: Russian Aspect Selection in Context

**Problem:** Translate "Yesterday I read a book" into Russian, choosing the correct aspect. Analyze when each aspect is appropriate.

**Analysis:**

The English sentence is ambiguous:
1. "I was reading a book (for some time)" — process, no completion implied
2. "I read a book (finished it)" — completed action, result achieved

**Russian Translations:**

**Imperfective (читал / chital):**
```
Вчера я читал книгу.
Vchera ya chital knigu.
Yesterday I read.IMPF book.ACC
```
Implication: Reading was happening, but completion is not asserted. Maybe interrupted, maybe ongoing over a period.

**Perfective (прочитал / prochital):**
```
Вчера я прочитал книгу.
Vchera ya prochital knigu.
Yesterday I read.PF book.ACC
```
Implication: The book was completed. There is a result (the book is now read).

**Aspect Selection Decision Tree:**

1. Is the focus on the process/activity itself? -> Imperfective
   - "Что ты делал вчера?" "Читал книгу."
   - (What did you do? I was reading.)

2. Is completion/result emphasized? -> Perfective
   - "Ты прочитал ту книгу?" "Да, прочитал."
   - (Did you finish that book? Yes, I did.)

3. Is it a repeated/habitual action? -> Imperfective
   - "Каждый день я читал по часу."
   - (Every day I read for an hour.)

4. Is it a single completed event in a sequence? -> Perfective
   - "Я прочитал книгу и лёг спать."
   - (I finished the book and went to bed.)

**Case Analysis:**

In the example sentence, both nouns take these cases:
- я (ya) — Nominative (subject)
- книгу (knigu) — Accusative (direct object of читать)

The verb agrees with the subject in gender (masculine читал/прочитал if speaker is male).

---

## XXII. QUICK REFERENCE CARD

```
╔══════════════════════════════════════════════════════════════════════╗
║                    LAMBDA 56-60 QUICK REFERENCE                      ║
╠══════════════════════════════════════════════════════════════════════╣
║ CHOMSKY HIERARCHY                                                    ║
║   Type 3: Regular      ⊂ DFA/NFA, regex                              ║
║   Type 2: Context-Free ⊂ PDA, CFG                                    ║
║   Type 1: Context-Sens ⊂ LBA                                         ║
║   Type 0: Rec. Enum.   ⊂ TM                                          ║
╠══════════════════════════════════════════════════════════════════════╣
║ TYPE SYSTEM RULES                                                    ║
║   T-Var:  x:T ∈ Γ  ⟹  Γ ⊢ x : T                                     ║
║   T-Abs:  Γ,x:T₁ ⊢ e:T₂  ⟹  Γ ⊢ (λx:T₁.e) : T₁→T₂                   ║
║   T-App:  Γ ⊢ e₁:T₁→T₂, Γ ⊢ e₂:T₁  ⟹  Γ ⊢ e₁ e₂ : T₂                ║
║                                                                      ║
║ TYPE SAFETY = PROGRESS + PRESERVATION                                ║
╠══════════════════════════════════════════════════════════════════════╣
║ LAMBDA CALCULUS                                                      ║
║   β-reduction:  (λx.e₁) e₂  →β  e₁[e₂/x]                             ║
║   Church-Rosser: Confluence — normal forms are unique                ║
║                                                                      ║
║ CHURCH NUMERALS                                                      ║
║   n̄ = λf.λx.fⁿ(x)                                                    ║
║   succ = λn.λf.λx.f(n f x)                                           ║
║   plus = λm.λn.λf.λx.m f (n f x)                                     ║
╠══════════════════════════════════════════════════════════════════════╣
║ COMPILER PIPELINE                                                    ║
║   Source → Lexer → Parser → AST → IR → Optimizer → CodeGen → Target ║
║                                                                      ║
║   Regex → Thompson → NFA → Subset → DFA → Hopcroft → MinDFA          ║
║                                                                      ║
║ PARSING                                                              ║
║   LL(1): FIRST/FOLLOW, predictive table                              ║
║   LR: Items, Closure, Goto, Shift-Reduce                             ║
╠══════════════════════════════════════════════════════════════════════╣
║ PUMPING LEMMAS                                                       ║
║   Regular:      w = xyz,  |y|>0, |xy|≤p,  xy^i z ∈ L                 ║
║   Context-Free: w = uvxyz, |vy|>0, |vxy|≤p, uv^i xy^i z ∈ L          ║
╠══════════════════════════════════════════════════════════════════════╣
║ COMPUTABILITY                                                        ║
║   HALT undecidable (diagonalization)                                 ║
║   Rice's Theorem: non-trivial semantic properties undecidable        ║
║   A ≤ₘ B: if B decidable then A decidable                            ║
╠══════════════════════════════════════════════════════════════════════╣
║ LINGUISTICS                                                          ║
║   Phonological Rule: A → B / C _ D                                   ║
║   X-bar: XP → Spec X' → Spec X Comp                                  ║
║   Compositionality: ⟦AB⟧ = ⟦A⟧(⟦B⟧)                                  ║
╠══════════════════════════════════════════════════════════════════════╣
║ RUSSIAN ASPECT                                                       ║
║   Imperfective: ongoing, habitual, no result focus                   ║
║   Perfective: completed, single event, result achieved               ║
║                                                                      ║
║ RUSSIAN CASES                                                        ║
║   Nom (Кто?)  Gen (Кого?)  Dat (Кому?)                               ║
║   Acc (Кого?) Inst (Кем?)  Prep (О ком?)                             ║
║                                                                      ║
║ ANIMACY: Acc.Anim = Gen, Acc.Inanim = Nom (masc/pl)                  ║
╚══════════════════════════════════════════════════════════════════════╝
```

---

## XXIII. SYNTHESIS: COMPUTATION MEETS LANGUAGE

### The Chomsky Hierarchy in Natural Language

The Chomsky hierarchy originated in linguistics (Chomsky 1956) before being adopted by computer science:

| Hierarchy Level | Computational | Natural Language |
|-----------------|---------------|------------------|
| Regular | Lexical patterns | Phonotactics, some morphology |
| Context-Free | Programming syntax | Phrase structure (approximately) |
| Context-Sensitive | Some type systems | Agreement, movement constraints |
| Unrestricted | General computation | Full natural language (debated) |

**Key Question:** Where does natural language fit?
- Simple phrase structure: roughly context-free
- Long-distance dependencies (wh-movement): mildly context-sensitive
- Cross-serial dependencies (Swiss German): beyond context-free

**Mildly Context-Sensitive Grammars:** Tree-Adjoining Grammars (TAGs), Combinatory Categorial Grammar (CCG) capture natural language more precisely than CFGs.

### Curry-Howard Correspondence

**Types are Propositions, Programs are Proofs:**

| Type Theory | Logic |
|-------------|-------|
| Type A | Proposition A |
| Term e : A | Proof of A |
| A -> B | A implies B |
| A x B | A and B |
| A + B | A or B |
| Void (empty type) | Falsehood |
| Unit | Truth |

**Simply Typed Lambda Calculus corresponds to Propositional Logic:**
```
Γ ⊢ e : A → B    Γ ⊢ e' : A
─────────────────────────────  (Modus Ponens)
        Γ ⊢ e e' : B
```

**System F corresponds to Second-Order Logic:**
```
∀α. (α → α)  corresponds to  ∀P. (P → P)
```

### Computational Morphology: FSTs for Russian

Russian morphology can be modeled using **Finite State Transducers (FSTs)**:

```
Input:  студент + Dat + Pl
        (student) (dative) (plural)

FST Processing:
  студент → студент (lexical lookup)
  + Dat + Pl → -ам (morphological rule)

Output: студентам
```

**Cascade Architecture:**
```
Lexical FST → Morphotactic FST → Phonological FST
```

**Handling Alternations:**
- Consonant mutations: к → ч before certain suffixes
- Vowel fleeting: -ец → -ц- (отец → отца)
- Stress shifts (requires additional tier)

**Two-Level Morphology (Koskenniemi 1983):**
Parallel rules relating lexical and surface representations, avoiding rule ordering issues.

### Formal Grammar of Natural Language

**Russian in the Hierarchy:**

1. **Phonology:** Largely regular (phonotactic constraints as FSAs)

2. **Morphology:** Complex but finite-state
   - 6 cases x 3 genders x 2 numbers x 3 declensions ≈ finite paradigms
   - Aspectual pairs: morphological but semantically significant

3. **Syntax:** Context-free core + movement
   - Free word order: multiple derivations for same meaning
   - Agreement: feature unification (context-sensitive flavor)
   - Long-distance dependencies: beyond strict CFG

4. **Full language:** Mildly context-sensitive
   - Scrambling with case-marking allows recovery
   - Computational complexity: polynomial parsing possible

**Conclusion:** Russian, like other natural languages, occupies a space slightly beyond context-free but well within decidability — "mildly context-sensitive" in formal terms, with efficient parsing algorithms available.

---

*Document generated by The Inspector (Lambda_plt, Lambda_compiler, Lambda_automata, Lambda_ling, Lambda_rus).*
*Part of the Sixtyfold Engine Expansion (Lambdas 46-60), Panepistimion Council.*
