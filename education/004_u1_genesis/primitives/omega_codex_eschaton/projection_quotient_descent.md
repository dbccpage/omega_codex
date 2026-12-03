# Projection, Quotient, Obstruction, and Descent

> **AuthorityEffect:** None.  
> **Provenance:** Single-source companion lesson paired with `DiffInterface.lean` and `ObsDescent.lean` (pinned `dbccpage/19L57G1` @ `f7bc4af97ed616c9f03c791dc038ae65146bd9ff`). Markdown uses sequential sections for clean GitHub rendering; the synchronized HTML and PDF editions lay the same content out side by side in two columns.  
> **Regeneration:** `python education/4_genesis_primitives/omega_codex_eschaton/generate_handout.py --render-pdf`

---

## 1. Projection: What does the report omit?

### Plain English

Imagine three cards resting face-down on a table: **A** is red, **B** is red, and **C** is blue.

Close your eyes and ask a helper to read out only the **colors**: *"red, red, blue."*

- The cards **A**, **B**, and **C** remain untouched on the table—the report **omits** card identity rather than destroying the cards.
- Likewise, running `SELECT report FROM cards;` leaves the original `cards` table intact while returning an unordered multiset of color values (`red, red, blue`, keeping duplicates).
- However, a listener who receives **only** the color `"red"` has not been given enough information to tell whether the helper looked at card **A** or card **B**.

### Exact mathematics and example — Relational Projection & Report Function v

Supply input carrier $X = \{A, B, C\}$, report codomain $V = \{\mathrm{red}, \mathrm{blue}\}$, and report map $v : X \to V$:

$$v(A) = \mathrm{red}, \qquad v(B) = \mathrm{red}, \qquad v(C) = \mathrm{blue}.$$

```sql
SELECT report FROM cards;
-- Returns multiset: red, red, blue (order unspecified; source table `cards` is unchanged)
```

```text
[Card A] ──┐
           ├── v(x) (report color; omits card letter) ──► "red"
[Card B] ──┘
[Card C] ───── v(x) (report color; omits card letter) ──► "blue"
```

---

## 2. Difference need not mean subtraction

### Plain English

In arithmetic, "difference" often means subtracting numbers ($5 - 3 = 2$). In `DiffInterface`, comparing two inputs $x$ and $y$ means producing a typed comparison result $\delta(x, y) : R$, paired with a condition $\operatorname{Zero} : R \to \mathrm{Prop}$ specifying **which results count as zero difference**.

- **Condition vs. algorithm:** In the general Lean interface, `Zero : R → Prop` states a logical condition; it supplies **no** general decision procedure (`Decidable`). In our finite three-card color example, equality of the color strings `"red"` and `"blue"` is decidable, so Python can compute `u == w` directly.
- **Different raw results can both satisfy `Zero`:** Under `kernelObs v`, comparing **A** and **B** yields `("red", "red")` while comparing **C** and **C** yields `("blue", "blue")`. Those two comparison pairs are unequal in $R$, yet both satisfy `Zero`.
- **Supplied equivalence laws:** Arbitrary $\delta$ and $\operatorname{Zero}$ need not behave like agreement. An observer `DiffObs X R` must supply proofs of three laws for $x \sim y :\iff \operatorname{Zero}(\delta(x, y))$:
  1. **Reflexivity:** Every input agrees with itself ($x \sim x$).
  2. **Symmetry:** If $x$ agrees with $y$, then $y$ agrees with $x$ ($x \sim y \Rightarrow y \sim x$).
  3. **Transitivity:** If $x \sim y$ and $y \sim z$, then $x \sim z$.

### Exact mathematics and example — Typed Observer Interface (DiffObs)

```lean
structure DiffObs (X R : Type) where
  delta : X → X → R
  Zero  : R → Prop   -- condition only; no general Decidable instance assumed
  zero_refl  : ∀ x, Zero (delta x x)
  zero_symm  : ∀ {x y}, Zero (delta x y) → Zero (delta y x)
  zero_trans : ∀ {x y z}, Zero (delta x y) → Zero (delta y z) → Zero (delta x z)
```

$$x \sim_O y \iff \operatorname{ZeroRel}(O, x, y) :\iff O.\operatorname{Zero}(O.\delta(x, y)).$$

For `kernelObs v` ($R = V \times V$):

$$\delta(x, y) = (v(x), v(y)), \qquad \operatorname{Zero}(u, w) :\iff u = w,$$

$$\delta(A, B) = (\mathrm{red}, \mathrm{red}) \neq (\mathrm{blue}, \mathrm{blue}) = \delta(C, C), \quad \text{with } \operatorname{Zero}(\delta(A, B)) \land \operatorname{Zero}(\delta(C, C)).$$

Pinned source: [`DiffInterface.lean#L28-L80`](https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/lean4/Derivation/DiffInterface.lean#L28-L80).

---

## 3. Quotient & Descent: When can a pile answer a question?

### Plain English

Once the three equivalence laws hold, we group agreeing inputs into **agreement classes** (piles), forming the quotient $X / {\sim_O}$ without deleting $X$:

- **Red Class:** $\{A, B\}$, so $[A]_O = [B]_O$.
- **Blue Class:** $\{C\}$, so $[A]_O \neq [C]_O$.

Suppose we have a question $q : X \to Y$. When does there exist a class-level rule $\bar{q} : X/{\sim_O} \to Y$ that gives the exact same answer as $q$ **at every input $x$**?

Let's read each symbol in $(\forall x,\; q(x) = \bar{q}(\pi(x))) \iff q = \bar{q} \circ \pi$:

1. **$\pi$ (quotient projection):** sends each input $x$ to its agreement class $\pi(x) = [x]_O$.
2. **$\bar{q}$ ("$q$-bar", the descended map):** reads **only** the class $[x]_O$ and outputs an answer in $Y$.
3. **$\circ$ (composition, "then"):** $(\bar{q} \circ \pi)(x)$ means $\bar{q}(\pi(x))$—first send $x$ to its class, then evaluate $\bar{q}$.
4. **$\forall x$ (for every input):** function equality $q = \bar{q} \circ \pi$ requires agreement at **every** $x \in X$; matching at one sample card is insufficient.

**Exact criterion (`ClassConstant`):** $\bar{q}$ exists (and is unique on the whole quotient) if and only if whenever $x \sim_O y$, we have $q(x) = q(y)$.
- *"Is the card red?"* agrees across $\{A, B\}$ (`True` on both) $\implies$ **descends**.
- *"Is the card A?"* disagrees on $A \sim_O B$ (`True` vs. `False`) $\implies$ **blocked**.

### Exact mathematics and example — Quotient Classes & Exact Descent Criterion (descend_exists_iff)

$$[x]_O = [y]_O \iff x \sim_O y, \qquad (\forall x \in X,\; q(x) = \bar{q}(\pi(x))) \iff q = \bar{q} \circ \pi.$$

**Unary descent & global uniqueness (`ObsDescent.descend_exists_iff`, `descend_unique`):**

$$\bigl(\exists!\, \bar{q} : X/{\sim_O} \to Y,\; \forall x,\; \bar{q}([x]_O) = q(x)\bigr) \iff \underbrace{\bigl(\forall x, y \in X,\; x \sim_O y \implies q(x) = q(y)\bigr)}_{\operatorname{ClassConstant}(O, q)}.$$

```text
Input x ────── π (send to class) ──────► Class [x]_O = π(x)
   │                                           │
   │ q(x) (ask input)                          │ q̄([x]_O) (ask class)
   └──────────────►  Answer in Y  ◄────────────┘
       (∀ x, q(x) = q̄(π(x)))  ⟺  q = q̄ ∘ π
```

```python
view = {"A": "red", "B": "red", "C": "blue"}

def recover_on_classes(q):
    factor = {}
    for card, label in view.items():
        ans = q(card)
        if label in factor and factor[label] != ans:
            return None
        factor[label] = ans
    return factor

assert recover_on_classes(lambda x: view[x] == "red") == {"red": True, "blue": False}
assert recover_on_classes(lambda x: x == "A") is None
```

Pinned source: [`ObsDescent.lean#L81-L146`](https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/lean4/Derivation/ObsDescent.lean#L81-L146); [Compiled bridge](https://github.com/dbccpage/omega_codex/blob/e1ac7ec990a62ed953c1c547dc8fd2e7405623cc/lean4/OmegaCodexEschaton/ObsDescentBridge.lean#L24-L36). `descends_iff` uses the observer setoid directly. `factor_unique` covers every class because each has a representative. An unused report value would leave a free answer.

---

## 4. Obstruction: When is a merged class a problem?

### Plain English

Grouping $A$ and $B$ into the same Red Class is harmless if our task only ever asks about color.

In `DiffInterface.Stage`, a stage supplies four separate pieces of data:
- `live : X → Prop` — a unary predicate on **individual inputs**;
- `retained : X → X → Prop` — a binary predicate designating **which pairs $(x, y)$ are tracked** (supplied separately from `live`);
- `guarded : X → X → Prop` — a binary predicate designating **which pairs $(x, y)$ are required to stay separated**;
- `obs : DiffObs X R` — the current observer.

A pair $(x, y)$ is an **Active Obstruction** when three pair-level conditions hold simultaneously:
1. **`retained x y`:** the pair $(x, y)$ is designated as retained;
2. **`ZeroRel obs x y`:** the current observer identifies $x$ and $y$ ($x \sim_O y$);
3. **`guarded x y`:** separating $(x, y)$ is protected by the guard.

Neither `live` nor $x \neq y$ appears inside `ActiveObstruction` (off-diagonalness is supplied separately when constructing a `ClosureStep` demand).

### Exact mathematics and example — Stage Terms & Active Obstruction (ActiveObstruction)

```lean
structure Stage (X R : Type) where
  live     : X → Prop          -- unary predicate on single inputs
  retained : X → X → Prop      -- binary predicate on pairs (separate from `live`)
  guarded  : X → X → Prop      -- binary predicate on pairs requiring separation
  obs      : DiffObs X R
```

$$\operatorname{ActiveObstruction}(S, x, y) :\iff S.\operatorname{retained}(x, y) \land \operatorname{ZeroRel}(S.\operatorname{obs}, x, y) \land S.\operatorname{guarded}(x, y).$$

```text
Pair (x, y) ──► [1. retained(x, y)?] ──► [2. ZeroRel(obs, x, y)?] ──► [3. guarded(x, y)?] ──► ACTIVE
```

If any one of the three pair conditions is false, `ActiveObstruction` is false (`unretained_not_active`, `distinguished_not_active`, `no_guard_no_obstruction`). Off-diagonalness (`∀ x y, D x y → x ≠ y`) and map saturation enter separately in `ClosureStep`.

Pinned source: [`DiffInterface.lean#L82-L165`](https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/lean4/Derivation/DiffInterface.lean#L82-L165).

---

## 5. Scale Quotient & Our Question Motivated by Penrose

### Plain English

Take pairs of **strictly positive rational numbers** $(a, b) \in \mathbb{Q}_{>0} \times \mathbb{Q}_{>0}$ (because $b > 0$, division by $b$ is always well-defined), and suppose our report records only the **ratio** $v(a, b) = a / b$:

- The pair $(2, 1)$ has ratio $2 / 1 = 2$.
- Rescaling both entries by $k = 3 > 0$ gives $(6, 3)$, which also has ratio $6 / 3 = 2$.

Forming the ratio quotient does **not** destroy the original pairs $(2, 1)$ and $(6, 3)$, just as the card report did not destroy the cards. Instead, both pairs belong to the same positive-rescaling class $[(2, 1)]_v = [(6, 3)]_v$:
- Given **only** the ratio class, we **can** answer *"Is $a = 2b$?"* (`True` on every pair in the class).
- Given **only** the ratio class, we **cannot** answer *"Is the first entry equal to $2$?"* (`True` on $(2, 1)$, `False` on $(6, 3)$).

> *You may omit which representative was given,*  
> *provided every question you keep*  
> *agrees across its class.*

### Exact mathematics and example — Positive Rational Ratio Quotient & Continuation Question

Set carrier $P = \mathbb{Q}_{>0} \times \mathbb{Q}_{>0}$ (nonzero denominators supplied by $b > 0$) and ratio report:

$$v : P \to \mathbb{Q}_{>0}, \qquad v(a, b) = \frac{a}{b}, \qquad (a, b) \sim_v (a', b') \iff \exists k \in \mathbb{Q}_{>0},\; (a', b') = (k a, k b).$$

```python
from fractions import Fraction

def ratio_report(a: Fraction, b: Fraction) -> Fraction:
    if a <= 0 or b <= 0:
        raise ValueError("Domain is Q_{>0} x Q_{>0} (strictly positive rationals).")
    return a / b

p1 = (Fraction(2), Fraction(1))
p2 = (Fraction(6), Fraction(3))  # (k * a, k * b) with k = 3 > 0
assert ratio_report(*p1) == ratio_report(*p2) == Fraction(2)
assert (p1[0] == 2 * p1[1]) and (p2[0] == 2 * p2[1])           # ratio question descends
assert (p1[0] == 2) != (p2[0] == 2)                            # raw-scale question blocked
```

```text
(2, 1) ──┐
         ├── π (positive-scale quotient on Q_{>0} × Q_{>0}) ──► Class [a/b = 2]
(6, 3) ──┘
```

**Our mathematical question motivated by Penrose's CCC papers** *(our question, not an attributed theorem or proved physical bridge; the repository copies under `_ow/penrose/` are no longer in the tree)*:
> *Once a proposed boundary description retains only scale-free classes, which specified continuation questions and update maps satisfy $(\forall x,\; q(x) = \bar{q}(\pi(x)))$, and which require an explicit scale datum?*
