"""Single-source generator and verifier for the Projection, Quotient, Obstruction, and Descent handout.

Maintains one canonical structured lesson source and generates:
  1. projection_quotient_descent.md   — Valid GitHub-Flavored Markdown (sequential sections:
                                        "Plain English" + "Exact mathematics and example",
                                        with zero multiline code blocks inside pipe tables).
  2. projection_quotient_descent.html — Print-styled two-column visual companion.
  3. projection_quotient_descent.pdf  — Typeset PDF printed from the HTML companion via headless Edge
                                        (when --render-pdf is passed or msedge/chromium is available),
                                        recorded alongside verification/handout_receipt.json.

Check scope (`--check`):
    Verifies Markdown/HTML sync against this generator, embedded Python examples,
    PDF header/EOF & page-tree validity, expected page count (3), zero local `file://`
    or `LINK_LAUNCH` links, and exact SHA-256 bindings in `verification/handout_receipt.json`.
    Visual layout inspection (typography, wrapping, math glyphs) remains a separate check.

Usage:
    python education/4_genesis_primitives/omega_codex_eschaton/generate_handout.py --render-pdf
    python education/4_genesis_primitives/omega_codex_eschaton/generate_handout.py --check
"""

from __future__ import annotations

import argparse
import hashlib
import html
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path

HERE = Path(__file__).resolve().parent
MD_PATH = HERE / "projection_quotient_descent.md"
HTML_PATH = HERE / "projection_quotient_descent.html"
PDF_PATH = HERE / "projection_quotient_descent.pdf"
RECEIPT_PATH = HERE / "verification" / "handout_receipt.json"
EXPECTED_PDF_PAGES = 3
PENROSE_CORPUS_URL = "https://github.com/dbccpage/omega_codex/blob/main/_ow/penrose/README.md"


@dataclass(frozen=True)
class HandoutSection:
    number: int
    title_plain: str
    title_math: str
    plain_md: str
    plain_html: str
    math_md: str
    math_html: str


TITLE = "Projection, Quotient, Obstruction, and Descent"
SUBTITLE_MD = (
    "Single-source companion lesson paired with `DiffInterface.lean` and `ObsDescent.lean` "
    "(pinned `dbccpage/19L57G1` @ `f7bc4af97ed616c9f03c791dc038ae65146bd9ff`). "
    "Markdown uses sequential sections for clean GitHub rendering; the synchronized HTML and PDF "
    "editions lay the same content out side by side in two columns."
)
SUBTITLE_HTML = (
    "Left Column: Plain English Intuition &nbsp;&middot;&nbsp; "
    "Right Column: Exact Mathematics, Executable Code &amp; Pinned Lean 4 Pointers"
)

SECTIONS: tuple[HandoutSection, ...] = (
    HandoutSection(
        number=1,
        title_plain="Projection: What does the report omit?",
        title_math="Relational Projection & Report Function v",
        plain_md="""\
Imagine three cards resting face-down on a table: **A** is red, **B** is red, and **C** is blue.

Close your eyes and ask a helper to read out only the **colors**: *"red, red, blue."*

- The cards **A**, **B**, and **C** remain untouched on the table—the report **omits** card identity rather than destroying the cards.
- Likewise, running `SELECT report FROM cards;` leaves the original `cards` table intact while returning an unordered multiset of color values (`red, red, blue`, keeping duplicates).
- However, a listener who receives **only** the color `"red"` has not been given enough information to tell whether the helper looked at card **A** or card **B**.""",
        plain_html="""\
<p>Imagine three cards resting on a table: <strong>A</strong> is red, <strong>B</strong> is red, and <strong>C</strong> is blue.</p>
<p>Close your eyes and ask a helper to read out only the <strong>colors</strong>: <em>&ldquo;red, red, blue.&rdquo;</em></p>
<ul>
  <li>The cards <strong>A</strong>, <strong>B</strong>, and <strong>C</strong> remain untouched on the table&mdash;the report <strong>omits</strong> card identity; it does not destroy the source cards.</li>
  <li>Likewise, running <code>SELECT report FROM cards;</code> leaves the <code>cards</code> table intact and returns an unordered multiset of colors (retaining duplicates, unlike a quotient set).</li>
  <li>A downstream listener given <strong>only</strong> the color <code>"red"</code> cannot tell whether the helper inspected card <strong>A</strong> or card <strong>B</strong>.</li>
</ul>""",
        math_md="""\
Supply input carrier $X = \\{A, B, C\\}$, report codomain $V = \\{\\mathrm{red}, \\mathrm{blue}\\}$, and report map $v : X \\to V$:

$$v(A) = \\mathrm{red}, \\qquad v(B) = \\mathrm{red}, \\qquad v(C) = \\mathrm{blue}.$$

```sql
SELECT report FROM cards;
-- Returns multiset: red, red, blue (order unspecified; source table `cards` is unchanged)
```

```text
[Card A] ──┐
           ├── v(x) (report color; omits card letter) ──► "red"
[Card B] ──┘
[Card C] ───── v(x) (report color; omits card letter) ──► "blue"
```""",
        math_html="""\
<p>Carrier <i>X</i> = {<i>A</i>, <i>B</i>, <i>C</i>}, report type <i>V</i> = {red, blue}, report map <i>v</i> : <i>X</i> &rarr; <i>V</i>:</p>
<table class="mini-table">
  <tr><th>card (<i>X</i>)</th><th>report <i>v</i>(<i>x</i>) (&isin; <i>V</i>)</th></tr>
  <tr><td>A</td><td>red</td></tr>
  <tr><td>B</td><td>red</td></tr>
  <tr><td>C</td><td>blue</td></tr>
</table>
<pre>SELECT report FROM cards;
-- multiset: red, red, blue (order unspecified; `cards` table unchanged)</pre>
<pre class="diagram">[Card A] ──┐
           ├── v(x) (omits card letter) ──► "red"
[Card B] ──┘
[Card C] ───── v(x) (omits card letter) ──► "blue"</pre>""",
    ),
    HandoutSection(
        number=2,
        title_plain="Difference need not mean subtraction",
        title_math="Typed Observer Interface (DiffObs)",
        plain_md="""\
In arithmetic, "difference" often means subtracting numbers ($5 - 3 = 2$). In `DiffInterface`, comparing two inputs $x$ and $y$ means producing a typed comparison result $\\delta(x, y) : R$, paired with a condition $\\operatorname{Zero} : R \\to \\mathrm{Prop}$ specifying **which results count as zero difference**.

- **Condition vs. algorithm:** In the general Lean interface, `Zero : R → Prop` states a logical condition; it supplies **no** general decision procedure (`Decidable`). In our finite three-card color example, equality of the color strings `"red"` and `"blue"` is decidable, so Python can compute `u == w` directly.
- **Different raw results can both satisfy `Zero`:** Under `kernelObs v`, comparing **A** and **B** yields `("red", "red")` while comparing **C** and **C** yields `("blue", "blue")`. Those two comparison pairs are unequal in $R$, yet both satisfy `Zero`.
- **Supplied equivalence laws:** Arbitrary $\\delta$ and $\\operatorname{Zero}$ need not behave like agreement. An observer `DiffObs X R` must supply proofs of three laws for $x \\sim y :\\iff \\operatorname{Zero}(\\delta(x, y))$:
  1. **Reflexivity:** Every input agrees with itself ($x \\sim x$).
  2. **Symmetry:** If $x$ agrees with $y$, then $y$ agrees with $x$ ($x \\sim y \\Rightarrow y \\sim x$).
  3. **Transitivity:** If $x \\sim y$ and $y \\sim z$, then $x \\sim z$.""",
        plain_html="""\
<p>In arithmetic, &ldquo;difference&rdquo; means subtraction (5 &minus; 3 = 2). In <code>DiffInterface</code>, comparing <i>x</i> and <i>y</i> produces a comparison value <i>&delta;</i>(<i>x</i>, <i>y</i>) : <i>R</i>, paired with a proposition <code>Zero : R &rarr; Prop</code> specifying <strong>which results count as zero difference</strong>.</p>
<ul>
  <li><strong>Condition vs. decision procedure:</strong> <code>Zero : R &rarr; Prop</code> states a condition; the general interface supplies no <code>Decidable</code> algorithm. In our finite color model, equality of <code>"red"</code> and <code>"blue"</code> is decidable, so Python tests it directly.</li>
  <li><strong>Distinct zero-results:</strong> Comparing <strong>A, B</strong> gives <code>("red", "red")</code>; comparing <strong>C, C</strong> gives <code>("blue", "blue")</code>. The raw results differ, yet both satisfy <code>Zero</code>.</li>
</ul>
<p>To form a lawful observer (<code>DiffObs</code>), agreement <i>x</i> &sim; <i>y</i> must come with proofs of <strong>Reflexivity</strong> (<i>x</i> &sim; <i>x</i>), <strong>Symmetry</strong> (<i>x</i> &sim; <i>y</i> &rArr; <i>y</i> &sim; <i>x</i>), and <strong>Transitivity</strong> (<i>x</i> &sim; <i>y</i> &and; <i>y</i> &sim; <i>z</i> &rArr; <i>x</i> &sim; <i>z</i>).</p>""",
        math_md="""\
```lean
structure DiffObs (X R : Type) where
  delta : X → X → R
  Zero  : R → Prop   -- condition only; no general Decidable instance assumed
  zero_refl  : ∀ x, Zero (delta x x)
  zero_symm  : ∀ {x y}, Zero (delta x y) → Zero (delta y x)
  zero_trans : ∀ {x y z}, Zero (delta x y) → Zero (delta y z) → Zero (delta x z)
```

$$x \\sim_O y \\iff \\operatorname{ZeroRel}(O, x, y) :\\iff O.\\operatorname{Zero}(O.\\delta(x, y)).$$

For `kernelObs v` ($R = V \\times V$):

$$\\delta(x, y) = (v(x), v(y)), \\qquad \\operatorname{Zero}(u, w) :\\iff u = w,$$

$$\\delta(A, B) = (\\mathrm{red}, \\mathrm{red}) \\neq (\\mathrm{blue}, \\mathrm{blue}) = \\delta(C, C), \\quad \\text{with } \\operatorname{Zero}(\\delta(A, B)) \\land \\operatorname{Zero}(\\delta(C, C)).$$

Pinned source: [`DiffInterface.lean#L28-L80`](https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/lean4/Derivation/DiffInterface.lean#L28-L80).""",
        math_html="""\
<pre>delta : X &rarr; X &rarr; R   -- comparison result
Zero  : R &rarr; Prop    -- condition (no Decidable instance assumed)</pre>
<div class="math-display"><i>x</i> &sim;<sub><i>O</i></sub> <i>y</i> &nbsp;&hArr;&nbsp; ZeroRel(<i>O</i>, <i>x</i>, <i>y</i>) &nbsp;:=&nbsp; <i>O</i>.Zero(<i>O</i>.<i>&delta;</i>(<i>x</i>, <i>y</i>))</div>
<p>For <code>kernelObs v</code> (with <i>R</i> = <i>V</i> &times; <i>V</i>):</p>
<div class="math-display"><i>&delta;</i>(<i>x</i>, <i>y</i>) = (<i>v</i>(<i>x</i>), <i>v</i>(<i>y</i>)), &emsp; Zero(<i>u</i>, <i>w</i>) &hArr; <i>u</i> = <i>w</i></div>
<div class="math-display"><i>&delta;</i>(<i>A</i>, <i>B</i>) = (red, red) &ne; (blue, blue) = <i>&delta;</i>(<i>C</i>, <i>C</i>)</div>
<table class="mini-table">
  <tr><th>Supplied Proof Field</th><th>Obligation</th></tr>
  <tr><td><code>zero_refl</code></td><td>&forall; <i>x</i>, <i>x</i> &sim; <i>x</i></td></tr>
  <tr><td><code>zero_symm</code></td><td>&forall; <i>x</i>, <i>y</i>, <i>x</i> &sim; <i>y</i> &rArr; <i>y</i> &sim; <i>x</i></td></tr>
  <tr><td><code>zero_trans</code></td><td>&forall; <i>x</i>, <i>y</i>, <i>z</i>, <i>x</i> &sim; <i>y</i> &and; <i>y</i> &sim; <i>z</i> &rArr; <i>x</i> &sim; <i>z</i></td></tr>
</table>
<p><code>zeroRel_equivalence</code> bundles these three fields. <a href="https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/lean4/Derivation/DiffInterface.lean#L28-L80">[Lean: DiffInterface.lean#L28-L80]</a></p>""",
    ),
    HandoutSection(
        number=3,
        title_plain="Quotient & Descent: When can a pile answer a question?",
        title_math="Quotient Classes & Exact Descent Criterion (descend_exists_iff)",
        plain_md="""\
Once the three equivalence laws hold, we group agreeing inputs into **agreement classes** (piles), forming the quotient $X / {\\sim_O}$ without deleting $X$:

- **Red Class:** $\\{A, B\\}$, so $[A]_O = [B]_O$.
- **Blue Class:** $\\{C\\}$, so $[A]_O \\neq [C]_O$.

Suppose we have a question $q : X \\to Y$. When does there exist a class-level rule $\\bar{q} : X/{\\sim_O} \\to Y$ that gives the exact same answer as $q$ **at every input $x$**?

Let's read each symbol in $(\\forall x,\\; q(x) = \\bar{q}(\\pi(x))) \\iff q = \\bar{q} \\circ \\pi$:

1. **$\\pi$ (quotient projection):** sends each input $x$ to its agreement class $\\pi(x) = [x]_O$.
2. **$\\bar{q}$ ("$q$-bar", the descended map):** reads **only** the class $[x]_O$ and outputs an answer in $Y$.
3. **$\\circ$ (composition, "then"):** $(\\bar{q} \\circ \\pi)(x)$ means $\\bar{q}(\\pi(x))$—first send $x$ to its class, then evaluate $\\bar{q}$.
4. **$\\forall x$ (for every input):** function equality $q = \\bar{q} \\circ \\pi$ requires agreement at **every** $x \\in X$; matching at one sample card is insufficient.

**Exact criterion (`ClassConstant`):** $\\bar{q}$ exists (and is unique on the whole quotient) if and only if whenever $x \\sim_O y$, we have $q(x) = q(y)$.
- *"Is the card red?"* agrees across $\\{A, B\\}$ (`True` on both) $\\implies$ **descends**.
- *"Is the card A?"* disagrees on $A \\sim_O B$ (`True` vs. `False`) $\\implies$ **blocked**.""",
        plain_html="""\
<p>With the three equivalence laws proved, agreeing inputs form <strong>quotient classes</strong> (piles) in <i>X</i> / &sim;<sub><i>O</i></sub> without destroying <i>X</i>: <strong>Red Class</strong> {<i>A</i>, <i>B</i>} ([<i>A</i>] = [<i>B</i>]) and <strong>Blue Class</strong> {<i>C</i>} ([<i>A</i>] &ne; [<i>C</i>]).</p>
<p>For a question <i>q</i> : <i>X</i> &rarr; <i>Y</i>, here is every symbol in <strong>(&forall; <i>x</i>, <i>q</i>(<i>x</i>) = <i>q&#x0304;</i>(<i>&pi;</i>(<i>x</i>))) &hArr; <i>q</i> = <i>q&#x0304;</i> &#8728; <i>&pi;</i></strong>:</p>
<ul>
  <li><strong><i>&pi;</i> (quotient map):</strong> sends each card <i>x</i> to its pile <i>&pi;</i>(<i>x</i>) = [<i>x</i>]<sub><i>O</i></sub>.</li>
  <li><strong><i>q&#x0304;</i> (&ldquo;<i>q</i>-bar&rdquo;):</strong> answers from the <strong>pile alone</strong>, without access to which representative was chosen.</li>
  <li><strong>&#8728; (composition):</strong> (<i>q&#x0304;</i> &#8728; <i>&pi;</i>)(<i>x</i>) := <i>q&#x0304;</i>(<i>&pi;</i>(<i>x</i>)).</li>
  <li><strong>&forall; <i>x</i> (&ldquo;for all&rdquo; quantifier):</strong> equality of functions <i>q</i> = <i>q&#x0304;</i> &#8728; <i>&pi;</i> requires agreement at <strong>every</strong> input <i>x</i> &isin; <i>X</i>, not just at one input.</li>
</ul>
<p>&bull; <em>&ldquo;Is the card red?&rdquo;</em> agrees on {<i>A</i>, <i>B</i>} &rarr; <strong>descends uniquely</strong>.<br>
&bull; <em>&ldquo;Is the card A?&rdquo;</em> gives <code>True</code> on <i>A</i> and <code>False</code> on <i>B</i> &rarr; <strong>blocked</strong>.</p>""",
        math_md="""\
$$[x]_O = [y]_O \\iff x \\sim_O y, \\qquad (\\forall x \\in X,\\; q(x) = \\bar{q}(\\pi(x))) \\iff q = \\bar{q} \\circ \\pi.$$

**Unary descent & global uniqueness (`ObsDescent.descend_exists_iff`, `descend_unique`):**

$$\\bigl(\\exists!\\, \\bar{q} : X/{\\sim_O} \\to Y,\\; \\forall x,\\; \\bar{q}([x]_O) = q(x)\\bigr) \\iff \\underbrace{\\bigl(\\forall x, y \\in X,\\; x \\sim_O y \\implies q(x) = q(y)\\bigr)}_{\\operatorname{ClassConstant}(O, q)}.$$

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

Pinned source: [`ObsDescent.lean#L81-L146`](https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/lean4/Derivation/ObsDescent.lean#L81-L146); [Compiled bridge](https://github.com/dbccpage/omega_codex/blob/e1ac7ec990a62ed953c1c547dc8fd2e7405623cc/lean4/OmegaCodexEschaton/ObsDescentBridge.lean#L24-L36). `descends_iff` uses the observer setoid directly. `factor_unique` covers every class because each has a representative. An unused report value would leave a free answer.""",
        math_html="""\
<div class="math-display">[<i>x</i>]<sub><i>O</i></sub> = [<i>y</i>]<sub><i>O</i></sub> &hArr; <i>x</i> &sim;<sub><i>O</i></sub> <i>y</i>, &emsp; (&forall; <i>x</i> &isin; <i>X</i>, <i>q</i>(<i>x</i>) = <i>q&#x0304;</i>(<i>&pi;</i>(<i>x</i>))) &hArr; <i>q</i> = <i>q&#x0304;</i> &#8728; <i>&pi;</i></div>
<div class="math-box">(&exist;! <i>q&#x0304;</i> : <i>X</i>/&sim;<sub><i>O</i></sub> &rarr; <i>Y</i>, &forall; <i>x</i>, <i>q&#x0304;</i>([<i>x</i>]<sub><i>O</i></sub>) = <i>q</i>(<i>x</i>)) &nbsp;&hArr;&nbsp; (&forall; <i>x</i>, <i>y</i>, <i>x</i> &sim;<sub><i>O</i></sub> <i>y</i> &rArr; <i>q</i>(<i>x</i>) = <i>q</i>(<i>y</i>))</div>
<pre class="diagram">Input x ──── π (send to class) ────► Class [x]_O = π(x)
   │                                        │
   │ q(x) (ask input)                       │ q̄([x]_O) (ask class)
   └─────────────► Answer in Y ◄────────────┘
        (∀ x, q(x) = q̄(π(x)))  ⟺  q = q̄ ∘ π</pre>
<pre>view = {"A": "red", "B": "red", "C": "blue"}

def recover_on_classes(q):
    factor = {}
    for card, label in view.items():
        ans = q(card)
        if label in factor and factor[label] != ans:
            return None
        factor[label] = ans
    return factor

assert recover_on_classes(lambda x: view[x] == "red") == {"red": True, "blue": False}
assert recover_on_classes(lambda x: x == "A") is None</pre>
<p><a href="https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/lean4/Derivation/ObsDescent.lean#L81-L146">[Lean: ObsDescent.lean#L81-L146]</a> &middot; <a href="https://github.com/dbccpage/omega_codex/blob/e1ac7ec990a62ed953c1c547dc8fd2e7405623cc/lean4/OmegaCodexEschaton/ObsDescentBridge.lean#L24-L36">Compiled bridge</a>. <code>descends_iff</code> uses the observer setoid directly. <code>factor_unique</code> covers every class because each has a representative. An unused report value would leave a free answer.</p>""",
    ),
    HandoutSection(
        number=4,
        title_plain="Obstruction: When is a merged class a problem?",
        title_math="Stage Terms & Active Obstruction (ActiveObstruction)",
        plain_md="""\
Grouping $A$ and $B$ into the same Red Class is harmless if our task only ever asks about color.

In `DiffInterface.Stage`, a stage supplies four separate pieces of data:
- `live : X → Prop` — a unary predicate on **individual inputs**;
- `retained : X → X → Prop` — a binary predicate designating **which pairs $(x, y)$ are tracked** (supplied separately from `live`);
- `guarded : X → X → Prop` — a binary predicate designating **which pairs $(x, y)$ are required to stay separated**;
- `obs : DiffObs X R` — the current observer.

A pair $(x, y)$ is an **Active Obstruction** when three pair-level conditions hold simultaneously:
1. **`retained x y`:** the pair $(x, y)$ is designated as retained;
2. **`ZeroRel obs x y`:** the current observer identifies $x$ and $y$ ($x \\sim_O y$);
3. **`guarded x y`:** separating $(x, y)$ is protected by the guard.

Neither `live` nor $x \\neq y$ appears inside `ActiveObstruction` (off-diagonalness is supplied separately when constructing a `ClosureStep` demand).""",
        plain_html="""\
<p>Grouping <i>A</i> and <i>B</i> into the Red Class is harmless if we only ask about color.</p>
<p>A <code>Stage X R</code> supplies four separate fields: unary <code>live : X &rarr; Prop</code> on individual inputs, binary <code>retained : X &rarr; X &rarr; Prop</code> designating <strong>pairs</strong> (separate from <code>live</code>), binary <code>guarded : X &rarr; X &rarr; Prop</code> marking protected separations, and <code>obs : DiffObs X R</code>.</p>
<p>A pair (<i>x</i>, <i>y</i>) forms an <strong>Active Obstruction</strong> when three pair predicates hold together:</p>
<ol>
  <li><strong><code>retained x y</code>:</strong> the pair (<i>x</i>, <i>y</i>) is designated as retained (pair relation, distinct from unary <code>live</code>).</li>
  <li><strong><code>ZeroRel obs x y</code>:</strong> the current observer merges <i>x</i> and <i>y</i> (<i>x</i> &sim;<sub><i>O</i></sub> <i>y</i>).</li>
  <li><strong><code>guarded x y</code>:</strong> the guard requires separating the pair (<i>x</i>, <i>y</i>).</li>
</ol>
<p>Neither <code>live</code> nor <i>x</i> &ne; <i>y</i> is part of <code>ActiveObstruction</code>.</p>""",
        math_md="""\
```lean
structure Stage (X R : Type) where
  live     : X → Prop          -- unary predicate on single inputs
  retained : X → X → Prop      -- binary predicate on pairs (separate from `live`)
  guarded  : X → X → Prop      -- binary predicate on pairs requiring separation
  obs      : DiffObs X R
```

$$\\operatorname{ActiveObstruction}(S, x, y) :\\iff S.\\operatorname{retained}(x, y) \\land \\operatorname{ZeroRel}(S.\\operatorname{obs}, x, y) \\land S.\\operatorname{guarded}(x, y).$$

```text
Pair (x, y) ──► [1. retained(x, y)?] ──► [2. ZeroRel(obs, x, y)?] ──► [3. guarded(x, y)?] ──► ACTIVE
```

If any one of the three pair conditions is false, `ActiveObstruction` is false (`unretained_not_active`, `distinguished_not_active`, `no_guard_no_obstruction`). Off-diagonalness (`∀ x y, D x y → x ≠ y`) and map saturation enter separately in `ClosureStep`.

Pinned source: [`DiffInterface.lean#L82-L165`](https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/lean4/Derivation/DiffInterface.lean#L82-L165).""",
        math_html="""\
<pre>structure Stage (X R : Type) where
  live     : X &rarr; Prop       -- unary (individual inputs)
  retained : X &rarr; X &rarr; Prop   -- binary (pairs; separate from live)
  guarded  : X &rarr; X &rarr; Prop   -- binary (protected pairs)
  obs      : DiffObs X R</pre>
<div class="math-box">ActiveObstruction(<i>S</i>, <i>x</i>, <i>y</i>) := <i>S</i>.retained(<i>x</i>, <i>y</i>) &and; ZeroRel(<i>S</i>.obs, <i>x</i>, <i>y</i>) &and; <i>S</i>.guarded(<i>x</i>, <i>y</i>)</div>
<pre class="diagram">(x,y) ─► [1. retained?] ─► [2. ZeroRel?] ─► [3. guarded?] ─► ACTIVE</pre>
<p>Dropping any of the three gates clears the obstruction (<code>unretained_not_active</code>, <code>distinguished_not_active</code>, <code>no_guard_no_obstruction</code>). Off-diagonalness (<i>x</i> &ne; <i>y</i>) is supplied separately on <code>ClosureStep.D</code>. <a href="https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/lean4/Derivation/DiffInterface.lean#L82-L165">[Lean: DiffInterface.lean#L82-L165]</a></p>""",
    ),
    HandoutSection(
        number=5,
        title_plain="Scale Quotient & Our Question Motivated by Penrose",
        title_math="Positive Rational Ratio Quotient & Continuation Question",
        plain_md="""\
Take pairs of **strictly positive rational numbers** $(a, b) \\in \\mathbb{Q}_{>0} \\times \\mathbb{Q}_{>0}$ (because $b > 0$, division by $b$ is always well-defined), and suppose our report records only the **ratio** $v(a, b) = a / b$:

- The pair $(2, 1)$ has ratio $2 / 1 = 2$.
- Rescaling both entries by $k = 3 > 0$ gives $(6, 3)$, which also has ratio $6 / 3 = 2$.

Forming the ratio quotient does **not** destroy the original pairs $(2, 1)$ and $(6, 3)$, just as the card report did not destroy the cards. Instead, both pairs belong to the same positive-rescaling class $[(2, 1)]_v = [(6, 3)]_v$:
- Given **only** the ratio class, we **can** answer *"Is $a = 2b$?"* (`True` on every pair in the class).
- Given **only** the ratio class, we **cannot** answer *"Is the first entry equal to $2$?"* (`True` on $(2, 1)$, `False` on $(6, 3)$).

> *You may omit which representative was given,*  
> *provided every question you keep*  
> *agrees across its class.*""",
        plain_html="""\
<p>Take pairs of <strong>strictly positive rationals</strong> (<i>a</i>, <i>b</i>) &isin; &#8474;<sub>&gt;0</sub> &times; &#8474;<sub>&gt;0</sub> (so <i>b</i> &gt; 0 is nonzero), and let the report record only the <strong>ratio</strong> <i>v</i>(<i>a</i>, <i>b</i>) = <i>a</i> / <i>b</i>:</p>
<ul>
  <li>(2, 1) gives 2 / 1 = 2; rescaling both entries by <i>k</i> = 3 &gt; 0 gives (6, 3) with 6 / 3 = 2.</li>
  <li>Forming the quotient does not destroy (2, 1) or (6, 3), but from their shared ratio class alone:
    <br>&bull; <em>&ldquo;Is <i>a</i> = 2<i>b</i>?&rdquo;</em> <strong>descends</strong> (<code>True</code> on the entire class).
    <br>&bull; <em>&ldquo;Is <i>a</i> = 2?&rdquo;</em> is <strong>blocked</strong> (<code>True</code> at (2, 1), <code>False</code> at (6, 3)).</li>
</ul>
<blockquote>
  You may omit which representative was given,<br>
  provided every question you keep<br>
  agrees across its class.
</blockquote>""",
        math_md="""\
Set carrier $P = \\mathbb{Q}_{>0} \\times \\mathbb{Q}_{>0}$ (nonzero denominators supplied by $b > 0$) and ratio report:

$$v : P \\to \\mathbb{Q}_{>0}, \\qquad v(a, b) = \\frac{a}{b}, \\qquad (a, b) \\sim_v (a', b') \\iff \\exists k \\in \\mathbb{Q}_{>0},\\; (a', b') = (k a, k b).$$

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

**Our mathematical question motivated by [Penrose's CCC corpus](../../../_ow/penrose/README.md)** *(our question, not an attributed theorem or proved physical bridge)*:
> *Once a proposed boundary description retains only scale-free classes, which specified continuation questions and update maps satisfy $(\\forall x,\\; q(x) = \\bar{q}(\\pi(x)))$, and which require an explicit scale datum?*""",
        math_html="""\
<p>Domain <i>P</i> = &#8474;<sub>&gt;0</sub> &times; &#8474;<sub>&gt;0</sub> (strictly positive rationals, so <i>b</i> &ne; 0) and ratio report <i>v</i> : <i>P</i> &rarr; &#8474;<sub>&gt;0</sub>:</p>
<div class="math-display"><i>v</i>(<i>a</i>, <i>b</i>) = <i>a</i> / <i>b</i>, &emsp; (<i>a</i>, <i>b</i>) &sim;<sub><i>v</i></sub> (<i>a&prime;</i>, <i>b&prime;</i>) &hArr; &exist; <i>k</i> &isin; &#8474;<sub>&gt;0</sub>, (<i>a&prime;</i>, <i>b&prime;</i>) = (<i>k a</i>, <i>k b</i>)</div>
<pre>from fractions import Fraction

def ratio_report(a: Fraction, b: Fraction) -> Fraction:
    if a &lt;= 0 or b &lt;= 0:
        raise ValueError("Domain is Q_{&gt;0} x Q_{&gt;0}.")
    return a / b

p1, p2 = (Fraction(2), Fraction(1)), (Fraction(6), Fraction(3))
assert ratio_report(*p1) == ratio_report(*p2) == Fraction(2)
assert (p1[0] == 2 * p1[1]) and (p2[0] == 2 * p2[1])
assert (p1[0] == 2) != (p2[0] == 2)</pre>
<pre class="diagram">(2, 1) ──┐
         ├── π (ratio a/b on Q_{&gt;0} &times; Q_{&gt;0}) ──► Class [a/b = 2]
(6, 3) ──┘</pre>
<p><strong>Our question motivated by <a href="https://github.com/dbccpage/omega_codex/blob/main/_ow/penrose/README.md">[Penrose&rsquo;s CCC corpus]</a></strong> <em>(our question, not a proved physical bridge)</em>:<br>
<em>Which specified continuation questions satisfy (&forall; <i>x</i>, <i>q</i>(<i>x</i>) = <i>q&#x0304;</i>(<i>&pi;</i>(<i>x</i>))) on the retained classes, and which require additional scale data?</em></p>""",
    ),
)


def render_markdown() -> str:
    lines: list[str] = [
        f"# {TITLE}",
        "",
        "> **AuthorityEffect:** None.  ",
        f"> **Provenance:** {SUBTITLE_MD}  ",
        "> **Regeneration:** `python education/4_genesis_primitives/omega_codex_eschaton/generate_handout.py --render-pdf`",
        "",
    ]
    for sec in SECTIONS:
        lines.extend(
            [
                "---",
                "",
                f"## {sec.number}. {sec.title_plain}",
                "",
                "### Plain English",
                "",
                sec.plain_md.strip(),
                "",
                f"### Exact mathematics and example — {sec.title_math}",
                "",
                sec.math_md.strip(),
                "",
            ]
        )
    return "\n".join(lines).rstrip() + "\n"


def render_html() -> str:
    rows: list[str] = []
    for sec in SECTIONS:
        rows.append(
            f"""    <tr>
      <td class="left-cell">
        <div class="sec-title">{sec.number}. {html.escape(sec.title_plain)}</div>
        {sec.plain_html}
      </td>
      <td class="right-cell">
        <div class="sec-title">{sec.number}. {html.escape(sec.title_math)}</div>
        {sec.math_html}
      </td>
    </tr>"""
        )
    rows_html = "\n\n".join(rows)
    return f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="UTF-8">
<title>{html.escape(TITLE)} — Two-Column Visual Guide</title>
<style>
  @page {{
    size: letter;
    margin: 0.38in;
  }}
  body {{
    font-family: "Georgia", "Cambria", "Times New Roman", serif;
    font-size: 9.2pt;
    line-height: 1.36;
    color: #1a1a1a;
    margin: 0;
  }}
  h1 {{
    font-family: "Segoe UI", "Helvetica Neue", Arial, sans-serif;
    font-size: 14.5pt;
    font-weight: 700;
    color: #0f172a;
    margin: 0 0 2px 0;
  }}
  .subtitle {{
    font-family: "Segoe UI", "Helvetica Neue", Arial, sans-serif;
    font-size: 8.8pt;
    color: #475569;
    border-bottom: 2px solid #0f172a;
    padding-bottom: 4px;
    margin-bottom: 7px;
  }}
  table.two-col {{
    width: 100%;
    border-collapse: collapse;
    table-layout: fixed;
  }}
  table.two-col tr {{
    break-inside: avoid;
    page-break-inside: avoid;
  }}
  table.two-col th.col-header-left {{
    width: 47%;
    background-color: #fef3c7;
    color: #78350f;
    font-family: "Segoe UI", Arial, sans-serif;
    font-size: 9.2pt;
    font-weight: 700;
    padding: 4px 8px;
    border: 1px solid #cbd5e1;
    text-align: left;
  }}
  table.two-col th.col-header-right {{
    width: 53%;
    background-color: #e0f2fe;
    color: #0c4a6e;
    font-family: "Segoe UI", Arial, sans-serif;
    font-size: 9.2pt;
    font-weight: 700;
    padding: 4px 8px;
    border: 1px solid #cbd5e1;
    text-align: left;
  }}
  table.two-col td.left-cell {{
    width: 47%;
    vertical-align: top;
    padding: 7px 9px;
    border: 1px solid #cbd5e1;
    background-color: #fffdf7;
    overflow-wrap: break-word;
  }}
  table.two-col td.right-cell {{
    width: 53%;
    vertical-align: top;
    padding: 7px 9px;
    border: 1px solid #cbd5e1;
    background-color: #f8fafc;
    overflow-wrap: break-word;
  }}
  .sec-title {{
    font-family: "Segoe UI", "Helvetica Neue", Arial, sans-serif;
    font-size: 10pt;
    font-weight: 700;
    color: #0f172a;
    margin-top: 0;
    margin-bottom: 4px;
  }}
  p {{
    margin: 3.5px 0;
  }}
  ul, ol {{
    margin: 3.5px 0 3.5px 15px;
    padding: 0;
  }}
  li {{
    margin-bottom: 2.5px;
  }}
  code {{
    font-family: "Consolas", "Courier New", monospace;
    font-size: 8.1pt;
    background-color: #e2e8f0;
    padding: 0.5px 3px;
  }}
  pre {{
    font-family: "Consolas", "Courier New", monospace;
    font-size: 7.4pt;
    line-height: 1.28;
    background-color: #ffffff;
    border: 1px solid #cbd5e1;
    padding: 4px 6px;
    margin: 4px 0;
    white-space: pre-wrap;
    word-break: break-word;
  }}
  pre.diagram {{
    background-color: #eff6ff;
    border: 1px solid #93c5fd;
    color: #1e3a8a;
    font-weight: 600;
    font-size: 7.2pt;
  }}
  .math-display {{
    text-align: center;
    margin: 5px 0;
    font-size: 9.4pt;
    font-family: "Cambria Math", "STIX Two Math", "Times New Roman", serif;
  }}
  .math-box {{
    border: 1.4px solid #0f172a;
    background-color: #ffffff;
    padding: 3.5px 5px;
    text-align: center;
    font-family: "Cambria Math", "STIX Two Math", "Times New Roman", serif;
    font-size: 9.2pt;
    margin: 4px 0;
  }}
  table.mini-table {{
    border-collapse: collapse;
    margin: 4px 0;
    font-size: 8.3pt;
  }}
  table.mini-table th, table.mini-table td {{
    border: 1px solid #94a3b8;
    padding: 2px 7px;
    background-color: #ffffff;
  }}
  table.mini-table th {{
    background-color: #e2e8f0;
    font-family: "Segoe UI", Arial, sans-serif;
  }}
  blockquote {{
    margin: 4px 0;
    padding: 4px 7px;
    border-left: 3px solid #b45309;
    background-color: #fef3c7;
    color: #78350f;
    font-style: italic;
  }}
  a {{
    color: #1d4ed8;
    text-decoration: none;
    font-size: 8.2pt;
  }}
</style>
</head>
<body>

<h1>{html.escape(TITLE)}</h1>
<div class="subtitle">{SUBTITLE_HTML}</div>

<table class="two-col">
  <thead>
    <tr>
      <th class="col-header-left">LEFT: Plain English Intuition</th>
      <th class="col-header-right">RIGHT: Exact Mathematics, Code &amp; Pinned Lean 4</th>
    </tr>
  </thead>
  <tbody>
{rows_html}
  </tbody>
</table>

</body>
</html>
"""


def find_browser() -> Path | None:
    candidates: list[Path] = []
    for cmd in ("msedge", "microsoft-edge", "chromium", "google-chrome", "chrome"):
        found = shutil.which(cmd)
        if found:
            candidates.append(Path(found))
    if os.name == "nt":
        candidates.extend(
            [
                Path(r"C:\Program Files (x86)\Microsoft\Edge\Application\msedge.exe"),
                Path(r"C:\Program Files\Microsoft\Edge\Application\msedge.exe"),
                Path(r"C:\Program Files\Google\Chrome\Application\chrome.exe"),
            ]
        )
    for c in candidates:
        if c.is_file():
            return c
    return None


def render_pdf_from_html(html_path: Path, pdf_path: Path) -> None:
    file_uri = html_path.resolve().as_uri()
    try:
        from playwright.sync_api import sync_playwright  # type: ignore[import-not-found]

        with sync_playwright() as pw:
            try:
                browser = pw.chromium.launch(channel="msedge", headless=True)
            except Exception:
                browser = pw.chromium.launch(headless=True)
            try:
                page = browser.new_page()
                page.goto(file_uri, wait_until="load")
                page.pdf(
                    path=str(pdf_path.resolve()),
                    format="Letter",
                    print_background=True,
                    margin={"top": "0.38in", "right": "0.38in", "bottom": "0.38in", "left": "0.38in"},
                )
            finally:
                browser.close()
        if pdf_path.is_file() and pdf_path.stat().st_size > 0:
            return
    except ImportError:
        pass

    browser_bin = find_browser()
    if browser_bin is None:
        raise FileNotFoundError("Neither Playwright nor a Chromium/Edge executable was found to render PDF.")
    if pdf_path.exists():
        pdf_path.unlink()
    with tempfile.TemporaryDirectory(prefix="handout_pdf_profile_") as profile_dir:
        cmd = [
            str(browser_bin),
            f"--user-data-dir={profile_dir}",
            "--headless",
            "--disable-gpu",
            "--no-first-run",
            "--no-default-browser-check",
            "--no-pdf-header-footer",
            f"--print-to-pdf={pdf_path.resolve()}",
            file_uri,
        ]
        proc = subprocess.run(
            cmd,
            stdin=subprocess.DEVNULL,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            timeout=30,
            check=False,
        )
    if proc.returncode != 0 or not pdf_path.is_file() or pdf_path.stat().st_size == 0:
        raise RuntimeError(f"Headless PDF print failed ({proc.returncode}).")


def verify_markdown_structure_and_code(md_text: str) -> None:
    in_fence = False
    fence_lang = ""
    fence_buf: list[str] = []
    python_blocks: list[str] = []
    h2_headings: list[str] = []
    h3_headings: list[str] = []

    for lineno, line in enumerate(md_text.splitlines(), start=1):
        stripped = line.strip()
        if not in_fence and stripped.startswith("|"):
            if "```" in line:
                raise AssertionError(f"Line {lineno}: fenced code marker inside Markdown pipe table cell.")
        if stripped.startswith("```"):
            if not in_fence:
                in_fence = True
                fence_lang = stripped[3:].strip()
                fence_buf = []
            else:
                if fence_lang == "python":
                    python_blocks.append("\n".join(fence_buf))
                in_fence = False
                fence_lang = ""
                fence_buf = []
            continue
        if in_fence:
            fence_buf.append(line)
        else:
            if line.startswith("## "):
                h2_headings.append(line)
            elif line.startswith("### "):
                h3_headings.append(line)
            elif line.startswith("# ") and lineno > 1:
                raise AssertionError(f"Line {lineno}: unexpected top-level H1 heading outside title: {line}")

    if in_fence:
        raise AssertionError("Unclosed fenced code block in projection_quotient_descent.md")
    if len(h2_headings) != 5:
        raise AssertionError(f"Expected 5 H2 lesson headings, found {len(h2_headings)}: {h2_headings}")
    if len(h3_headings) != 10:
        raise AssertionError(f"Expected 10 H3 subsections, found {len(h3_headings)}: {h3_headings}")
    if len(python_blocks) < 2:
        raise AssertionError("Expected at least 2 executable Python blocks in handout Markdown.")

    for idx, code_block in enumerate(python_blocks, start=1):
        ns: dict[str, object] = {}
        exec(compile(code_block, f"<handout_python_block_{idx}>", "exec"), ns, ns)

    # Verify all 5 required mathematical corrections are present
    assert "no general `Decidable`" in md_text or "supplies **no** general decision procedure" in md_text
    assert "retained : X → X → Prop" in md_text and "live     : X → Prop" in md_text
    assert r"(\forall x \in X,\; q(x) = \bar{q}(\pi(x))) \iff q = \bar{q} \circ \pi" in md_text
    assert r"\mathbb{Q}_{>0} \times \mathbb{Q}_{>0}" in md_text
    assert "omits" in md_text and "unchanged" in md_text


def _sha256_lf(path: Path) -> str:
    return hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def _sha256_raw(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _inspect_pdf(pdf_path: Path, expected_pages: int = EXPECTED_PDF_PAGES) -> dict[str, int]:
    """Validate PDF structure, expected page count, and absence of local file links."""
    if not pdf_path.is_file():
        raise FileNotFoundError(f"Missing PDF file: {pdf_path}")
    raw = pdf_path.read_bytes()
    if not raw.startswith(b"%PDF-") or b"%%EOF" not in raw[-1024:]:
        raise AssertionError(
            f"{pdf_path.name} is not a valid PDF document (missing %PDF- header or %%EOF trailer)."
        )
    try:
        import fitz

        uri_count = 0
        with fitz.open(pdf_path) as doc:
            page_count = len(doc)
            if page_count != expected_pages:
                raise AssertionError(
                    f"{pdf_path.name} page count mismatch: expected {expected_pages}, got {page_count}."
                )
            for page in doc:
                for link in page.get_links():
                    file_target = str(link.get("file", "") or "")
                    uri_target = str(link.get("uri", "") or "")
                    if file_target or uri_target.startswith("file:"):
                        raise AssertionError(
                            f"{pdf_path.name} contains non-portable local file link: {link}"
                        )
                    if uri_target:
                        uri_count += 1
        return {"page_count": page_count, "uri_count": uri_count}
    except ImportError:
        pages = len(re.findall(rb"/Type\s*/Page\b", raw))
        if pages != expected_pages:
            raise AssertionError(
                f"{pdf_path.name} page object count mismatch: expected {expected_pages}, got {pages}."
            )
        if b"file:///" in raw:
            raise AssertionError(f"{pdf_path.name} contains non-portable file:/// URI.")
        return {"page_count": pages, "uri_count": 0}


def _build_handout_receipt(
    generator_path: Path,
    md_path: Path,
    html_path: Path,
    pdf_path: Path,
    pdf_info: dict[str, int],
) -> dict[str, object]:
    return {
        "schema": "eschaton_handout_generation_receipt_v1",
        "generator": "education/4_genesis_primitives/omega_codex_eschaton/generate_handout.py",
        "generator_sha256_lf": _sha256_lf(generator_path),
        "markdown": "education/4_genesis_primitives/omega_codex_eschaton/projection_quotient_descent.md",
        "markdown_sha256_lf": _sha256_lf(md_path),
        "html": "education/4_genesis_primitives/omega_codex_eschaton/projection_quotient_descent.html",
        "html_sha256_lf": _sha256_lf(html_path),
        "pdf": "education/4_genesis_primitives/omega_codex_eschaton/projection_quotient_descent.pdf",
        "pdf_sha256": _sha256_raw(pdf_path),
        "pdf_page_count": pdf_info["page_count"],
        "pdf_uri_count": pdf_info["uri_count"],
        "automated_check_scope": (
            "Checks generator/Markdown/HTML sync, generation-receipt SHA-256 bindings "
            "(generator/Markdown/HTML to PDF), PDF header/EOF and page-tree parse validity, "
            "expected 3-page count, and absence of local file links. "
            "Visual layout inspection is separate."
        ),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--check",
        action="store_true",
        help="Verify committed .md/.html/.pdf and generation receipt without rewriting.",
    )
    parser.add_argument(
        "--render-pdf",
        action="store_true",
        help="Regenerate projection_quotient_descent.pdf via headless browser and write receipt.",
    )
    parser.add_argument(
        "--pdf-path",
        default=str(PDF_PATH),
        help="Optional PDF path override (primarily for isolated verification checks).",
    )
    parser.add_argument(
        "--receipt-path",
        default=str(RECEIPT_PATH),
        help="Optional generation receipt path override.",
    )
    args = parser.parse_args(argv)

    pdf_target = Path(args.pdf_path)
    receipt_target = Path(args.receipt_path)
    generator_path = Path(__file__).resolve()

    expected_md = render_markdown()
    expected_html = render_html()
    verify_markdown_structure_and_code(expected_md)

    if args.check:
        actual_md = MD_PATH.read_text(encoding="utf-8")
        actual_html = HTML_PATH.read_text(encoding="utf-8")
        if actual_md != expected_md:
            raise AssertionError("projection_quotient_descent.md is out of sync with generate_handout.py")
        if actual_html != expected_html:
            raise AssertionError("projection_quotient_descent.html is out of sync with generate_handout.py")
        pdf_info = _inspect_pdf(pdf_target)
        if not receipt_target.is_file():
            raise FileNotFoundError(
                f"Missing handout generation receipt {receipt_target}; run with --render-pdf first."
            )
        recorded_receipt = json.loads(receipt_target.read_text(encoding="utf-8"))
        expected_receipt = _build_handout_receipt(generator_path, MD_PATH, HTML_PATH, pdf_target, pdf_info)
        if recorded_receipt != expected_receipt:
            raise AssertionError(
                f"Handout receipt mismatch against {receipt_target}.\n"
                f"Recorded:\n{json.dumps(recorded_receipt, indent=2)}\n"
                f"Expected:\n{json.dumps(expected_receipt, indent=2)}"
            )
        print(
            f"HANDOUT_CHECK=PASS (md_html_sync=ok, receipt_hashes=ok, pdf_parse=ok, "
            f"pages={pdf_info['page_count']}, local_file_links=0; visual_inspection=separate)"
        )
        return 0

    MD_PATH.write_text(expected_md, encoding="utf-8", newline="\n")
    HTML_PATH.write_text(expected_html, encoding="utf-8", newline="\n")
    print(f"Wrote {MD_PATH.name} and {HTML_PATH.name}")

    if args.render_pdf:
        render_pdf_from_html(HTML_PATH, pdf_target)
        pdf_info = _inspect_pdf(pdf_target)
        receipt = _build_handout_receipt(generator_path, MD_PATH, HTML_PATH, pdf_target, pdf_info)
        receipt_target.parent.mkdir(parents=True, exist_ok=True)
        receipt_target.write_text(json.dumps(receipt, indent=2, sort_keys=False) + "\n", encoding="utf-8", newline="\n")
        print(f"Rendered {pdf_target.name} ({pdf_target.stat().st_size} bytes, {pdf_info['page_count']} pages)")
        print(f"Wrote {receipt_target}")

    print("HANDOUT_GENERATE=PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
