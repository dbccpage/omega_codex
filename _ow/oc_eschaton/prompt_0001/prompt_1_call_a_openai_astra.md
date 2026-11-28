Write \(Q_O=X/{\sim_O}\) and \(\pi_O(x)=[x]_O\). `DiffInterface.zeroRel_equivalence` packages the three `DiffObs` law fields into the equivalence used by `obsSetoid`. In `ObsDescent`, `obsQuotient_mk_eq_iff` gives \([x]_O=[y]_O\iff x\sim_O y\), and `obsQuotient_mk_surjective` says every class has a representative. Thus a rule on representatives, if well-defined, determines a unique function on the whole quotient.

**1. A question descends exactly when its answer is independent of the representative.**
\[
\bigl(\exists!\,\bar q:Q_O\to A,\quad \bar q\circ\pi_O=q\bigr)
\iff
\forall x,y,\quad x\sim_O y\ \Longrightarrow\ q(x)=q(y).
\]
The rule is \(\bar q([x]_O)=q(x)\). This is `ObsDescent.ClassConstant`, `descend_exists_iff`, `descend_mk`, and `descend_unique`. The scope matters: for natural-number kernel presentations, `descend_iff_factorsOn_all` relates global descent to `Compression.FactorsOn` on **every** represented list, not just one test domain.

**2. A transition descends exactly when its output *class* is independent of the representative.**
\[
\bigl(\exists!\,\bar T:Q_O\to Q_O,\quad \bar T\circ\pi_O=\pi_O\circ T\bigr)
\iff
\forall x,y,\quad x\sim_O y\ \Longrightarrow\ Tx\sim_O Ty.
\]
Apply (1) to \(\pi_O\circ T\), not to the \(X\)-valued function \(T\): the forced rule is \(\bar T([x]_O)=[Tx]_O\), which does not require \(Tx=Ty\). The existence criterion is already `ObsDescent.descendMod_exists_iff` at `T` and `obsSetoid O`. For an update **from \(Q_O\) to \(Q_{O'}\)**, the same theorem gives the test \(x\sim_O y\Rightarrow Tx\sim_{O'}Ty\).

For specified families, check (1) per question and (2) per transition. Then \(q\circ T=\bar q\circ\bar T\circ\pi_O\), and the lifts compose for successive updates. To predict *only* the next answers, test each \(q\circ T\) by (1). This tests the whole next class if joint question agreement characterizes \(\sim_O\); mere question adequacy does not say that.

**3. Refinement induces a comparison in the fine-to-coarse direction.** `DiffInterface.Refines O' O` requires the same \(X,R\) and means \(\sim_{O'}\subseteq\sim_O\), not necessarily strictly. `refines_preserves_distinctions` deduces \(\neg(x\sim_O y)\Rightarrow\neg(x\sim_{O'}y)\); the positive inclusion is the definition, not an inference from double negation.

Applying the mixed-observer test to the identity gives
\[
\sim_{O'}\subseteq\sim_O
\iff
\exists!\,p:Q_{O'}\to Q_O,\quad p\circ\pi_{O'}=\pi_O.
\]
`ObsDescent.coarsenMap` and `coarsenMap_mk` implement \(p([x]_{O'})=[x]_O\) on the two observer setoids. It is onto because \(\pi_O\) is onto. Every old descended answer remains available as \(\bar q\circ p\). If \(T\) descends at both observers, \(p\circ\bar T'=\bar T\circ p\) by evaluation on representatives.

The reverse rule \([x]_O\mapsto[x]_{O'}\) exists **iff** \(\sim_O\subseteq\sim_{O'}\). Under refinement this means equality of the zero relations, and the two rules are then inverse on every class. A witnessed split instead gives two distinct fine classes with the same \(p\)-image. Choosing one fine class per coarse class would give a section, not a two-sided inverse.

**What the stage structures supply.** `DiffInterface.StageMaps` takes declared maps with preservation proofs. `live_pres` and `zero_pres` suffice on the live subtype; `zero_pres` does not cover arbitrary inputs of \(X\). `ClosureStep` supplies a refined observer and discharges its off-diagonal active demands; `closure_preserves_old_distinctions` uses its `refines` field. `MapSaturated` closes the *demands* under exchange and declared maps, not the refined zero relation. The transition and inversion tests above are corollaries of existing quotient lemmas. A theorem that particular maps still act after closure must establish preservation for the **new** relation, globally if the full quotient is intended.

**One finite example.** Take two hearts, a diamond, and a spade. For the kernel views color and suit, attained labels name the classes (`DiffInterface.kernel_zeroRel`).

```python
color = {"H1": "red", "H2": "red", "D": "red", "S": "black"}
suit  = {"H1": "H",   "H2": "H",   "D": "D",   "S": "S"}

def factor(view, values):
    """Return the map on class labels, or None for conflicting answers."""
    g = {}
    for x, label in view.items():
        if label in g and g[label] != values[x]:
            return None
        g[label] = values[x]
    return g

def step(view, changes):
    # Unlisted cards stay put.
    return factor(view, {x: view[changes.get(x, x)] for x in view})

red = {x: color[x] == "red" for x in color}
assert factor(color, red) == {"red": True, "black": False}
assert factor(suit, color) == {"H": "red", "D": "red", "S": "black"}
assert factor(color, suit) is None

T = {"D": "S", "S": "D"}
U = {"H2": "D", "D": "H2"}
assert step(color, T) is None and step(suit, T) is not None
assert step(color, U) is not None and step(suit, U) is None
```

**In card terms:** “Red” answers the color question. But when the diamond trades places with the spade, a red heart stays red and the red diamond goes to black. There is no single next color for “red.” A suit label tells you the color; a color label cannot tell you which red suit you had.

**Our cosmological question:** If two boundary states agree on the retained relations but differ by a discarded rescaling, does a proposed continuation give them identical answers to every specified later relational question?