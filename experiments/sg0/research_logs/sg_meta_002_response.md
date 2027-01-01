## 1. Mathematical result

Let \(m:X\rightharpoonup X\) be a partial move and \(q:X\to Q\) any representation map, not assumed invertible. Define
\[
E_q(x):\Longleftrightarrow x\in\operatorname{dom}m,\qquad
\bar x:=q(x).
\]

**Descent theorem — PROVED.**  
A unique partial move \(\bar m:Q\rightharpoonup Q\) satisfying
\[
q(x)\in\operatorname{dom}\bar m\iff x\in\operatorname{dom}m,\qquad
\bar m(q(x))=q(m(x))\quad(x\in\operatorname{dom}m)
\]
exists iff:

\[
\begin{aligned}
\text{(E)}\quad&\forall x,y:\ q(x)=q(y)\Rightarrow
\bigl(E_q(x)\Leftrightarrow E_q(y)\bigr),\\
\text{(R)}\quad&\forall x,y:\ q(x)=q(y),\ x,y\in\operatorname{dom}m
\Rightarrow q(m(x))=q(m(y)).
\end{aligned}
\]

Then \(\operatorname{dom}\bar m=q(\operatorname{dom}m)\) and \(\bar m\) is unique. No inverse of \(q\) is used.

Terminology:

| Situation | Condition |
|---|---|
| Exact representation change | \(q\) bijective; transport may define \(q\circ m\circ q^{-1}\). |
| Quotient descent | \(q\) surjective but not injective and both (E),(R) hold. |
| Partial descent | (E),(R) hold only after restricting to a chosen stable set of fibers/classes; outside it move descent is refused. |
| Refusal | Some fiber violates (E) or (R); no \(\bar m\) factoring through \(q\) exists. |

A lossy adapter \(q\) need not have an inverse; invoking one is invalid. A representation that preserves a demanded observation does not automatically satisfy (E) or (R).

**Demand-preserving quotient criterion — PROVED.**  
For an observation \(d:X\to D\), a demand is preserved iff
\[
q(x)=q(y)\Rightarrow d(x)=d(y),
\]
i.e. \(d\) factors through \(q\). This condition is independent of (E),(R).

---

## 2. Finite countermodels

All three have constant demand \(d(x)=0\), so every displayed compression preserves the current demand.

### A. Demand preserved, legality forgotten — CHECKED

\[
\begin{array}{c|cc|c}
x&q(x)&d(x)&m(x)\\ \hline
0&a&0&0\\
1&a&0&\text{undefined}
\end{array}
\]

Fiber \(a\) contains one enabled and one disabled state: (E) fails. Minimal: a nontrivial collapse needs at least two states; mixed legality needs one enabled and one disabled. Hence \(2\) states is minimal. PROVED.

### B. Demand and legality preserved, result forgotten — CHECKED

\[
\begin{array}{c|ccc|c}
x&q(x)&d(x)&m(x)&q(m(x))\\ \hline
0&a&0&0&a\\
1&a&0&2&b\\
2&b&0&\text{undefined}&-
\end{array}
\]

Fiber \(a\) is uniformly enabled, and fiber \(b\) uniformly disabled, so (E) holds. But \(0,1\in[a]\) yield different output classes \(a,b\): (R) fails. Minimal: colliding enabled pair plus a second output class requires at least \(3\) states. PROVED.

### C. Survives all existing moves, fails after a new move — CHECKED

\[
\begin{array}{c|cc|c|c}
x&q(x)&d(x)&e(x)&n(x)\\ \hline
0&a&0&0&0\\
1&a&0&1&\text{undefined}
\end{array}
\]

Existing move \(e\): fiber \(a\) uniformly enabled, both outputs in \(a\), so (E),(R) hold and induced \(\bar e(a)=a\).  
New move \(n\): fiber \(a\) is mixed enabled/disabled, so (E) fails.  
Minimal: one nontrivial collapse requires two states; an existing total move prevents vacuity and the new partial move supplies the obstruction. PROVED.

---

## 3. Python checker

CHECKED; 36 physical lines.

```python
def preserves(d, q):
    return all(q[i] != q[j] or d[i] == d[j]
               for i in range(len(q)) for j in range(len(q)))

def status(q, m):
    c = {}
    for x in range(len(q)):
        v = ('D',) if x not in m else ('E', q[m[x]])
        c.setdefault(q[x], set()).add(v)
    for s in c.values():
        if len(s) > 1:
            if any(v == ('D',) for v in s):
                return 'legality'
            return 'result'
    return 'ok'

def induced(q, m):
    if status(q, m) != 'ok':
        return None
    r = {}
    for x, y in m.items():
        r.setdefault(q[x], set()).add(q[y])
    return {k: next(iter(v)) for k, v in r.items()}

dA, qA, mA = [0,0], [0,0], {0:0}
dB, qB, mB = [0,0,0], [0,0,1], {0:0, 1:2}
dC, qC, eC, nC = [0,0], [0,0], {0:0, 1:1}, {0:0}

assert preserves(dA,qA) and status(qA,mA) == 'legality'
assert preserves(dB,qB) and status(qB,mB) == 'result'
assert status(qC,eC) == 'ok' and status(qC,nC) == 'legality'
assert induced(qC,eC) == {0:0}
assert induced(qA,mA) is None
print("A: legality failure; B: result failure; C: future legality failure")
```

All assertions pass.

---

## 4. Operad delta

**New partial operation \(\operatorname{QUOT\text{-}MOVE}\) — PROVED.**  
Input: representation quotient \(q:X\twoheadrightarrow Q\), partial move \(m:X\rightharpoonup X\), demand \(d:X\to D\).  
Verification obligation:
\[
d\text{ factors through }q,\qquad (E),\qquad (R).
\]
If satisfied, output \((q,m/q,\bar m)\) with
\[
\bar m(q(x))=q(m(x)).
\]
If violated, output a finite obstruction packet
\[
(\text{fiber }C;\ x,y;\ \bot_{\!E}\ \text{or}\ \bot_{\!R})
\]
and refuse. There is no implicit inverse adapter. Composition with another quotient must replay the obligation.

Existing DDC-style operations suffice to express the packet: COMP forms fibers, QUOT forms the quotient, REP-SWITCH records any adapter (without assuming an inverse), FUTURE-QUOTIENT records the warning about later moves, FINITE-UNIVERSAL limits finite checking to the present move system. No new calculus is needed. The obstruction is a negative certificate, not a reason to alter evaluation rules.

---

## 5. Antibody delta

**Antibody — PROVED/CHECKED.**  
`DEMAND-SOUND ≠ LEGAL-DESCENDING ≠ RESULT-CONGRUENT ≠ FUTURE-CONGRUENT`.

In particular:

1. preserving demanded observations does not preserve enabledness;
2. preserving enabledness does not preserve move results;
3. compatibility with every currently present move does not imply compatibility with a future move.

A candidate quotient may be refused by a single finite fiber witness; refusal does not authorize rewriting the evaluator.

**Refinement result — PROVED.**  
For finite \(X\) and finite move set \(M\), let \(\theta_0=\ker d\). Define
\[
x\equiv_{\theta^+}y
\iff x\equiv_\theta y\ \text{and}\ \forall m\in M:
\left[
x,y\in\operatorname{dom}m\Leftrightarrow\cdots,\quad
x,y\in\operatorname{dom}m\Rightarrow m(x)\equiv_\theta m(y)
\right].
\]
This operator only refines (\(\theta^+\subseteq\theta\)). Starting with \(\theta_0\), iteration stabilizes after at most \(|X|-|\theta_0|\) strict splits. The stable \(\theta^*\) is the coarsest equivalence refining the demand that satisfies (E),(R) for all \(m\in M\). Any legal repair must refine at least these distinctions. A bounded-time run may stop early and mark unresolved fibers as refused rather than descend.

This is a finite specialization of FUTURE-QUOTIENT/QUOT, not a claim about arbitrary future moves. Countermodel C proves current stabilization cannot protect against an unspecified new move.

---

## 6. Next demand

**Unresolved obstruction.** For an open collection of future moves, no finite present compatibility check implies future compatibility. The problem is to compute, for a specified future move language \(\mathcal L\) (finite list, regular/symbolic family, or bounded horizon), the least refinement of the demand partition compatible with every move in \(\mathcal L\), or a finite refusal certificate showing no finite quotient suffices. Without such a specification, universal future soundness is UNRESOLVED.

**Next research demand.** Given a finite game, move set \(M\), demand \(d\), and a declared finite/bounded future move family \(M_{\mathrm{fut}}\), determine exactly whether there exists a nontrivial quotient satisfying (E),(R) for all \(M\cup M_{\mathrm{fut}}\); if not, output the least obstruction or the coarsest stable refined partition. This is the precise bounded replacement for unjustified finite-universal claims.