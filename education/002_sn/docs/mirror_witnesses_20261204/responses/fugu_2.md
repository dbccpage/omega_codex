Let
\[
X=\{u,v\}\times\{L,R\},\qquad \rho(x)=m
\]
for every \(x\in X\), where \(m\) is the report “a mark is visible.” A question \(q\) has a reader of \(\rho\) iff it is constant on every fiber of \(\rho\); equivalently, iff \(q=d\circ\rho\) for some \(d\).

\[
\begin{array}{c|c|c|c}
x&q_{\rm visible}(x)&q_{\rm side}(x)&q_u(x)\\ \hline
(u,L)&\text{yes}&L&\text{yes}\\
(u,R)&\text{yes}&R&\text{yes}\\
(v,L)&\text{yes}&L&\text{no}\\
(v,R)&\text{yes}&R&\text{no}
\end{array}
\]

1. **“Is a mark visible?”** has a reader:
   \[
   d_{\rm visible}(m)=\text{yes}.
   \]

2. **“On which side?”** has no reader. The presentations \((u,L)\) and \((u,R)\) give the same report \(m\), but the answers are \(L\) and \(R\).

3. **“Is this \(u\)?”** has no reader. The presentations \((u,L)\) and \((v,L)\) give the same report \(m\), but the answers are yes and no.

There are two different erasures here. Reflection sends
\[
(p,L)\longleftrightarrow(p,R),
\]
so it preserves the person coordinate. Thus “is this \(u\)?” survives the **reflection quotient**, while “on which side?” does not. The constant report \(\rho\), however, identifies all four presentations, so under the information actually given to the participant only mark visibility survives.

For an additional observation \(o:X\to Z\), the participant receives \((\rho,o)\). Since \(\rho\) is constant, a question is settled exactly when it factors through \(o\). Consequently, the phrase “one additional observation of their choosing” does not by itself determine a unique answer:

- Choosing
  \[
  o_{\rm side}(p,s)=s
  \]
  settles **“on which side?”**, but not identity: \((u,L)\) and \((v,L)\) still agree on the observation.

- Choosing
  \[
  o_u(p,s)=\mathbf 1[p=u]
  \]
  settles **“is this \(u\)?”**, but not side: \((u,L)\) and \((u,R)\) still agree on that observation.

If one observation may have four possible outcomes, \(o(p,s)=(p,s)\) even settles both. If “one observation” means one binary observation, it can settle either question but not both, since jointly distinguishing side and person requires four outcome classes.

The access premise is therefore decisive:

- The **model or experiment designer** has the person coordinate by construction; it is part of the state label.
- If the **presenter** selects and retains the labeled presentation \(x=(p,s)\), the presenter accesses \(p\) by projection \(p=\pi_1(x)\).
- The **participant** does not obtain \(p\) from “a mark is visible.” They obtain it only through a reliable \(p\)-dependent channel—such as testimony from the informed presenter, an identity oracle, or a stipulated identifying cue in the image.
- If additional observations are restricted to the stipulated image datum \(s\), then only **“on which side?”** can be newly settled. Identity remains model-assigned rather than participant-observable.

Finally, a returned answer “no, this is not \(u\)” is a positive observation—the value \(0\) of \(o_u\)—and settles identity. Receiving no answer or no receipt is not the same observation and settles nothing unless the protocol explicitly and reliably defines silence to mean “no.”