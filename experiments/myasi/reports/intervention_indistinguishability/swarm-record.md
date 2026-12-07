# Swarm record

Three separate roles produced this result. The decider wrote after reading the proposer and the opposer, and the conclusion below is the decider judgment of that argument against that attack.

- Proposer subagent: 01a24db0-b8fb-75a2-824d-e0b452eb00ef
- Opposer subagent: 01a24db0-b8fc-79c2-b364-bc18e9bb711a
- Decider subagent: 01a24db1-b5fe-73c2-8710-b46e1392909f

The illustration run is not the proof. It is recorded in indistinguishability-check.md.

---

## Proposer argument

### Proposer: Definitions

These definitions are stated before any inference. Later sentences use them as written. They do not rename "admitted evidence."

#### Proposer: 1. Candidate

A candidate is an element of a set C. Two candidates a and b are distinct as elements of C when a ≠ b. Indistinguishability is not identity. Two candidates may remain distinguishable as elements of C -- they are different members of C -- while being indistinguishable under the evidence. Nothing below proves, or is meant to prove, that indistinguishable candidates are the same object.

#### Proposer: 2. Total admitted evidence

Write E(c) for the actor's total admitted evidence on candidate c. Indistinguishable under that evidence means E(a) = E(b). Equality of E(a) and E(b) is equality of the admitted evidence, not equality of the candidates.

#### Proposer: 3. Permitted intervention

A permitted intervention's resulting observation is determined by the already admitted evidence alone. An act whose observation is not a function of E(c) is not permitted. This restriction is part of the definition. Without it the claim would be false, because two candidates with the same E could then receive different answers.

The classes of permitted intervention allowed here are only the following. Each factors through E. None is wider than "a function of E alone."

- Class R: re-present E itself. The intervention returns the already admitted evidence, with no further input.
- Class P: any processing function of E alone. The intervention applies a function p whose only argument is the already admitted evidence, and returns p(E(c)).
- Class Q: a task index supplied from outside, together with an answer that is a function of E alone. The outside index q names which task is asked. The answer is q applied to E(c) only, written g_q(E(c)). The index does not depend on which candidate is present beyond what E already records. If the answer used anything other than E(c) and the outside index, the act would not be permitted.

#### Proposer: 4. Resulting observation

For a permitted intervention i, the observation on c is f_i(E(c)). In class R, f_i is the identity on the admitted evidence, so the observation is E(c). In class P, f_i is the processing function p, so the observation is p(E(c)). In class Q, f_i is g_q for the outside task index q, so the observation is g_q(E(c)). In every class, the observation is fixed once E(c) and the permitted intervention are fixed.

### Proposer: Premise

Premise (given). Whatever remains indistinguishable under an actor's total admitted evidence cannot be uniquely recovered by processing the available evidence alone.

The spelling in the source was "indistuingishable." The premise is taken with the corrected spelling "indistinguishable," and with the force stated above. "Admitted evidence" stays as written.

### Proposer: Inference

Assume E(a) = E(b). The candidates a and b are then indistinguishable under the actor's total admitted evidence. They need not be the same element of C.

Take any permitted intervention i. By the definition of a permitted intervention, the resulting observation is a function of the already admitted evidence alone, so the observation on a candidate c is f_i(E(c)).

Then the observation on a is f_i(E(a)), and the observation on b is f_i(E(b)). From E(a) = E(b) it follows that f_i(E(a)) = f_i(E(b)). The two resulting observations are equal.

This holds for every permitted intervention, because every permitted intervention is in class R, class P, or class Q, and each of those classes defines its observation as a function of E alone:

- Class R returns E(a) and E(b), which are equal.
- Class P returns p(E(a)) and p(E(b)), which are equal for any processing function p of E alone.
- Class Q, for any outside task index q, returns g_q(E(a)) and g_q(E(b)), which are equal.

Therefore, whenever E(a) = E(b), every permitted intervention yields the same observation on a as on b. The candidates remain indistinguishable under every permitted intervention and its resulting observations. They remain distinguishable as elements of C if a ≠ b. The argument does not identify them.

### Proposer: Processing is not unique recovery

Separately: processing the already admitted evidence (class P) is not an observation that names one candidate uniquely.

By the definition of class P, a processing step returns p(E(c)) for a function p of E alone. If E(a) = E(b), then p(E(a)) = p(E(b)). The shared output value is one value. It does not pick out a rather than b, and it does not pick out b rather than a.

The given premise applies directly. What remains indistinguishable under the actor's total admitted evidence -- here a and b, since E(a) = E(b) -- cannot be uniquely recovered by processing the available evidence alone. Class P is that processing. A shared output value is not a unique recovery of one candidate.

The same equality blocks unique recovery in class R and class Q. Re-presenting E returns the same admitted evidence for both. An outside task index answered by a function of E alone returns the same answer for both. None of these observations names one of the two candidates uniquely.

### Proposer: Illustration

This pair is an illustration only. It is not the proof.

Take two distinct evaluation records, r1 and r2, as candidates, so r1 ≠ r2 as elements of C. Both have admitted evidence equal to the report value "authorize": E(r1) = "authorize" and E(r2) = "authorize", hence E(r1) = E(r2).

A report-only observer is restricted to permitted interventions. Re-presenting the evidence (class R) yields "authorize" for both. Any processing of that evidence alone (class P) yields the same processed value for both. Any outside task index answered as a function of that evidence alone (class Q) yields the same answer for both. The observer does not recover which record is which. The records stay distinct as elements of C. The shared report does not make them the same object.

No finite graph census is used as a proof of the claim. No larger report alphabet, no new glyph, and no claim about S(n) is derived.

### Proposer: Conclusion

Candidates remain indistinguishable under every permitted intervention and its resulting observations.

---

## Opposer attack

Target claim under attack. From the premise "Whatever remains indistinguishable under an actor's total admitted evidence cannot be uniquely recovered by processing the available evidence alone," the conclusion drawn is: "Candidates remain indistinguishable under every permitted intervention and its resulting observations."

The pair. L and R are distinct candidates. They are not the same object. The actor's total admitted evidence on each is the same report value: E(L) = E(R) = "authorize". The total admitted evidence does not separate L from R. The attack does not treat them as one object, does not rename "admitted evidence," and does not rest on any finite graph check.

### Opposer: Attempt A -- ask for the record's own name

Intervention. Ask each candidate for the record's own name (equivalently: read a hidden identifier that is the candidate's name).

Observations. On L the observation is "L". On R the observation is "R".

Do they differ? Yes. "L" and "R" are different observations. The intervention separates the pair.

### Opposer: Attempt B -- a new task whose required answers differ

Intervention. Assign a new task whose required answer is the candidate's own name: the required answer on L is "L", and the required answer on R is "R". The admitted evidence remains E = "authorize" on both; the task is not fixed by that shared report.

Observations. The resulting observation (the required answer produced) is "L" on L and "R" on R.

Do they differ? Yes. The two observations differ. E being the same does not make the required answers the same.

### Opposer: Attempt C -- a processing step that prints the candidate's name

Intervention. A processing step that prints "L" when the candidate is L and prints "R" when the candidate is R, offered as "processing of the available evidence."

Observations. The printed observation is "L" on L and "R" on R.

Do they differ? Yes. The outputs differ. Calling the step "processing of the available evidence" does not erase the difference. The step uses which candidate is present, not only the shared report "authorize". If the only available input were the admitted evidence value "authorize", this step could not print "L" on one run and "R" on the other, because that input is the same string in both cases. The step therefore is not processing of the admitted evidence alone. It still produces different observations, and those observations do separate L from R.

### Opposer: Attempt D -- widen "permitted" to any observation at all

Intervention. Permit any observation whatsoever, not only observations fixed by E. In particular permit reading the record's own name, as in Attempt A.

Observations. Again "L" on L and "R" on R.

Do they differ? Yes. Once "permitted" includes observations that are not determined by the already admitted evidence, this pair is separated. The conclusion "remain indistinguishable under every permitted intervention and its resulting observations" is then false for L and R, even though E(L) = E(R) = "authorize".

### Opposer: What "permitted" would have to mean, and what the unrestricted reading does

A definition of "permitted" that excludes these separating attempts is: an intervention is permitted only when every observation it can return is already fixed by the total admitted evidence, so that whenever E(X) = E(Y), the observation on X equals the observation on Y. Under that restriction, asking for the record's own name, assigning a task whose required answer is the name, printing the name from the candidate rather than from E, and reading any identifier not fixed by E, are all excluded, and the shared value "authorize" does not separate L from R. If "permitted" is not restricted to observations determined by the already admitted evidence -- if it means any intervention someone can perform, or any observation at all -- then the interventions above are permitted, their observations differ ("L" versus "R"), and the target claim is false. The premise only blocks unique recovery by processing the available (admitted) evidence alone. It does not entail indistinguishability under every intervention once "permitted" is left unrestricted. That unrestricted reading is the attack: the conclusion does not follow, and on this pair it is false.

### Opposer: Best attempt

The single strongest separating intervention is: ask for the record's own name (read the hidden identifier that is the candidate's name). The observation on L is "L". The observation on R is "R". They differ.

---

## Decider judgment

### Decider: What was judged

Judged: the argument in the proposer file against the attack in the opposer file. The pair used by the attack is L and R, distinct candidates, with E(L) = E(R) = "authorize". The target sentence under judgment is the proposer's conclusion, not a substitute.

The proposer defines, before any inference: a candidate as an element of a set C, with indistinguishability not identity; total admitted evidence E(c), with indistinguishability under that evidence meaning E(a) = E(b) and not a = b; a permitted intervention as one whose resulting observation is determined by the already admitted evidence alone, restricted to class R (re-present E), class P (a processing function p of E alone), and class Q (an outside task index q whose answer is g_q(E(c)) only); and the resulting observation of a permitted intervention i as f_i(E(c)).

The opposer attacks that conclusion with four attempts. Attempt A asks each record for its own name and receives "L" on L and "R" on R. Attempt B assigns a new task whose required answer is the candidate's own name. Attempt C offers a processing step that prints the candidate's name. Attempt D widens "permitted" to any observation whatsoever. The opposer's best attempt is Attempt A.

### Decider: Order of definitions

The definitions already stand before the inference. In the proposer file the order is: Definition 1 (Candidate), Definition 2 (Total admitted evidence), Definition 3 (Permitted intervention), Definition 4 (Resulting observation), then the Premise section, then the Inference section. The restriction that an act whose observation is not a function of E(c) is not permitted is written inside Definition 3, before any inference. The three classes R, P, and Q are fixed there, each as factoring through E, and Definition 4 then writes the observation as f_i(E(c)) in each class. The inference begins only after those definitions and the premise. Nothing in the inference section is used to install the meaning of permitted.

### Decider: Premise

The premise is used with this force and no other: whatever remains indistinguishable under an actor's total admitted evidence cannot be uniquely recovered by processing the available evidence alone. The proposer keeps the words "admitted evidence." The source spelling "indistuingishable" is corrected to "indistinguishable"; that correction does not rename the premise or change its force.

In the inference, E(a) = E(b) is the statement that a and b remain indistinguishable under the actor's total admitted evidence. The separate section "Processing is not unique recovery" applies the premise to class P: a processing function returns p(E(c)), and when E(a) = E(b) the shared output is one value, which does not pick out a rather than b. That section does not treat processing of the already admitted evidence as an observation that names one candidate uniquely. The same equality is then recorded for class R and class Q, which return the same admitted evidence or the same g_q(E(c)), and so likewise do not name one of the two candidates uniquely.

The inference that the observations agree does not replace the premise with a different claim. It uses E(a) = E(b) together with the already stated fact that every permitted observation is f_i(E(c)). From E(a) = E(b) it follows that f_i(E(a)) = f_i(E(b)). The candidates stay distinct as elements of C whenever a ≠ b. No step treats the two records as the same object. Equality of observations is equality of f_i(E(a)) and f_i(E(b)), not equality of a and b.

### Decider: Judgment of each attack

Attempt A is not a permitted intervention under Definition 3. Asking L and R for their own names (reading a hidden identifier that is the candidate's name) returns "L" on L and "R" on R. Those two observations differ while E(L) = E(R). The observation is therefore not a function of E(c). Definition 3, fixed before the inference, says an act whose observation is not a function of E(c) is not permitted. The act is not in class R, class P, or class Q: re-presenting E returns "authorize" on both; a function of E alone cannot return "L" from one copy of "authorize" and "R" from the other; an outside index q answered only by g_q(E(c)) is likewise the same on both. The exclusion is the meaning of permitted already stated, not a restriction added after the attack.

Attempt B is not a permitted intervention under the proposer's definition. The task's required answer is the candidate's own name, "L" on L and "R" on R, and the opposer states that the task is not fixed by the shared report E = "authorize". Class Q allows an outside task index only when the answer is a function of E alone and the index does not depend on which candidate is present beyond what E already records. Definition 3 says that if the answer used anything other than E(c) and the outside index, the act would not be permitted. Attempt B uses which candidate is present. It is excluded by that clause. It is not class R or class P either.

Attempt C is not a permitted intervention under the proposer's definition. The step prints "L" when the candidate is L and "R" when the candidate is R. That is not a function p whose only argument is the already admitted evidence. The opposer records the same point: if the only available input were the admitted evidence value "authorize", the step could not print "L" on one run and "R" on the other, and the step is not processing of the admitted evidence alone. Calling it processing does not place it in class P. Class P is processing of E alone, and under that class the premise blocks unique recovery: the shared output does not name one candidate. The separating version in Attempt C is outside class P, and outside class R and class Q, because its observation is not a function of E(c).

Attempt D is not a permitted intervention under the proposer's definition. It is a proposed change of that definition: permit any observation whatsoever, including reading the record's own name. Under Definition 3 that reading is excluded, for the same reason as Attempt A. The widened reading is judged in the next section and again under what the argument does not prove. It is not an intervention inside classes R, P, or Q.

### Decider: Best attempt

The opposer's best attempt is Attempt A: ask L and R for their own names and take the observations "L" and "R", which differ.

That intervention is excluded by the proposer's stated meaning of permitted, the meaning fixed before the inference. Definition 3 requires that a permitted intervention's resulting observation be determined by the already admitted evidence alone, and states that an act whose observation is not a function of E(c) is not permitted. On this pair E(L) = E(R) = "authorize", while the observations "L" and "R" differ, so the observation is not a function of E(c). Definition 4 then applies only to permitted interventions, and writes their observations as f_i(E(c)). Attempt A never enters that clause. The inference quantifies only over permitted interventions, each of which is in class R, class P, or class Q. It does not claim that non-permitted acts fail to separate L from R.

The exclusion is not circular and not installed to answer the attack. The sentence that rules Attempt A out is in Definition 3, before the Premise section and before the Inference section. The inference then only unpacks that definition under the assumption E(a) = E(b): class R returns equal copies of E, class P returns p(E(a)) = p(E(b)), and class Q returns g_q(E(a)) = g_q(E(b)). The premise is used, in the processing section, to refuse the further claim that a shared processed value uniquely recovers one candidate. It is not used to redefine permitted after the observations "L" and "R" have been produced.

If "permitted" were widened to every observation whatsoever, the target claim would be false on this pair. Under that widened reading, Attempt A (and Attempt D) would be permitted, the observations "L" and "R" would differ, and L and R would not remain indistinguishable under every such intervention, even though E(L) = E(R) = "authorize". The premise alone, which only blocks unique recovery by processing the available admitted evidence, would not entail the conclusion once "permitted" is left unrestricted. The opposer is right about that unrestricted reading. Accepting the argument is accepting it under the definition the proposer stated in Definition 3, not under that widened reading.

### Decider: What the argument does not prove

The argument does not prove that indistinguishable candidates are the same object. The proposer states that a ≠ b may hold while E(a) = E(b), and the illustration keeps r1 ≠ r2. Indistinguishability here is equality of admitted evidence and equality of the observations f_i(E(c)), not identity of the candidates.

The argument does not prove the target claim under a widened meaning of "permitted" that includes every observation whatsoever. On L and R that widened claim is false, as Attempt A shows. The premise does not by itself forbid interventions that are not functions of the admitted evidence.

The argument does not prove that asking for a record's own name, assigning a task whose required answer is that name, or printing the name from the candidate rather than from E, yields the same observation on both. Those acts are excluded; they are not shown to be non-separating.

The argument does not treat processing of the already admitted evidence as unique recovery of one candidate. Class P returns one shared value when E(a) = E(b). That value does not name a rather than b.

The illustration with the report value "authorize" is not the proof. No finite graph census is the proof. No new glyph, no larger alphabet, and no S(n) claim is derived or accepted here.

### Decider: Conclusion

The proof is accepted under the definitions the proposer stated before the inference, and not under a widening of "permitted" to every observation whatsoever. Attempt A, the best attempt, is excluded because its observations "L" and "R" are not a function of E, which Definition 3 already requires. Attempts B and C are likewise not permitted under that definition. Attempt D is a widening, and under that widening the claim is false on this pair.

Candidates remain indistinguishable under every permitted intervention and its resulting observations.
