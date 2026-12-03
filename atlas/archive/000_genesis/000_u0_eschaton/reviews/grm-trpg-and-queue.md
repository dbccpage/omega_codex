Jeremy, **GRM and TRPG are the two I would spend time on first. I would take a precise construction from ISE, read Voigt selectively, and set the other two aside for now.**

The most useful finding for U0 came from running GRM: its virtual machine can turn agreement between two input streams into an identity, then erase a later disagreement. That gives us an executable example of a problem you have been circling since the beginning: **when does a comparison authorize us to identify its participants?**

I inspected all six repositories, read the relevant mathematical sections, and ran selected calculations and code. This is a focused assessment of their foundations and usefulness to U0, rather than a certification of their entire physics programs.

## Where I would put each repository

| Repository | What I would retain for U0 | Main limitation |
|---|---|---|
| [GRM Core](https://github.com/innermost47/grm-core) | Working constraint solver; uncertainty and underdetermination; a concrete example of premature identification | Its automatic fusion can discard distinctions needed by later inputs |
| [TRPG](https://github.com/NubbyNubkins/TRPG-Unified-Framework) | Explicit accounting of assumptions; conditional calculations; a precise example of how the chosen question controls an entropy result | Its larger physical interpretation goes beyond the calculations checked |
| [ISE](https://github.com/Nyanna/ISE) | Relative units without a preferred reference; context-dependent interpretation; experienced process versus reportable subset | Several claimed deductions do not follow, including its argument from zero self-difference |
| [Voigt’s minimal relational ontology](https://github.com/RoemerVoigt/A-Minimal-Relational-Ontological-Foundation-for-Physics) | A valid construction of equivalence classes from a preorder | Its Born-rule uniqueness and realization-rate floor need additional assumptions |
| [Unified Adjacency Theory](https://github.com/corytompkins/unified-adjacency-theory) | A possible memory-change readout | The advertised simulator and benchmark records are absent from the inspected checkout |
| [Distance as Information](https://github.com/DamionSarahWood/github.com-DamionSarahWood-distance-as-information) | Questions about the informational cost and significance of relations | The equations do not establish the proposed conservation law or consciousness–distance coupling |

These are judgments about the supplied work. There are useful fragments here even where the proposed unification does not hold together.

## 1. GRM: useful software, and a particularly useful failure

### What works

GRM represents quantities as nodes and equations as relations, then solves the supplied network while tracking uncertainty, residual disagreement, and underdetermined quantities. Its numerical machinery includes weighted least squares and nonlinear solving. That makes it a plausible experimental component for U0: it can help determine what follows from a specified collection of relations and observations. [GitHub](https://github.com/innermost47/grm-core?utm_source=chatgpt.com)

I ran **six selected exactness and identifiability tests**, and all passed. I also reproduced its synthetic hidden-mass example:

- The generated data included an extra **18 g** contribution in weighings **1, 4, 6, and 9**.
- The settled model recovered **18.13 g**, with a reported uncertainty of **0.36 g**, and identified those four weighings.
- The control without the extra contribution rejected the additional-node explanation.

Those are useful results within that example. The model supplies the candidate extra quantity and the forms through which it could affect the weighings. The solver estimates its size and participation. It does not establish a unique physical cause: for example, a suitably patterned measurement bias could require a different interpretation of similar readings. See the [hidden-node implementation](https://github.com/innermost47/grm-core/blob/88faa6134984fa4da68a2a5caaa59261f2ce0665/grm_hidden_node.py) and [test module](https://github.com/innermost47/grm-core/blob/88faa6134984fa4da68a2a5caaa59261f2ce0665/test_grm.py).

The README also explains that its central cosmological equation follows from supplied relations and that no new measurement was made. I would assess that part as a demonstration of finding consequences within a model. The author already makes an important qualification that a review should preserve. [GitHub](https://github.com/innermost47/grm-core?utm_source=chatgpt.com)

### The automatic-fusion result is more important for U0

The virtual machine has a routine called `self_fuse`. When two input histories agree closely enough, it can merge their nodes, rewrite their relations, and retain one name as an alias of the other. This occurs automatically after loading data. The relevant implementation is in [the VM’s fusion routine](https://github.com/innermost47/grm-core/blob/88faa6134984fa4da68a2a5caaa59261f2ce0665/vm/grm_vm.py#L886).

I tested the actual loading path with two inputs:

\[
P=2A,\qquad Q=3B.
\]

I supplied six matching observations:

\[
(A,B)=(1,1),(2,2),\ldots,(6,6).
\]

The machine fused \(B\) into \(A\). I then supplied:

\[
A=10,\qquad B=20.
\]

Here is the result:

| Reading | With the inputs kept distinct | After automatic fusion |
|---|---:|---:|
| \(P=2A\) | \(20\) | **\(40\)** |
| \(Q=3B\) | \(60\) | \(60\) |

The second input overwrote the first through the alias. The new disagreement never survived as a disagreement.

This finding concerns the VM’s learned fusion policy; it does not invalidate the underlying numerical solver. It is nevertheless a significant semantic problem if input names are intended to remain independently updateable.

**Past agreement was promoted into identity, and that identity then prevented the system from admitting contrary evidence.**

This is directly relevant to your twins. Suppose both say the joke landed. Their agreement may justify a shared decision about the next take. If the model then collapses their records into one record, it may lose the ability to represent one twin subsequently saying:

> I have changed my mind about what bothered me.

The original agreement need not have been mistaken. The identification was stronger than the agreement warranted.

For U0, I would retain independent sources and represent their agreement as a relation that can be revised. A permanent merge should require either an explicitly supplied identity or an argument that the identification respects the operations the model will allow.

### Its experience vocabulary needs a separate argument

GRM’s [mind module](https://github.com/innermost47/grm-core/blob/88faa6134984fa4da68a2a5caaa59261f2ce0665/vm/mind.py) gives terms such as pleasure and displeasure functional roles involving changes in surprise and resource use.

That is a legitimate way to define control signals. Whether those signals account for felt pleasure is a further question. Naming the signal does not answer it.

**My disposition:** retain GRM as software worth experimenting with. Its fusion behavior is an especially good case for U0 to study before adopting any analogous operation.

## 2. TRPG: the most useful discipline is in its ledger

### Read the accounting before the unification

TRPG’s [ledger](https://github.com/NubbyNubkins/TRPG-Unified-Framework/blob/799e9653fe7dd42e08159a2d4ff03d42f3563e54/docs/ledger/TRPG_Ledger.md) distinguishes measured inputs, choices made with existing data in view, derived results, pending predictions, incomplete leads, and effective descriptions. It credits prior relations and records unsuccessful attempts.

That matters. Some claims that might initially look like undisclosed fitting are explicitly identified as fitted choices in the current version.

U0 would benefit from keeping the same distinctions visible:

- What did we define?
- What did we assume because it seemed promising?
- What follows from those assumptions?
- What reproduced an existing result?
- What remains undecided?

The ledger’s usefulness does not depend on the proposed physics being correct.

### Its entropy calculation captures your sandcastle point

The most interesting connection to U0 is in [companion paper B](https://github.com/NubbyNubkins/TRPG-Unified-Framework/blob/799e9653fe7dd42e08159a2d4ff03d42f3563e54/docs/companion_papers/B_neutrino_masses_45_degree_rule.md).

The construction has three matrix components. One is interpreted as the self contribution, and two as relationship contributions. Their normalized weights have the form

\[
(w_0,w_1,w_2)
=
\frac{(a^2,|b|^2,|b|^2)}
     {a^2+2|b|^2}.
\]

Within the construction, the relevant mass ratio is

\[
Q=\frac{1}{3w_0}.
\]

Now ask which uncertainty to maximize.

| Question supplied to the entropy calculation | Maximizing component weights | Result |
|---|---:|---:|
| Self versus the two relationship components grouped together | \((1/2,1/4,1/4)\) | \(Q=2/3\) |
| Which of the three components? | \((1/3,1/3,1/3)\) | \(Q=1\) |

The binary calculation is correct. The alternative calculation shows that **the chosen partition is doing substantive work**.

The author acknowledges this: the principle was adopted with the known Koide relation in view and is presented as a choice rather than a deduction from more primitive assumptions. That qualification is in the companion paper itself.

This is a precise mathematical version of your beach example. Once we choose width as the comparison, we can measure width accurately. The measurement does not tell us that width was the question we ought to have asked.

Likewise, an entropy calculation can optimize uncertainty over supplied alternatives. It does not, by itself, select those alternatives.

For U0, this gives question formation a mathematical role without requiring us to claim that every choice of question is arbitrary. A question can be motivated, negotiated, constrained, or revised. Those are additional relations to represent.

### The numerical work contains reproducible conditional results

The selected neutrino calculation reproduced the values associated with the paper’s stated inputs:

\[
(m_1,m_2,m_3)
\approx
(0.359,\;8.603,\;50.091)\ \text{meV},
\]

with a sum of approximately

\[
59.053\ \text{meV}.
\]

This verifies the arithmetic under the supplied relation and inputs. It does not independently verify the experimental inputs or establish the relation as a physical law. The paper also acknowledges that its neutrino relation shares a prediction with Brannen’s proposal, so a matching measurement would not uniquely select TRPG. See the [numerical implementation](https://github.com/NubbyNubkins/TRPG-Unified-Framework/blob/799e9653fe7dd42e08159a2d4ff03d42f3563e54/analysis/recalibrate_to_2026_values_2026-11-18.py).

### There is also a small, sound obstruction

[Companion E](https://github.com/NubbyNubkins/TRPG-Unified-Framework/blob/799e9653fe7dd42e08159a2d4ff03d42f3563e54/docs/companion_papers/E_discrete_charge_no_go.md) contains a restricted modular no-go result.

Its assumptions require

\[
3q=0\pmod N
\]

while a desired selection rule requires

\[
2q\notin\{0,q,-q\}\pmod N.
\]

But

\[
3q=0\pmod N
\quad\Longrightarrow\quad
2q=-q\pmod N.
\]

The conditions conflict. That is a valid short argument under the stated assumptions.

It would be easy to formalize in Lean, although its value for U0 is mainly methodological: ambitious research can contain small results whose exact scope is clear.

**My disposition:** read the ledger, companion B, and companion E. They offer more immediate value to U0 than attempting to absorb the entire particle and lattice program. I have not validated that larger program.

## 3. ISE: close to your vocabulary, with an important logical overreach

### The torsor is worth keeping

ISE’s [scale-relational chapter](https://github.com/Nyanna/ISE/blob/db6b9c83a6a7d5067e5997be5599b2ed1a8756d7/08_causality/08_dependency_srm.md) uses the positive multiplicative group

\[
S=(\mathbb R_{>0},\times)
\]

and describes units through an \(S\)-torsor.

In plain English, a torsor allows relative transformations without selecting a preferred reference in advance. Given two positions in the structure, there is a unique transformation between them, but the structure does not designate one position as the original.

For example, two people can establish how their units relate without treating either person’s unit as the universe’s privileged unit.

That is useful existing mathematics for your concerns about gauges, sticks, and imported reference points. It provides a way to say exactly which statements survive a change of reference.

A bare torsor does not select the paper’s preferred physical anchor, however. That selection requires additional structure or an explicit choice.

### Singleton classes do not produce quantization

The same chapter tries to obtain discrete observables from singleton self-resonance classes.

There is a simple counterexample. Take every positive real number as an allowed scale and define resonance by equality:

\[
x\mathrel{\mathrm{Res}}y
\quad\Longleftrightarrow\quad
x=y.
\]

Every resonance class is a singleton:

\[
[x]=\{x\}.
\]

Yet every positive real scale remains available. There is still a continuum.

So **being individually distinguishable is different from belonging to a discrete spectrum**. A further selection condition is needed. If the notation instead means an ordinary group stabilizer, that also needs clarification: a free torsor action has stabilizer \(\{1\}\).

This is a specific gap in the [quantization argument](https://github.com/Nyanna/ISE/blob/db6b9c83a6a7d5067e5997be5599b2ed1a8756d7/08_causality/08_dependency_srm.md#L29), independent of any disagreement about relational ontology.

### Zero self-difference does not explain away self-awareness

The [consciousness chapter](https://github.com/Nyanna/ISE/blob/db6b9c83a6a7d5067e5997be5599b2ed1a8756d7/06_philosophical/11_consciousness.md#L50) distinguishes an ongoing process from the subset available for report. It also treats interpretation as dependent on the current context. Those are relevant ideas for U0.

But its stronger argument uses zero self-difference to support a claimed inability of a system to represent its own generating process.

That inference does not follow.

Consider your Boolean starting point:

\[
X=\{0,1\},
\qquad
\Delta(x,y)=x\oplus y.
\]

Then

\[
\Delta(x,x)=0
\]

for both states. But another readout can be

\[
h(x)=x.
\]

The diagonal comparison always returns zero, while the readout distinguishes the two states perfectly.

This does not prove that a two-state system has experience. It establishes something narrower and important: **the zero of one self-comparison does not imply that all self-representation is uninformative**.

A particular biological or computational system might have restricted access to its own operation. That would require assumptions about its architecture and available readouts. It is not a consequence of XOR.

This is one of the most direct connections between the repositories and your original concern:

> The quiet “I am” supplies no pair to compare. Assigning it zero already introduces a comparison.

ISE’s proposed identification of experience with self-model opacity remains a philosophical and mechanistic proposal. Its zero-difference argument does not establish it.

**My disposition:** retain the torsor construction and read the consciousness chapter as a proposal to examine. U0 should explicitly protect against importing its inference from a vanishing diagonal to an explanation of presence.

## 4. Voigt: a valid quotient, followed by deductions that need more

The [20-page paper](https://github.com/RoemerVoigt/A-Minimal-Relational-Ontological-Foundation-for-Physics/blob/04d974bf925e75255def34043884fed6b5986f6e/A%20Minimal%20Relational%20Ontological%20Foundation%20for%20Physics-kopi-kopi-kopi.pdf) is compact enough to read selectively.

### The mathematical core is legitimate

Starting with a preorder \(\preceq\) on a set \(R\), it defines

\[
r\sim s
\quad\Longleftrightarrow\quad
r\preceq s\ \land\ s\preceq r,
\]

and then takes the quotient

\[
I=R/{\sim}.
\]

That construction is sound. Mutual comparison under a preorder gives an equivalence relation.

The interpretation of its classes as stable identities needs more. A quotient alone supplies no dynamics that make its classes persist through change. The preorder, its laws, and the criterion for identification have already been supplied. See §8 of the paper.

For U0, this is a useful distinction between **an admitted identification** and **a claim about persistence**.

### Grouping independence does not uniquely select the Born exponent

The paper argues that probabilities must depend on the total contribution rather than arbitrary grouping, then claims that the squared magnitude is uniquely selected.

But regrouping also preserves a fourth power:

\[
|(5-3)+2|^4
=
|5+(-3+2)|^4.
\]

More generally, if \(C_i\) is the total contribution to outcome \(i\), then

\[
p_p(i)=\frac{|C_i|^p}{\sum_k|C_k|^p}
\]

is invariant under regrouping the contributions within each \(C_i\).

For totals \(4\) and \(1\):

\[
p_2=(16/17,\;1/17),
\qquad
p_4=(256/257,\;1/257).
\]

Regrouping alone does not choose between them.

Appendix A’s proof sketch adds homogeneity and additivity for orthogonal contributions. Those are substantive extra assumptions. The necessary notion of orthogonality and its relation to an inner product have not been derived from the initial preorder.

The appropriate conclusion is that the argument needs additional structure to select the squared norm.

### Finite rates do not establish a positive floor

The proposed realization-rate argument also needs a stronger premise. Every number in

\[
\kappa_n=\frac1n
\]

is positive and finite, while

\[
\frac1{\kappa_n}=n
\]

is unbounded.

A uniform lower bound,

\[
\exists\varepsilon>0\;\forall x,\quad \kappa(x)\ge\varepsilon,
\]

does not follow from pointwise finiteness. The paper acknowledges that the saturation magnitude and quantitative modeling remain unspecified; the proposed floor requires a further principle. See §11 and Appendix B.

**My disposition:** read §8, then §13.1 and Appendix A. This is useful as a test of U0’s own discipline about what follows from a definition and what has been added during interpretation.

## 5. Unified Adjacency Theory: the implementation is not available here

The inspected checkout contains two substantive files: the README and license. The README advertises a simulation kernel, implementation directories, and benchmarks, but those materials are absent from this snapshot. See its [implementation and benchmark claims](https://github.com/corytompkins/unified-adjacency-theory/blob/6aa6f31a5930c042141f26714b09e7a1e852f0d3/README.md#L91).

Its schematic update is

\[
\mathcal U(t+1)
=
\Omega\!\left[L\!\left(A(t)\mathcal U(t)\right)\right],
\]

with a loop detector and coherence filter.

Under the ordinary reading that an empty adjacency has no nonempty cycles,

\[
L(0)=0.
\]

If the filter does not create new support,

\[
\Omega(0)=0.
\]

The claimed emergence of loops from empty adjacency therefore needs an additional generation rule. This is conditional on the stated roles of the operators, which remain incompletely specified. It does not rule out a future completion.

The [memory-change expression](https://github.com/corytompkins/unified-adjacency-theory/blob/6aa6f31a5930c042141f26714b09e7a1e852f0d3/README.md#L32),

\[
\tau(t)=\|\mathcal M(t+1)-\mathcal M(t)\|,
\]

could be a useful readout. It loses information: the histories \(0\to1\to0\) and \(0\to1\to2\) both have absolute increments \(1,1\).

A zero memory-change report also does not establish absent presence.

**My disposition:** keep the reference, but allocate no further U0 work to it until the advertised implementation or a fuller specification becomes available.

## 6. Distance as Information: preserve the question, separate the claims

The [white paper](https://github.com/DamionSarahWood/github.com-DamionSarahWood-distance-as-information/blob/c67f53ac1a6dfb7cf3cbae78ffdeacd8d4458fbf/Distance_as_Information_White_Paper.md) proposes informational distance and observer coupling, while acknowledging that the mathematical framework remains incomplete.

Its definition

\[
ID(r)=\int_0^r I(x)\,dx
\]

already assumes spatial separation \(r\) and an integration structure. It can define an accumulated quantity along that interval. It does not yet reconstruct distance from information.

There is also a concrete problem with its claimed conservation law:

\[
\nabla\cdot\mathbf I=\rho.
\]

That is a source relation. If \(\rho\) is a conserved density and \(\mathbf I\) its flux, source-free local conservation instead requires

\[
\partial_t\rho+\nabla\cdot\mathbf I=0.
\]

The distinction matters. For example,

\[
\rho=t,
\qquad
\mathbf I=\frac t3(x,y,z)
\]

satisfies the paper’s divergence equation but gives

\[
\partial_t\rho+\nabla\cdot\mathbf I=1+t,
\]

which is generally nonzero. See the [definitions and conservation claim](https://github.com/DamionSarahWood/github.com-DamionSarahWood-distance-as-information/blob/c67f53ac1a6dfb7cf3cbae78ffdeacd8d4458fbf/Distance_as_Information_White_Paper.md#L60).

The paper also describes a significant personal insight coinciding with a power outage and proposes a physical coupling between them. This is where your airport story provides an important distinction.

The account is testimony about a meaningful encounter. The proposed physical explanation is an additional claim. The account can have positive evidential value concerning significance without establishing that the insight caused, or physically coupled to, the outage. The supplied [event discussion](https://github.com/DamionSarahWood/github.com-DamionSarahWood-distance-as-information/blob/c67f53ac1a6dfb7cf3cbae78ffdeacd8d4458fbf/Distance_as_Information_White_Paper.md#L305) does not provide a specified coupling model and comparative evidence.

**My disposition:** the useful question is whether the informational cost of making a comparison differs from geometric distance. That could become a U0 model, but the present paper has not established it.

## What I would carry into U0

### 1. Make agreement revisable without erasing who agreed

GRM supplies the strongest next case.

Your existing work already shows that a record can preserve one distinction while losing another. The fusion example adds an operational issue: **an identification made from earlier reports can prevent the system from receiving a later distinction at all.**

A bounded U0 experiment could contain two independently updateable sources that initially agree. It should preserve their agreement, admit a later divergence, and record how that divergence changes the question or decision.

This belongs naturally beside the twins’ participation example. Both twins can agree to keep a take while retaining separate capacities to object, revise, or withdraw.

### 2. State the obligation required for dynamics on a quotient

Suppose \(X\) is a model’s state space, \(\sim\) is an equivalence relation, and \(T_a\) is the update associated with an admitted action \(a\).

For the update to be well-defined on equivalence classes, require

\[
x\sim y
\quad\Longrightarrow\quad
T_a(x)\sim T_a(y).
\]

Otherwise, selecting a different representative of the same class can produce a different resulting class.

This is a precise place for Lean to help. It can check compatibility for specified operations and exhibit finite counterexamples when compatibility fails.

There are two separate qualifications:

- Agreement on a finite history does not establish this condition for every future admitted action.
- Compatibility for one collection of questions does not establish compatibility after a participant introduces a new question.

The model therefore needs to say what an identification authorizes and what information must remain available when that authorization changes.

### 3. Represent the selection of a question

TRPG gives us a compact example in which different partitions produce different correct entropy calculations.

That suggests keeping the comparison context explicit:

\[
\text{participant/context}
\;\longmapsto\;
\text{admitted question and alternatives}
\;\longmapsto\;
\text{comparison result}.
\]

This notation does not establish how a person experiences choosing a question. It gives the choice a place in the model, where another participant can challenge it.

Your performer’s objection then has a clear role. The laughter remains an observation. The objection changes what the next take is intended to establish.

### 4. Keep zero attached to its operation

The repositories repeatedly illustrate why this matters.

A zero may mean no difference under a chosen comparison, no residual under a supplied model, no change in a selected memory readout, or membership in an admitted equivalence class. Those meanings require different definitions.

In particular,

\[
\Delta(x,x)=0
\]

does not supply a general theorem about the absence, illusory character, or completeness of experience.

U0 can make that limitation explicit without abandoning mathematics. It can require every use of zero to identify the comparison that produced it and the conclusions that comparison licenses.

## Reading order and verification

For a manageable next pass, I would read:

1. **GRM:** [hidden-node example](https://github.com/innermost47/grm-core/blob/88faa6134984fa4da68a2a5caaa59261f2ce0665/grm_hidden_node.py), then [automatic fusion](https://github.com/innermost47/grm-core/blob/88faa6134984fa4da68a2a5caaa59261f2ce0665/vm/grm_vm.py#L886).
2. **TRPG:** [ledger](https://github.com/NubbyNubkins/TRPG-Unified-Framework/blob/799e9653fe7dd42e08159a2d4ff03d42f3563e54/docs/ledger/TRPG_Ledger.md), then [companion B](https://github.com/NubbyNubkins/TRPG-Unified-Framework/blob/799e9653fe7dd42e08159a2d4ff03d42f3563e54/docs/companion_papers/B_neutrino_masses_45_degree_rule.md).
3. **ISE:** [scale-relational construction](https://github.com/Nyanna/ISE/blob/db6b9c83a6a7d5067e5997be5599b2ed1a8756d7/08_causality/08_dependency_srm.md), then the self-difference argument in its consciousness chapter.
4. **Voigt:** §8 and Appendix A of the linked PDF.

The review used pinned repository snapshots. The checks included the six selected GRM tests, its hidden-mass and no-mass cases, the VM fusion example, selected TRPG arithmetic, and finite or algebraic checks of the mathematical claims discussed above. No new Lean compilation, complete repository test run, human trial, or independent validation of the broader physical theories was performed. Repository source files were not changed.

**The next U0 unit I would choose is “agreement that can be revised.”** It would give participation a further concrete job: preserving someone’s capacity to introduce a distinction after the system has already recorded agreement. That is a small enough obligation to implement and check, and it bears directly on the kind of mathematics of lived experience you are trying to build.