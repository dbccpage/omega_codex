# Extreme Quantum Cognition Machines for Deliberative Decision Making

**Authors:** Francesco Romeo (1,2), Jacopo Settino (3,4)

## Affiliations

1. Dipartimento di Fisica "E. R. Caianiello", Università degli Studi di Salerno, I-84084 Fisciano (SA), Italy
2. INFN, Gruppo Collegato di Salerno, I-84084 Fisciano (SA), Italy
3. Dipartimento di Fisica, Università della Calabria, I-87036 Rende (CS), Italy
4. INFN, Gruppo Collegato di Cosenza, I-87036 Arcavacata di Rende (CS), Italy

**Contact:** `<jacopo.settino@unical.it>`
**arXiv:** [2603.05430v2](https://arxiv.org/abs/2603.05430) [quant-ph]
**Keywords:** quantum extreme learning, quantum cognition, deliberative decision making, pattern classification
**PDF:** [2603.05430v2.pdf](file:///c:/Users/a343o/source/repos/anomalon/omega_engine/research/published/003_quantum_foundations/2603.05430v2.pdf)

---

## Abstract

We introduce Extreme Quantum Cognition Machines, a class of quantum learning architectures
for deliberative decision making that is tolerant to noisy and contradictory training data. Inspired
by the quantum cognition paradigm, Extreme Quantum Cognition Machines are closely related
to quantum extreme learning and quantum reservoir computing, where fixed quantum dynamics
generates a nonlinear feature map and learning is confined to a linear readout. A dynamical at-
tention mechanism, implemented through an input-dependent interaction term in the Hamiltonian,
modulates the quantum evolution and biases the resulting feature embedding toward task-relevant
correlations. The approach is validated on linguistic classification tasks, which serve as paradig-
matic examples of deliberative inference. Hardware-compatible quantum implementations of the
proposed framework are discussed, together with potential applications in symbolic inference, se-
quence analysis, anomaly detection, and automatic diagnosis, with direct relevance to domains such
as biology, forensics, and cybersecurity.

## 1 Introduction

The development of learning machines inspired by physical and cognitive principles has a long and interdis-
ciplinary history, spanning statistical physics, neuroscience, and artificial intelligence [1, 2, 3, 4, 5]. Early
attempts to formalize learning and cognition in physical terms can be traced back to the pioneering work of
Eduardo R. Caianiello, who introduced fundamental ideas on neural networks and associative memory well
before the modern resurgence of artificial intelligence [6, 7]. These contributions anticipated several key con-
cepts underlying contemporary neural architectures and were later acknowledged as part of the intellectual
lineage leading to modern models of collective memory and learning, including those associated with John
Hopfield [8, 9, 10, 11, 12].
Over the past decades, neural networks have evolved into highly expressive and scalable models, forming
the backbone of modern machine learning. Their success, however, has come at the price of increasingly
complex training procedures, large computational costs, and limited interpretability. These limitations have
motivated the exploration of alternative paradigms in which learning is simplified, localized, or structurally
constrained, while expressive power is retained through rich internal dynamics. From this perspective, models
based on linear training layers coupled to fixed nonlinear transformations have attracted renewed attention,
both for their computational efficiency and for their potential suitability in adaptive and agent-based artificial
intelligence systems [13, 14, 15, 16, 17, 18, 19, 20, 21, 22].
Reservoir computing and extreme learning machines embody this philosophy. In these approaches, a high-
dimensional dynamical system--the reservoir--acts as a nonlinear feature map, while learning is restricted
to a linear readout layer [23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33]. This separation dramatically reduces
training complexity and enables rapid adaptation, making such architectures attractive for tasks involving
streaming data, nonstationary environments, or multiple interacting agents. In recent years, these ideas have
1

been extended to the quantum domain, giving rise to quantum reservoir computing and quantum extreme
learning schemes, where quantum dynamics provides the nonlinear embedding of classical or quantum inputs.
In parallel, the paradigm of quantum cognition [34, 35, 36, 37] has emerged as a powerful framework
to model decision making, contextual reasoning, and cognitive processes that elude classical probabilistic
descriptions[38, 39]. In quantum cognition, cognitive states are represented as quantum states, questions
and categories as observables, and decision outcomes/tendencies as projective measurements or expectation
values. This formalism naturally accounts for contextuality, order effects, and ambiguity, which are intrinsic
features of human deliberation and of many real-world decision problems.
In this work, we bring these two lines of research together.
Our aim is to integrate the conceptual
insights of quantum cognition with the architectural advantages of quantum extreme learning, in order
to construct learning systems explicitly designed for quantum deliberation. By quantum deliberation we
mean a decision-making process, implemented by means of the quantum cognition paradigm, tolerant to
contradictory, context-dependent inputs. This setting is particularly relevant for hard classification tasks
with noisy labels, ambiguous training data, and internal inconsistencies, where traditional learning paradigms
often struggle.
The goal of the present work is therefore to introduce and formalize a class of learning architectures,
i.e. the Extreme Quantum Cognition Machines (EQCMs), that implement quantum deliberation within a
quantum extreme learning framework. The following sections will develop this idea in detail, moving from
the conceptual foundations to algorithmic implementation, benchmark validation, and considerations on
hardware compatibility.
The work is organized as follows. In Sec. 2 we introduce the quantum cognition framework and formalize
the notion of deliberative decision making in terms of density matrices, observables, and expectation values.
In Sec. 3 we define the EQCM architecture within a quantum extreme learning paradigm, specifying the role
of fixed quantum dynamics and linear readout for hard deliberative tasks. Sec. 4 provides the full algorith-
mic implementation, including the maximum-entropy encoding of classical inputs into quantum states, the
structure of the Hamiltonian dynamics, and the ridge-regression training procedure. In Sec. 5 we assess the
performance of the proposed architecture on two symbolic linguistic benchmarks designed to exemplify hard
deliberation, and we analyze the impact of encoding strategies and dynamical attention. Sec. 6 reformulates
the model in a hardware-compatible form based on local Ising-type interactions and nearest-neighbour mea-
surements, demonstrating its suitability for NISQ devices. A formal discussion about the spectral properties
of the deliberative operator is reported in Sec. 7.
Finally, Sec. 8 discusses conceptual implications, scalability, and prospective applications.
Technical
details concerning the maximum-entropy construction underlying the initialization of the quantum state and
the performance metrics derived from the confusion matrix are presented in Appendix A and B, respectively.

## 2 Quantum cognition and deliberative decision making

Quantum cognition [34] is a theoretical framework developed to model decision-making and cognitive phe-
nomena that systematically violate the axioms of classical probability theory. Its motivation does not stem
from the assumption that the brain operates as a quantum physical system, but rather from the recogni-
tion that the mathematical structure of quantum probability [38, 39] provides a more general and flexible
language to describe contextual, sequential, and ambiguous reasoning processes. In particular, quantum cog-
nition adopts the formalism of Hilbert spaces and operators as an extension of classical probability based on
set membership and measure theory.
Historically, the quantum formalism emerged from the effort to understand radiation-matter interaction,
leading physicists to a probabilistic theory grounded in subspaces of a Hilbert space rather than in events
represented as subsets of a sample space. In this setting, probabilities are not assigned to mutually exclusive
events, but to projections onto subspaces, and the order in which questions are asked becomes operationally
relevant. Quantum cognition exploits this mathematical structure to model cognitive phenomena such as
context dependence, order effects, and interference, which are difficult or impossible to capture within a
classical probabilistic framework.
Within quantum cognition, the mental state of an agent is represented by a quantum state in a Hilbert
space. Questions, concepts, or evaluative categories are associated with Hermitian operators acting on this
space. A response to a given question, or a deliberative act, is modeled as a measurement of the corresponding
2

operator. As in quantum mechanics, the measurement process updates the mental state, projecting it onto
an eigenstate of the operator associated with the question. When successive questions correspond to non-
commuting operators, the final outcome depends on the order in which the questions are posed, naturally
accounting for experimentally observed order and context effects in human decision making.
A central aspect of this framework is the use of a non-commutative probability theory. In contrast to
classical probability, where joint distributions are always well defined, quantum probability admits observables
for which no joint probability distribution exists, implying that their outcomes cannot be meaningfully
assigned simultaneously, even in principle. This feature provides a principled way to describe incompatible
cognitive evaluations and competing interpretations of the same stimulus. Importantly, the expectation value
of an operator on the mental state represents a deliberative tendency, rather than a binary outcome, and can
be interpreted as the aggregate result of multiple potential responses.
In this work, we focus on a class of problems that we refer to as deliberative tasks. A deliberative task
arises when a decision maker is required to assign a binary label to a given case, such as guilty or innocent,
healthy or diseased, anomalous or ordinary, based on the evaluation of a collection of m decision elements.
Each element takes values in a finite and discrete abstract alphabet, and the final decision does not depend
in a decisive way on individual elements taken in isolation, but rather on the internal relations among them.
A defining feature of deliberative tasks is the intrinsically noisy and partially contradictory nature of
the labels. In realistic settings, cases that are apparently identical at the level of available information may
have been assigned opposite labels at different times, reflecting subjective judgment, contextual effects, or
incomplete knowledge. Under these conditions, a decision maker cannot rely on deterministic rules, but must
instead construct a coherent and compromise-based evaluative framework grounded in previously observed
cases.
Within this broad class, we are particularly interested in situations of hard deliberation. By this term we
denote deliberative tasks in which, in addition to the above features, the description of each decision element
must be reduced to a dichotomic representation, even when this is not the original form of the input, in
order to ensure the feasibility and effectiveness of the deliberative process. In such cases, the informational
content of the input is deliberately coarse-grained, and any meaningful decision must necessarily emerge from
relational and collective properties rather than from fine-grained features.
3
Outline of an Extreme Quantum Cognition Machine for deliberative tasks
In this section, we provide the outline of an EQCM (see Fig. 1), which is specifically designed to operate as
a quantum deliberator.
After suitable raw data preprocessing (see Sec. 4.1), the input to the system is transformed into a classical
vector z ∈{−∆, +∆}m, representing the dichotomic values of the m decision elements. The input vector
z is used to construct an initial mental state, represented by a density matrix ρ0 (see Sec. 4.2). This state
encodes the system's first impression of the input and provides the starting point for the deliberative process.
The state ρ0 is then evolved unitarily for a time τ (see Sec. 4.3) according to the von Neumann equation
under a Hamiltonian of the form
H = H0 + HI,
(1)
with [H0, HI] ̸= 0. The resulting state is given by
ρ(τ) = U(τ) ρ0 U †(τ),
(2)
with U(τ) = exp(−iHτ), and represents the outcome of a coherent quantum evolution driven by the internal
dynamics and its interaction with the input.
Here, H0 represents an input-independent component, corresponding to free and unconstrained internal
dynamics, while HI describes the interaction with the input. The latter term biases the evolution toward
a subspace that reflects the relational structure of the input vector z. From a dynamical perspective, this
evolution can be interpreted as a coherent quantum walk in the space of internal states, where the input-
dependent term HI selectively guides the exploration toward subspaces encoding the structure of the input.
In this sense, HI plays a role analogous to attention mechanisms in contemporary artificial intelligence models
[40], by shaping the internal dynamics in response to the input.
3

Figure 1. Schematic representation of the Extreme Quantum Cognition Machine. Classical inputs z = (z1, . . . , zm)T ,
obtained after preprocessing of raw data, are mapped into a maximum-entropy density matrix ρ0(z), representing the initial
mental state compatible with prescribed local expectation values. The state evolves unitarily under the Hamiltonian
H = H0 + HI(z), where H0 models unguided (free-thinking) dynamics and HI encodes input-dependent dynamical attention,
yielding ρ(z; τ). Expectation values of a fixed family of observables {Qk}M
k=1 define mental category features
fk(z) = Tr[Qkρ(z; τ)]. The final output (deliberative index) is obtained as a linear combination y = P
k wkfk(z), where the
weights wk are learned via ridge regression, while the quantum dynamical feature map remains fixed.
After the evolution time τ, the resulting state ρ(τ) is used to evaluate a deliberative observable
Ow =
X
k
wkQk,
(3)
where the operators Qk represent internal mental categories, and the real coefficients wk determine their
relative importance (see Sec. 7 for details about the spectral properties of Ow). The continuous deliberative
index is given by the expectation value
y = Tr[ρ(τ) Ow] .
(4)
Learning in the EQCM framework consists in determining the weights wk from data using a linear training
procedure, such as ridge regression (see Sec. 4.4), while quantum dynamics remains fixed. As a result, learning
in an EQCM does not modify the underlying quantum evolution, but produces a new deliberative operator
Ow, parametrized by the available mental categories and inferred from the training data. This operator
represents the deliberative category effectively learned by the system from the corpus of past cases and
encodes how internal evaluations are combined to produce the final decision.

## 4 Algorithmic implementation

In this section, we provide a detailed description of the algorithmic components underlying the EQCM
introduced in the previous section. The purpose is to make explicit how the abstract architecture outlined
above is concretely instantiated by specifying the individual stages of the processing pipeline while keeping
the overall structure modular.
4

4.1
Encoding of symbolic strings into classical feature vectors
In a hard deliberation setting, the raw input data appear in the form of a vector
s = (s1, s2, . . . , sm),

| where each decision element si takes values in a finite and discrete alphabet A = {a1, a2, . . . , a | A   | }. This |

situation is rather general since, even when the original data present a different structure, appropriate pre-
processing stages, such as discretization, thresholding or categorical encoding, can be applied to map the
input to this form.
In hard deliberation problems, however, retaining the full resolution of each decision element is neither
necessary nor desirable. Since the available information is intrinsically coarse-grained and the labels are noisy
and partially contradictory, encoding each possible symbol independently would mainly inject noise into the
model, increasing dimensionality without improving the quality of the deliberative inference. For this reason,
we adopt a minimal encoding strategy in which each decision element is mapped onto a binary variable. This
choice represents both the simplest and the most effective representation for hard deliberation tasks, striking
an optimal balance between expressive power and robustness.
The construction of such a binary encoding is guided by basic principles of information theory [41]. Given
a discrete source emitting symbols with empirical probabilities {p(a)}a∈A, the self-information associated
with a symbol a is defined as
I(a) = −log p(a),
while the Shannon entropy of the source is given by
H = −
X
a∈A
p(a) log p(a).
(5)
From this perspective, highly frequent symbols carry low self-information and form a largely uninformative
background, whereas rare symbols correspond to high self-information events and represent informative de-
viations from typical patterns.
Based on this observation, we partition the alphabet A into two disjoint bins, Af and Ar, containing
frequent and rare symbols respectively, chosen so as to be approximately equiprobable. The notion of frequent
or rare symbols is inferred from the labeled training set and requires some care, as discussed in Sec. 5. This
binning procedure effectively transforms the original symbolic source into a binary source with near-maximal
entropy.
As a consequence, information about the specific identity of individual symbols is deliberately
discarded, and the resulting encoded strings no longer carry information about the absolute frequency of rare
symbols.
In this representation, the informative content does not reside in the presence of individual rare symbols,
but rather in the correlations, alternations, and collective patterns formed by symbols belonging to the two
bins along the string. This shift of focus from symbol-level resolution to relational structure is a defining
feature of hard deliberation, where meaningful decisions must emerge from global patterns rather than from
isolated local features.
Within this binning scheme, each decision element answers a single binary question of the form: Is the
decision element associated with an informative (i.e. low-probability) outcome?
The resulting dichotomic
representation assigns a value ±∆, with ∆∈]0, 1], to each element according to
zi =
(
+∆,
si ∈Ar,
−∆,
si ∈Af,
yielding a classical feature vector z ∈{−∆, +∆}m that constitutes the minimal representation required for
the subsequent deliberative dynamics.
Importantly, this encoding admits a natural interpretation within the quantum cognition framework. The
binary question associated with each decision element corresponds to a conceptual evaluation, represented in
quantum cognition by an operator. In this perspective, the dichotomic value assigned to a decision element
should be interpreted as the expectation of the corresponding operator over many hypothetical measurement
instances. This interpretation aligns the classical preprocessing stage with the quantum formalism employed
in the subsequent stages of the EQCM, where deliberative outcomes are consistently expressed in terms of
expectation values.
5

4.2
Quantum state initialization from classical inputs
The next step of the processing pipeline consists in mapping the classical feature vector
z = (z1, z2, . . . , zm),
zk ∈{−∆, +∆},
into an initial quantum state ρ0 describing the system's mental state prior to the deliberative dynamics.
Conceptually, this transformation is analogous to the operation known as fuzzyfication in fuzzy inference
systems [42], where a crisp numerical input is mapped into a fuzzy set representing degrees of membership.
Within the quantum cognition framework, each component zk of the input vector is interpreted as the
effective outcome of a conceptual evaluation associated with a binary question, represented by an operator Ok.
In the present context, Ok corresponds to the question: Is the decision element associated with an informative
(i.e. low-probability) outcome? A projective measurement of Ok would induce a probabilistic collapse of the
mental state into one of its eigenstates. The quantity zk, however, is not interpreted as the outcome of a
single measurement, but rather as the expectation value of Ok over many hypothetical repetitions of the
same evaluative process under identical conditions. Accordingly, the initialization procedure is defined by
the constraints
zk = Tr[ρ0 Ok] ,
k = 1, . . . , m.
Given the nature of the encoding described in Sec. 4.1, and without loss of generality, we assume that the
operators {Ok} are mutually commuting,
[Ok, Ok′] = 0
∀k, k′,
so that they represent compatible evaluative variables. This allows us to choose a common eigenbasis and to
identify the operators Ok with Pauli operators acting on distinct degrees of freedom,
Ok ≡σ(k)
z ,
where σ(k)
z
acts nontrivially only on the k-th subsystem. The commutativity of these operators plays a crucial
role in ensuring that the encoding admits a simple and explicit representation (see Appendix A).
The initial mental state ρ0 is then determined as the quantum state that satisfies the expectation value
constraints
Tr
h
ρ0 σ(k)
z
i
= zk,
while at the same time maximizing the von Neumann entropy
S(ρ) = −Tr(ρ log ρ) .
(6)
It is important to emphasize that the von Neumann entropy quantifies the lack of information about the
quantum state of a system, playing a role analogous to that of Shannon entropy, which measures the uncer-
tainty associated with a classical information source. Maximizing S(ρ) under the above constraints selects
the least biased quantum state compatible with the available information.
The resulting constrained optimization problem admits a unique solution of Gibbs form (see Appendix A
for details). Owing to the commutativity of the operators σ(k)
z , the solution factorizes as a tensor product of
single-site density matrices,
ρ0 =
m
O
k=1
ρk,
ρk = 1
2 (I + zk σz) .
This explicit form of the encoding is made possible precisely by the compatibility of the evaluative operators,
and ensures that no additional correlations or biases are introduced beyond those dictated by the classical
input vector z.
From a conceptual standpoint, this choice of ρ0 provides a natural representation of the system's first
impression of the input data. The state is maximally unbiased except for the constraints imposed by the
observed expectation values, reflecting a situation in which the system has incorporated the available infor-
mation but has not yet developed higher-order correlations or contextual structure. Such correlations will
instead emerge dynamically during the subsequent coherent evolution, as described in the following section.
6

4.3
Quantum evolution and quantum-walk reservoir dynamics
The deliberative dynamics of an EQCM is governed by a Hamiltonian of the form
H = H0 + HI,
where the two contributions play conceptually distinct and complementary roles. While the specific choice of
these terms may in general depend on the task under consideration, one may reasonably expect that certain
selection strategies exhibit a broad degree of validity and can be regarded as largely task agnostic.
We begin by discussing the input-independent component H0. This term is intended to model what may
be described, in cognitive terms, as free mental dynamics, i.e. unconstrained associations among internal
categories, exploratory trajectories, and even paradoxical or seemingly irrelevant connections. Such dynamics
encompass what is commonly referred to as imagination or free thought. Although a faithful microscopic
model of these processes is clearly out of reach, insights from neuroscience suggest that healthy cognitive
systems operate close to a regime of self-organized criticality [43, 44, 45], in which the response function spans
a wide range of scales, and the system exhibits maximal sensitivity to external stimuli. Working near such
a critical regime allows the system to efficiently explore a rich internal state space and to flexibly integrate
new information.
Within this perspective, we consider two complementary strategies for modeling H0. The first consists in
choosing H0 as a random Hermitian matrix with real entries drawn from a Gaussian distribution with zero
mean and fixed variance (i.e. random matrices belonging to the Gaussian Orthogonal Ensemble) [46]. This
choice generates a highly mixing and irregular quantum dynamics, providing a generic source of complex
internal evolution. Such an approach naturally aligns with the philosophy of extreme learning and reservoir
computing, where a fixed, randomly initialized dynamical system is used to generate a high-dimensional
feature space [47], and learning is confined to a linear readout layer. In this sense, a random H0 can be
viewed as the quantum counterpart of classical random reservoirs widely employed in machine learning.
The main limitation of this strategy lies in its implementability on current quantum hardware. While
random Hamiltonians are conceptually simple and effective from a modeling standpoint, their faithful real-
ization typically requires completely nonlocal interactions and fine-grained control, which are not yet readily
available in near-term quantum devices. As a consequence, this approach is better suited to classical simu-
lations or to future generations of quantum hardware with fewer architectural constraints.
A second more hardware-friendly strategy is to model H0 using structured Hamiltonians, such as Ising-
type models with random couplings and local fields, tuned to operate in the vicinity of a quantum critical
point or in a chaotic regime [48].
Systems near criticality naturally display long-range correlations and
enhanced susceptibility, thereby capturing, at least qualitatively, key features associated with self-organized
criticality and free associative dynamics. Importantly, Ising-like Hamiltonians with tunable parameters are
directly compatible with several existing quantum computing platforms, making this approach particularly
appealing from an experimental perspective. While the two strategies differ in their practical feasibility, it
is reasonable to expect that, as quantum hardware matures, the distinction between them will become less
relevant and both may eventually be implemented on physical quantum devices.
We now turn to the input-dependent interaction term HI, whose role is to bias the free dynamics generated
by H0 in accordance with the specific input under consideration. As discussed earlier, HI acts as a form
of dynamical attention, ensuring that the internal evolution remains informed by the structure of the input
pattern. Although the detailed form of HI may be task dependent, a simple and effective choice capturing
the essential features of this mechanism is given by
HI = −g1
X
k
zk σ(k)
z
−g2
X
i>j
zizj σ(i)
z σ(j)
z ,
(7)
where g1 and g2 are non-negative coupling constants controlling the relative strength of local and pairwise
contributions.
The physical interpretation of this interaction becomes transparent at a mean-field level. The first term
ensures that, during the evolution, the sign of the expectation value ⟨σ(k)
z ⟩tends to align with the sign of the
corresponding input component zk, thereby preserving information about individual decision elements. The
second term enforces a similar alignment at the level of correlations, biasing the expectation values ⟨σ(i)
z σ(j)
z ⟩
7

to reflect the sign of the products zizj. In this way, the interaction Hamiltonian encodes not only the local
structure of the input, but also its pairwise relational features.
As a result, the combined dynamics generated by H0 and HI realizes a coherent quantum walk in which
free exploration of the internal state space is continuously modulated by the structure of the input pattern.
This mechanism allows the system to internalize correlations present in the data and to ensure that subsequent
deliberative evaluations remain sensitive to the relational organization of the decision elements.
4.4
Linear readout and training procedure
The final stage of the EQCM consists in the linear readout and training procedure. At this level, all learning is
confined to a linear model acting on features generated by the fixed quantum dynamics, while the Hamiltonian
parameters and the evolution time remain unchanged.
Given the evolved state ρ(τ), the deliberative index is defined as the expectation value
y = Tr[ρ(τ) Ow] =
X
k
wk Tr[ρ(τ) Qk] ≡w · x,
(8)
where Ow = P
k wkQk is the deliberative operator introduced in Sec. 3, and the quantities
xk = Tr[ρ(τ) Qk]
constitute the components of a classical feature vector x generated by the quantum evolution.
Thus, each input pattern, labeled with a dichotomic target label t ∈{t+, t−} representing the desired
deliberative outcome, produces a feature vector x. Collecting the feature vectors and the expected deliberative
outcomes over the available dataset defines a training set {(x(µ), t(µ))}N
µ=1, which is used to determine the
optimal weights w by minimizing a regularized quadratic loss function. Specifically, the weights are obtained
via ridge regression by solving a convex optimization problem.
To make the optimization procedure explicit, we introduce the training data matrix X and the target
vector t. Given N training samples with feature vectors x(µ) ∈RM and target labels t(µ) ∈R, we define the
design matrix X ∈RN×M with entries
Xµi = x(µ)
i
,
(9)
and the target vector t = (t(1), . . . , t(N))T.
The ridge regression problem [49], written in matrix form, amounts to minimizing the regularized quadratic
loss
L(w) = ∥Xw −t∥2
2 + λ∥w∥2
2,
(10)
where λ > 0 controls the trade-off between data fitting and model complexity. The regularization strength
λ plays the role of a hyperparameter of the model, along with the evolution time τ, the coupling constants
entering HI, and the fixed parameters defining the Hamiltonian dynamics. Setting the gradient of L(w) with
respect to w equal to zero yields the normal equations
(XTX + λI)w = XTt,
(11)
whose unique solution is
w = (XTX + λI)−1XTt.
(12)
Because the loss function is strictly convex for λ > 0, the latter represents the unique global minimum
of the optimization problem. This renders the training procedure computationally efficient, robust to noise
and label fluctuations, and intrinsically insensitive to initialization, in contrast with iterative and non-convex
learning schemes commonly employed in deep neural networks.
From a computational perspective, this linear training strategy scales favorably with the size of the
dataset and the feature dimension, and requires significantly reduced training times compared to gradient-
based methods. These characteristics make the architecture particularly well suited for scenarios in which
rapid retraining, online updates, or integration within agent-based learning loops are required.
An important aspect of the learning outcome concerns the interpretation of the continuous index y. In
deliberative tasks with noisy and partially contradictory labels, the nominal targets t± are typically followed
8

with a nonzero dispersion. After successful training, one expects the values of y evaluated on inputs labeled by
t+ (t−) to be distributed around t+ (t−), with a variance reflecting the intrinsic ambiguity and inconsistency
of the deliberative process. When the model captures the relevant structure of the task, the two resulting
distributions exhibit negligible overlap. Conversely, a significant overlap signals inadequate learning, which
may arise either from a suboptimal encoding of the inputs or from intrinsic difficulties associated with the
task itself. A more detailed analysis of these effects is deferred to the discussion of the numerical results (Sec.
5 and 6).
Because the output of the model is a real-valued deliberative index, a sharp decision requires the adoption
of an explicit decision strategy. In this work, we consider the simple choice of assigning the predicted label
according to the sign of y, while noting that alternative and potentially more sophisticated decision rules may
also be employed. In this framework, model performance is naturally quantified using classification metrics
derived from the confusion matrix, including false positives, false negatives, accuracy, and balanced accuracy.
These metrics will be employed throughout the remainder of this work.
5
Linguistic benchmark and performance analysis
In this section we assess the proposed EQCM architecture on two symbolic classification tasks designed to
exemplify the notion of hard deliberation introduced in Sec. 2. Although both tasks are formulated in a
linguistic setting, they are not intended as benchmarks for language recognition per se. Rather, they serve
as controlled and interpretable testbeds for deliberative decision making under conditions of reduced local
information, noisy labels, and intrinsically relational structure.
In both tasks, the input consists of fixed-length symbolic strings, and the objective is to assign a binary
label to each input.
Crucially, the decision cannot be inferred from the presence of specific symbols at
individual positions, but must instead emerge from global patterns and correlations across the entire string.
This feature places the tasks squarely within the class of hard deliberation problems, where meaningful
decisions arise from collective structure rather than from isolated decision elements.
The first task (Task 1) consists in discriminating Italian words from random seven-letter strings. While
seemingly simpler, this task remains deliberative in nature due to the severe reduction of the input represen-
tation and the absence of explicit symbolic information at the local level. Successful classification therefore
requires the identification of global structural patterns rather than the detection of isolated symbols.
The second task (Task 2) consists in discriminating seven-letter words drawn from Italian and English
dictionaries. This task represents a form of fine-grained deliberation, as the two classes share comparable
statistical properties and overlapping local features, while differing subtly in their global relational structure.
In both cases, the original symbolic information is deliberately compressed through a hard encoding
strategy, enforcing a dichotomic representation of each decision element. As a consequence, the post-processed
input no longer carries explicit information about individual symbols, and successful classification must rely
on the collective organization of the representation and on the correlations preserved by the encoding. This
reduction is a defining feature of hard deliberation, where the system must operate under conditions of
information scarcity and partial ambiguity.
Throughout this section, the quantum reservoir dynamics is generated using a task-agnostic internal
Hamiltonian H0, drawn from the Gaussian Orthogonal Ensemble (GOE), possibly accompanied by the dy-
namical attention term HI.
This choice reflects the extreme learning philosophy adopted in this work,
whereby the internal dynamics is fixed and affected by a random contribution, while learning is confined to a
linear readout. The use of a random H0 emphasizes that the observed deliberative performance does not rely
on task-specific fine-tuning, but rather on the interaction between the encoded input, the quantum evolution,
and the learned readout.
Taken together, these tasks provide paradigmatic examples of hard deliberation problems that transcend
the specific linguistic realization considered here. Similar conditions arise in a wide range of decision-making
scenarios, including symbolic inference, anomaly detection, biological sequence analysis, and diagnostic tasks,
where decisions must be formed from globally structured yet locally impoverished data. The analysis pre-
sented below is therefore intended to highlight general mechanisms and principles underlying quantum de-
liberative processing, rather than task-specific optimization.
9

5.1
Label-aware and task-informed encoding strategies
Before analyzing the two deliberative tasks in detail, it is useful to further clarify the notion of rare and
frequent symbols introduced in Sec. 4.1, and to discuss how this notion should be operationally defined in the
presence of labeled data. While the discussion is of general relevance, it naturally finds a clear and intuitive
illustration in the concrete tasks considered here.
The maximum-entropy two-bin encoding strategy requires an estimate of the empirical frequencies of the
symbols in the underlying alphabet. In practice, this estimation can be carried out following two distinct
approaches. A first possibility is to infer symbol frequencies from the entire training set, independently of
the associated labels. A second possibility is to restrict the frequency analysis to a subset of the training
data with a fixed deliberative label. As we argue below, the choice between these strategies plays a crucial
role in determining the effectiveness of the encoding and, consequently, the overall deliberative performance.
If the symbolic strings to be classified are generated by a single information source characterized by a
well-defined emission probability for each symbol, then acquiring statistics over the entire training set is a
consistent and natural choice. In this case, the notion of rarity is globally meaningful, and the resulting
two-bin encoding provides a faithful coarse-grained representation of the underlying source.
The situation changes qualitatively when the data are produced by two distinct sources with different
emission statistics, as is the case for strings drawn from different natural languages or from structured
versus random processes. In such scenarios, pooling together samples from both classes to estimate symbol
frequencies effectively reconstructs a fictitious source, whose emission probabilities are a distorted version of
the original ones. The resulting notion of rarity no longer reflects the statistics of either source and can lead
to a severe degradation of the informative content retained by the encoding.
To avoid this issue, the frequency analysis must be performed in a label-aware manner, restricting the
estimation to training samples associated with a fixed deliberative label.
This procedure preserves the
statistical structure of one of the underlying sources and allows the system to discriminate the alternative
class by contrast. Importantly, either label can be chosen as the reference for the encoding, leading to two
inequivalent label-aware representations. In general, these choices do not yield identical performance, and
one of them typically proves more effective.
This asymmetry admits a natural interpretation within a deliberative framework. A label-aware encoding
can be viewed as being constructed by an implicit expert that is highly familiar with one class of patterns and
evaluates other inputs relative to this internal reference. Such an expert-based representation is a common
feature of deliberative processes, where decisions are often formed by comparison with a well-established
mental scenario rather than by symmetric treatment of all alternatives.
The considerations above are not specific to the linguistic examples discussed here, but reflect a general
feature of hard deliberation tasks involving multiple information sources. Whenever labels correspond to
distinct generative processes, a label-aware definition of rarity is necessary to prevent the loss of discriminative
information induced by excessive coarse graining.
In addition to label-aware encodings, one may also consider task-informed encoding strategies, where the
coarse graining of the alphabet is guided by structural knowledge about the nature of the task itself. In
the present linguistic setting, a natural example is the consonant-vowel encoding, which partitions letters
according to their phonological role. From a linguistic perspective, consonants and vowels play distinct func-
tional roles in syllable structure and lexical organization, and their distribution is shaped by articulatory
constraints, perceptual discriminability, and efficiency principles governing human communication. For in-
stance, frequent words tend to be shorter, and phonotactic regularities constrain permissible sound sequences
in ways that reflect both production and recognition constraints [50, 51, 52].
Such a task-informed encoding incorporates prior structural insight into the generative process underlying
the data, and therefore may enhance discriminative performance when this structural knowledge is relevant.
Importantly, the consonant-vowel partition can also be recovered, in principle, within the maximum-entropy
two-bin framework described above, when the empirical statistics of the labeled training set reflect these
deeper phonological regularities. In this sense, the two-bin label-aware procedure provides a data-driven
mechanism capable of reproducing meaningful structural partitions even in the absence of explicit prior
knowledge.
More generally, whenever domain-specific structural information is available, incorporating it at the en-
coding stage can improve performance.
Conversely, when such knowledge is not directly accessible, the
10

label-aware maximum-entropy binning offers a principled and model-agnostic alternative for extracting la-
tent structural distinctions from data.
The interplay between these two perspectives will be illustrated
concretely in the tasks analyzed below.
5.2
Task 1: Deliberative discrimination between Italian words and random strings
For Task 1, we consider the problem of discriminating Italian seven-letter words from random seven-letter
strings. Inputs drawn from the Italian dictionary are assigned label t+ = +0.5, whereas randomly generated
strings are assigned label t−= −0.5. The training set is balanced and consists of 150 samples per class; the
test set contains 40 samples per class.
Italian lexical data are obtained from a standard computational dictionary and filtered according to the
following criteria: fixed length equal to seven characters, absence of hyphens and apostrophes, and lowercase
initial character.
This yields a pool of 10912 admissible Italian seven-letter words.
Random strings are
generated by sampling uniformly and independently from the 26-letter lowercase Latin alphabet, thereby
ensuring the absence of lexical or phonological structure beyond trivial uniform statistics.
All words are represented over a fixed discrete alphabet
A = {a, `a, b, c, d, e,`e, ´e, f, g, h, i,`i, j, k, l, m, n, o,`o, p, q, r, s, t, u,`u, v, w, x, y, z},
where accented vowels are treated as distinct symbols when present in the source data.
In the consonant-vowel encoding adopted here, the alphabet is partitioned into two phonological classes.
The vowel set is defined as
V = {a,`a, e,`e, ´e, i,`i, o,`o, u,`u, j, w},
while the consonant set is C = A \ V.
The inclusion of the semivowels j and w in V reflects their phonological role. In many linguistic contexts,
these symbols behave as glides and share articulatory and acoustic properties with vowels, contributing to
syllabic structure and vowel-like transitions. Treating them within the vowel class is therefore consistent with
a coarse-grained phonological partition aligned with articulatory similarity.
Before encoding, each word undergoes a tokenization step, defined as the ordered decomposition of the
string into its constituent characters:
s = (s1, s2, . . . , s7).
For instance, the Italian word abbagli is tokenized as
(a, b, b, a, g, l, i).
Each letter plays the role of a decision element, which is then mapped to a dichotomic value according to
zk =
(
+1
if sk ∈C,
−1
if sk ∈V.
Applying this rule to abbagli yields
z = (−1, +1, +1, −1, +1, +1, −1),
since a, i ∈V and b, g, l ∈C.
The consonant-vowel partition underlying this mapping is not arbitrary. In Italian, vowels are statistically
more frequent and form a relatively uniform background component of words, while consonants tend to
carry stronger discriminative structure through combinatorial constraints and positional correlations. From
an information-theoretic perspective, vowels therefore behave as higher-probability (lower self-information)
symbols, whereas consonants act as relatively rarer and more informative events.
The resulting binary vectors z ∈{−1, +1}7 constitute the classical inputs to the quantum initialization
stage described in Sec. 4.2. In this task-informed encoding, phonological structure provides an inductive bias
aligned with statistical regularities of the language, while remaining compatible with the general two-bin
maximum-entropy framework introduced earlier.
11

Once the binary encoding z ∈{−1, +1}7 is obtained, the input is mapped to an initial quantum state
ρ0(z) and evolved unitarily up to time τ, yielding ρ(τ; z). From this state we construct a real-valued feature
vector whose components are expectation values of a fixed set of Hermitian operators {Qk}.
In the present implementation, the operator family includes local single-qubit observables and short-range
correlators of increasing order. More precisely, the feature vector contains:
(i) all single-site expectation values
⟨σ(k)
x ⟩,
⟨σ(k)
y ⟩,
⟨σ(k)
z ⟩,
k = 1, . . . , 7;
(ii) nearest-neighbour two-body correlators
⟨σ(k)
α σ(k+1)
α
⟩,
α ∈{x, y, z},
k = 1, . . . , 6;
(iii) higher-order longitudinal correlators of the form
⟨σ(k)
z σ(k+1)
z
· · · σ(k+r)
z
⟩,
with r = 2, . . . , 6 and k chosen so that the support remains within the seven-qubit register;
(iv) the expectation value of the identity operator on the full Hilbert space,
⟨I⟩= Tr
(
ρ(τ; z) I
)
= 1,
which is included as the final component of the feature vector, thus adding a constant unit feature that plays
the role of a bias term in the linear readout.
Collecting all these expectation values defines a feature vector
x(z) =
(⟨Q1⟩, . . . , ⟨QM⟩
)
∈RM,
where each component is given by
⟨Qk⟩= Tr
(
ρ(τ; z) Qk
)
.
Once the feature vector x(z) is calculated for each input in the training set, the weights w are obtained
by ridge regression, as detailed in Sec. 4.4. In this way, learning selects the optimal linear combination of
internal categories, Qk, defining an effective deliberative operator Ow, whose expectation value yields the
continuous deliberative index y = w · x.
A sharp decision is obtained from the continuous index y through a simple thresholding strategy, assigning
a string to the Italian class if y > 0 and to the random class if y < 0, i.e. according to the value of sign(y).
While more refined decision criteria could in principle be adopted, their discussion is not essential for the
purposes of the present work.
Once the weights are identified and the system is trained, its performance is evaluated on both the training
and test sets using classification metrics derived from the confusion matrix.
For a binary classification problem, performance is naturally assessed in terms of the confusion matrix
[53, 54]. Denoting by the positive class the Italian words and by the negative class the random strings,
each prediction falls into one of four categories: true positives (TP), false negatives (FN), false positives
(FP), and true negatives (TN). Here TP counts Italian words correctly classified as Italian, FN Italian words
misclassified as random, FP random strings incorrectly assigned to the Italian class, and TN random strings
correctly classified as random.
From these quantities we derive the performance metrics used throughout the present work (see Appendix
B for details). The accuracy is defined as
Accuracy =
TP + TN
TP + TN + FP + FN,
(13)
and measures the overall fraction of correctly classified samples. The balanced accuracy is given by
BA = 1
2
(
TP
TP + FN +
TN
TN + FP
)
,
(14)
12

and averages the recall over the two classes, providing a more informative metric when class distributions are
unbalanced.
In addition, we consider class-conditional precision measures. For the Italian class,
PrecisionIT =
TP
TP + FP,
(15)
while for the random class,
PrecisionRND =
TN
TN + FN.
(16)
These metrics provide complementary information on the reliability of positive and negative predictions,
respectively. In what follows, model performance on both training and test sets will be summarized in terms
of these quantities, allowing consistent comparison across encoding strategies and dynamical parameters.
The results for Task 1 are summarized in Fig. 2. We begin with the regime in which dynamical attention
is active (g1 ̸= 0, g2 ̸= 0). In this setting, the learned weights exhibit a clear structural selectivity (see panel
(a)). Indeed, significant amplitudes concentrate on single-site observables and nearest-neighbour two-qubit
correlators, while higher-order longitudinal correlators remain suppressed. This indicates that the interaction
term HI effectively biases the dynamics toward local two-letter structures, reducing the effective hypothesis
space explored by the linear readout.
This structural sparsification translates into a clear statistical separation of the continuous delibera-
tive index y for the two classes (see panels (b) and (c)).
On the training set (panel (b)), the model
achieves Accuracy = 0.9567 and BA = 0.9567, with class-conditional precisions PrecisionIT = 0.9202 and
PrecisionRND = 1.000. Importantly, the performance remains stable on unseen data (panel (c)), with test
balanced accuracy BA = 0.9625, indicating that the learned operator Ow captures genuinely discriminative
structure rather than overfitting the training set.
When the attention mechanism is switched off (g1 = g2 = 0), while keeping all other hyperparameters
unchanged, the learned weights spread across a broader set of internal categories (see panel (d)), including
higher-order correlators. This broader activation of features is accompanied by a mild but systematic degra-
dation of performance, as reflected by a reduction of the training accuracy to 0.9367 and of the test accuracy
to 0.9000. Moreover, the increased overlap between the class-conditional distributions of y (see panels (e)
and (f)) reflects a reduced discriminative margin.
Taken together, these results show that dynamical attention acts as an inductive bias at the level of the
quantum evolution, guiding the feature embedding toward task-relevant local correlations. This bias improves
both selectivity and generalization, as quantified by the metrics derived by the confusion matrix.
Overall, these results demonstrate that the proposed EQCM architecture is capable of discriminating
Italian words from random strings with high accuracy and stable generalization. The attention mechanism
is not a merely aesthetic addition but plays a structurally relevant role, acting as a dynamical inductive bias
that constrains the quantum evolution toward task-relevant local correlations.
A distinctive feature of the model is the emergence of a continuous deliberative index y whose class-
conditional distributions concentrate around the target values with different variances. In the label-aware
setting (equivalent to the task-aware setting considered for Task 1), where the notion of rarity is calibrated
with respect to one class (i.e.
the set of Italian words), the corresponding distribution exhibits reduced
dispersion, while the complementary class (i.e. the set of random strings) is recognized primarily by contrast,
leading to a broader spread. This asymmetry reflects the underlying deliberative mechanism rather than an
artifact of the linear readout.
Importantly, with dynamical attention active, the model produces no false negatives on either the training
or the test set, meaning that Italian words are never misclassified as random strings.
Misclassifications
occur only in the opposite direction, where a small fraction of random strings are classified as Italian. This
asymmetric error structure is consistent with the task-informed encoding and indicates a conservative decision
boundary biased toward preserving the structured class. When attention is switched off, this property is lost
and errors become more symmetrically distributed.
These observations collectively support the interpretation of dynamical attention as a physically grounded
mechanism that enhances selectivity, stabilizes the discriminative index, and improves generalization in hard
deliberative tasks.
13

Figure 2. Performance of the EQCM architecture on Task 1 (Italian vs random strings) with and without dynamical
attention.
Panels (a)-(c) correspond to the setting σ = 0.1, τ = 10, λ = 2 × 10−3, g1 = 0.1, g2 = 0.4, where σ is the variance of the
real-valued GOE Hamiltonian H0 (zero mean), τ the dimensionless evolution time, and g1,2 the coupling strengths controlling
the interaction Hamiltonian HI. In this regime dynamical attention is active. Panel (a) shows the learned weights wk: only
categories involving single-qubit observables and nearest-neighbour two-qubit correlators acquire significant amplitudes,
indicating that attention effectively restricts learning to local two-letter structures. Panels (b) and (c) display the distribution
of the continuous deliberative index y for the training and test sets, respectively, with the corresponding confusion matrices
shown as insets. For the training set, accuracy and balanced accuracy are both 0.9567; for the test set, accuracy and balanced
accuracy are 0.9625, confirming excellent generalization.
Panels (d)-(f) are obtained with identical hyperparameters but with g1 = g2 = 0, i.e. with attention switched off. In this case
(d) shows that weights are distributed over a broader set of internal categories, including higher-order correlators. The
corresponding histograms (e) and (f) reveal a moderate degradation of performance (training accuracy 0.9367, test accuracy
0.9000), indicating that dynamical attention enhances selectivity and improves generalization by biasing the dynamics toward
task-relevant local structures.
14

5.3
Task 2: Deliberative discrimination between Italian and English words
In the second task, the architecture is required to discriminate between Italian and English seven-letter words
extracted from the respective computational dictionaries under the same filtering criteria adopted in Task 1
(fixed length equal to seven characters, lowercase initial letter, no hyphens or apostrophes). The resulting
pools contain 10 912 admissible Italian words and 11 968 English words. From these, we construct balanced
datasets consisting of 150 samples per class for training (300 total inputs) and 40 samples per class for testing
(80 total inputs), as done in Task 1.
In contrast to Task 1, both classes now possess genuine lexical and phonological structure and differ only
in their statistical organization. The problem is therefore intrinsically more demanding, as discrimination
must rely on subtle structural regularities rather than on the mere presence or absence of linguistic coherence.
We compare two encoding strategies.
The first strategy coincides with the consonant-vowel partition introduced in Task 1. The alphabet A
is divided into a vowel set V (including accented vowels and semivowels) and its complement C = A \ V.
Each tokenized word is mapped to a binary string z ∈{−1, +1}7 according to the same rule as before. This
encoding is task-aware and reflects a coarse phonological prior.
The second strategy is a label-aware encoding based on two maximum-entropy buckets constructed from
the empirical letter frequencies of the Italian training subset only. The encoding is obtained by collecting
in the set Wtrain
IT
the Italian words in the training set. After tokenization into individual characters, the
empirical frequency distribution p(ℓ) over ℓ∈A is obtained. The letters are sorted in decreasing order of
frequency, and a split index is selected so that the cumulative probability of the first group is as close as
possible to 1/2, thereby producing two buckets with approximately equal total probability. This construction
maximizes the Shannon entropy [41] of the induced binary partition under the constraint of label awareness.
In practice, orthographic variants corresponding to the same phoneme, when present in Wtrain
IT
(e.g., o
and `o, a and`a), are merged prior to the entropy-based split, so as to avoid artificial fragmentation of the
empirical statistics. After aggregation, for instance, the effective frequency of the letter o is obtained as
p(o) + p(`o) ≃0.06095 + 0.00952 = 0.07048,
while the empirical frequency of n is given by
p(n) ≃0.06857.
Since p(o) + p(`o) > p(n), the letter o (together with`o) precedes n in the frequency-based ranking. As a
consequence, we get the high-frequency bucket
Af = {a,`a, i, t, e, o,`o},
with empirical probability p(Af) ≈0.52, while the rare-letter bucket Ar = A \ Af carries the complementary
probability. We deliberately do not include accented variants of i and e in Af, as they are absent from the
Italian training subset ( Wtrain
IT
) used to estimate the empirical frequencies. Although, on linguistic grounds,
such letters could be grouped with their unaccented counterparts, analogously to the aggregation performed
for o and`o, we retain the purely data-driven partition of the alphabet A in order to assess the robustness of the
architecture under encodings inferred exclusively from finite-sample statistics, without heuristic corrections
beyond entropy maximization.
Interestingly, Af contains almost all principal vowels (with the exception of u), together with the consonant
t, reflecting the dominant role of vocalic structure and highly recurrent consonantal patterns in the Italian
training subset. In this sense, the resulting partition can be viewed as a data-driven approximation of the
consonant-vowel encoding introduced in Task 1. Once the partition A = Af ∪Ar has been defined, each letter
in a word is then encoded by assigning dichotomic values according to membership in the frequent bucket
versus its complement, and the deliberative pipeline proceeds exactly as in Task 1.
In principle, one could construct analogous buckets using the English training subset or combine frequency
information from both classes. We have explored these alternatives, which, however, present low performance.
Indeed, since the two classes are generated from sources with distinct letter-frequency statistics, the encoding
must be constructed from a label-homogeneous training subset. Combining frequencies from both classes
produces a blurred empirical distribution in which class-specific statistical imbalances are partially degraded,
15

thereby reducing discriminative information. Consistently with the inductive-bias perspective developed in
the previous sections, we calibrate the encoding with respect to a reference class (i.e., that of the Italian
words), so that discrimination emerges through contrast against a competing structure. We have further
verified that the encoding calibrated on Italian statistics yields better performance than the one derived from
the English subset, reflecting a closer alignment with language-agnostic phonological constraints and with
general motor-articulatory principles underlying speech production.
Having defined the data set and the two encoding strategies, we now turn to the analysis of the performance
of the deliberative system, as summarized in Fig. 3.
Our discussion starts with the performance analysis, reported in panels (a)-(c), of the consonant-vowel
encoding already introduced in Task 1. Panel (a), in particular, shows the learned weights wk with dynamical
attention active. As in the previous task, the weights concentrate on a restricted subset of internal categories,
indicating that the model selects a structured and parsimonious combination of observables.
The training-set performance, summarized in panel (b), is high and well balanced across classes, with
Accuracy = 0.9600 and BA = 0.9600.
The class-conditional precisions are PrecisionIT = 0.9259 and
PrecisionENG = 1.0000, indicating that English words are never misclassified as Italian on the training
set, while a small fraction of Italian words is assigned to the English class.
On the test set (panel (c)), the performance remains essentially unchanged, with Accuracy = 0.9625 and
BA = 0.9625, confirming stable generalization across languages. The overlap between the class-conditional
distributions of the deliberative index y remains limited, and the confusion matrix shows only one false
negative and two false positives. Overall, the consonant-vowel encoding provides a robust and transferable
representation capable of capturing discriminative regularities shared across distinct structured languages.
Panels (d)-(f) report the results obtained with the data-driven two-bucket maximum-entropy encoding
calibrated on the Italian training subset. In particular, panel (d) displays the distribution of the learned
weights with the dynamical attention active. Despite a qualitative similarity with the distribution shown
in panel (a), the weights associated with two internal categories are markedly amplified, indicating their
increased relevance in building the deliberative index y. A direct comparison between panels (a) and (d),
therefore, highlights the role of the encoding strategy in modulating the relative importance of internal
categories in task learning.
On the training set (panel (e)), the performance remains high, with Accuracy = 0.9533 and BA = 0.9533.
The class-conditional precisions are PrecisionIT = 0.9308 and PrecisionENG = 0.9789, indicating that the
model successfully adapts to the empirical statistics encoded in the buckets.
However, on the test set (panel (f)), the performance decreases to Accuracy = 0.8250 and BA = 0.8250.
The increased overlap between the class-conditional distributions of y is reflected in a larger number of both
false positives and false negatives, signaling a reduction of the discriminative margin and weaker generaliza-
tion.
The degradation observed for the maximum-entropy encoding can be traced back to the deliberate choice
of constructing the buckets strictly from finite-sample empirical frequencies, without incorporating linguistic
corrections for accented vowels not present in the Italian training subset. While such letters could be grouped
with their unaccented counterparts on phonological grounds, their exclusion induces a sample-dependent
distortion of the vowel structure encoded in the frequent bucket.
This distortion acts as an effective source of encoding noise. On the training set, the regression stage
compensates for this imperfection, preserving a high classification accuracy. On unseen data, however, the
misalignment between the learned partition and the underlying phonological regularities reduces the stability
of the feature embedding and primarily affects generalization performance.
These results highlight two complementary aspects of the proposed architecture. First, the EQCM frame-
work is capable of discriminating between Italian and English words with high accuracy under both encoding
strategies. Second, encodings that better reflect structurally meaningful and language-agnostic phonological
constraints yield superior robustness and transferability, whereas purely data-driven partitions inferred from
limited samples may introduce noise that selectively impacts generalization.
6
Hardware-compatible quantum deliberation systems
In order to assess the concrete implementability of the quantum deliberation paradigm on current quantum
hardware, we reformulate the internal dynamics in a form compatible with the connectivity constraints of
16

Figure 3. Performance of the EQCM architecture on Task 2 (Italian vs English words) with dynamical attention active and
identical hyperparameters as in Fig. 2 (σ = 0.1, τ = 10, λ = 2 × 10−3, g1 = 0.1, g2 = 0.4).
Panels (a)-(c) correspond to the consonant-vowel encoding already employed in Task 1. Panel (a) shows the learned weights
wk, which concentrate on a restricted subset of internal categories. The corresponding training-set performance, shown in
panel (b), yields Accuracy = 0.9600 and BA = 0.9600, with PrecisionIT = 0.9259 and PrecisionENG = 1.000. On the test set
(panel (c)), the model achieves Accuracy = 0.9625 and BA = 0.9625, confirming stable generalization across languages.
Panels (d)-(f) report the results obtained using a two-bucket maximum-entropy encoding. In this case, the buckets are
constructed in a label-aware fashion by estimating letter frequencies from the Italian portion of the training set and
partitioning the alphabet accordingly. Panel (d) displays the corresponding learned weights, while panels (e) and (f) show the
training and test performance, respectively. The training set yields Accuracy = 0.9533 and BA = 0.9533, with
PrecisionIT = 0.9308 and PrecisionENG = 0.9789. On the test set, the performance decreases to Accuracy = 0.8250 and
BA = 0.8250, reflecting increased overlap between the class-conditional distributions of the deliberative index y.
These results indicate that while both encodings allow the architecture to discriminate between Italian and English words with
high training accuracy, the consonant-vowel partition provides superior robustness and generalization for this task. The
label-aware maximum-entropy buckets, being constructed from empirical letter frequencies estimated on a finite Italian
training subset of 150 words, inevitably reflect a sample-dependent approximation of the true dictionary-level statistics. As a
consequence, the resulting frequent-symbol bucket may encode a slightly distorted version of the underlying Italian
distribution, which reduces its transferability when confronted with a competing structured language such as English.
17

near-term devices. Present-day NISQ architectures typically allow only local two-qubit interactions dictated
by the physical layout of the qubits (linear chains or low-dimensional lattices). It is therefore natural to
restrict the Hamiltonian to one- and two-body terms acting on nearest neighbours.
With these motivations, we consider a chain of N = 7 qubits, consistently with Task 2, which consists
in the binary classification of seven-letter Italian and English words using the consonant-vowel encoding
introduced above. For an input vector z = (z1, . . . , zN) produced by such encoding, the total Hamiltonian is
written as
H(z; g1, g2) = H0 + HI(z; g1, g2),
(17)
where the free part is given by
H0 = J
N−1
X
i=1
σ(i)
z σ(i+1)
z

+ Bz
N
X
i=1
σ(i)
z
+ Bx
N
X
i=1
σ(i)
x ,
(18)
and the attention contribution reads
HI(z; g1, g2) = −g1
N
X
i=1
zi σ(i)
z
−g2
N−1
X
i=1
zizi+1 σ(i)
z σ(i+1)
z
.
(19)
The free Hamiltonian H0 corresponds to a transverse- and longitudinal-field Ising chain, which can be
tuned in a non-integrable regime by appropriately selecting the parameters J, Bx and Bz. The nearest-
neighbour σ(i)
z σ(i+1)
z
couplings and the single-qubit fields σ(i)
z
and σ(i)
x
are directly compatible with hardware
supporting local interactions and arbitrary single-qubit rotations.
The choice of a non-integrable regime
is essential in order to generate non-trivial correlations and entanglement during the exploratory phase,
thereby inducing a highly nonlinear feature map from the classical input to the final quantum state. Once
the validity of this assumption is guaranteed, no long-range couplings or multi-qubit interactions beyond
two-body nearest-neighbour terms are required.
The attention term is constructed according to the same locality principle. The first contribution mod-
ulates the local longitudinal fields proportionally to the encoded input components zi, while the second
modulates the nearest-neighbour couplings through products zizi+1. Both terms preserve strict locality and
can therefore be implemented without introducing non-native connectivity overhead. In this formulation, the
entire Hamiltonian consists exclusively of one- and two-body operators between adjacent qubits, making it
directly compatible with present-day architectures.
After unitary evolution for a time τ, the state ρ(z; τ) is mapped to a classical feature vector through
expectation values of local and nearest-neighbour observables. Specifically, the feature vector includes the
single-site averages ⟨σ(k)
x ⟩, ⟨σ(k)
y ⟩, and ⟨σ(k)
z ⟩for k = 1, . . . , 7, together with the nearest-neighbour correlators
⟨σ(k)
x σ(k+1)
x
⟩, ⟨σ(k)
y σ(k+1)
y
⟩, and ⟨σ(k)
z σ(k+1)
z
⟩for k = 1, . . . , 6. Moreover, the expectation value of the identity
operator on the full Hilbert space, i.e. ⟨I⟩, is also included as a last component of the feature vector. The
readout stage therefore requires only local measurements and two-qubit correlators between adjacent qubits,
which are accessible through standard basis rotations and repeated sampling. Moreover, learning remains
purely linear in this feature space.
Figure 4 reports the performance of this hardware-compatible implementation on Task 2. All simulations
are performed by fixing the parameters in H0 to the values used in Ref. [48, 25, 55], namely J = −1 for the
nearest-neighbour Ising coupling, Bz = 1.5 for the longitudinal field, and Bx = 0.7 for the transverse field,
thereby ensuring a non-integrable dynamical regime, while the evolution time is kept fixed at τ = 20.
The first row (panels a-c) corresponds to the case with attention active, g1 = g2 = 2, while the second row
(panels d-f) corresponds to the case with attention switched off, g1 = g2 = 0. Panels (a) and (d) show the
learned linear readout weights wk. In both configurations the weight profiles display comparable magnitudes
and qualitative structure, indicating that the classifier relies on a similar linear recombination of quantum
features irrespective of the presence of the dynamical attention mechanism.
Panels (b) and (e) display the deliberative index distributions on the training set together with the
corresponding confusion matrices. With attention active, the model yields TP = 150, TN = 136, FP = 14,
and FN = 0, corresponding to an accuracy of 95.3%, precision of 91.5%, recall of 100%, and specificity of
90.7%. Without attention, one obtains TP = 150, TN = 138, FP = 12, and FN = 0, corresponding to an
accuracy of 96.0%, precision of 92.6%, recall of 100%, and specificity of 92.0%.
18

Panels (c) and (f) report the performance on the test set. With attention active, the confusion matrix
gives TP = 40, TN = 38, FP = 2, and FN = 0, corresponding to an accuracy of 97.5%, precision of 95.2%,
recall of 100%, and specificity of 95.0%. Without attention, one finds TP = 39, TN = 38, FP = 2, and
FN = 1, corresponding to an accuracy of 96.3%, precision of 95.1%, recall of 97.5%, and specificity of 95.0%.
The two configurations therefore exhibit essentially overlapping performance on both training and test sets.
These results demonstrate that the quantum deliberation paradigm can be formulated entirely in terms
of strictly local Ising-type interactions and local observables, while retaining high classification accuracy
and robust generalization. For the present task, the non-integrable exploratory dynamics generated by H0 is
already sufficient to produce a discriminative feature map, and the explicit attention modulation does not lead
to a statistically significant improvement. Importantly, the architecture requires neither long-range couplings
nor multi-qubit gates beyond nearest neighbours, supporting the conclusion that quantum deliberation is
compatible with the constraints of current quantum hardware.
7
Spectral characterization of the deliberative operator
So far, the analysis has focused on the deliberative index y and on the capability of the EQCM architecture
to reproduce the labels associated with different classes. In particular, we have shown that the learning
procedure determines a set of weights wk such that the expectation value of the learned operator Ow yields a
continuous index whose distribution correlates with the target labels, thereby enabling accurate classification.
From the perspective of quantum cognition, the learned operator Ow can be viewed as a newly constructed
conceptual category, obtained by combining pre-existing internal categories Qk. In biological cognitive sys-
tems, such internal categories are shaped by accumulated experience and cognitive organization, providing
the prior conceptual structure upon which new deliberative processes are built. The learning stage therefore
produces a new deliberative observable that synthesizes these internal categories into an effective evaluative
operator adapted to the task.
Once the operator Ow has been learned, the presentation of an input induces a quantum evolution of
the initial state, leading at time τ to a mental state described by ρ(z; τ). In a single-shot measurement, the
mental state would probabilistically collapse onto one of the eigenstates of the deliberative operator, with
probability determined by its projection onto the corresponding eigenspace. From this point of view, the
deliberative process can be interpreted as a probabilistic selection among the elementary evaluative outcomes
associated with the eigenvalues of Ow.
This interpretation suggests that inputs belonging to the same class may preferentially populate specific
regions of the Hilbert space, corresponding to subsets of eigenstates of Ow. In other words, one may expect
the emergence of effective deliberative subspaces, which are more strongly activated by inputs of a given class.
The experimentally accessible quantity y then arises as the expectation value of Ow, i.e. as the average
outcome of repeated measurements performed under identical conditions.
From this perspective, it becomes natural to investigate whether, and to what extent, the learned operator
Ow induces a structured decomposition of the Hilbert space into such deliberative subspaces. This issue
motivates a systematic spectral analysis of Ow, aimed at identifying the general properties of its eigenvalues
and eigenvectors, and clarifying the mechanisms through which the class-dependent features are encoded in
the quantum state.
In the following, we formalize this analysis by deriving general results that are independent of the specific
task and provide a principled interpretation of the deliberative index.
To begin the spectral analysis, let us recall that the learned deliberative operator is defined as
Ow =
X
k
wkQk,
(20)
where the coefficients wk ∈R are determined by the learning procedure, while the operators Qk belong to
the fixed set of internal categories introduced in the previous sections. In the present framework, each Qk is
taken to be, in general, a Pauli string, namely a tensor product of single-qubit operators chosen from the set
{I, σx, σy, σz}. Since Ow is Hermitian by construction, it admits a spectral decomposition of the form
Ow =
D
X
i=1

| λi  | ψi⟩⟨ψi | ,   |

(21)
19

Figure 4. Hardware-compatible implementation of the deliberative architecture for Task 2, consisting in the classification of
seven-letter Italian and English words using the consonant-vowel encoding. For all the panels we used the following set of
parameters: J = −1, Bx = 0.7, Bz = 1.5, τ = 20 and λ = 2 · 10−3. First row (a-c): performance with attention active,
g1 = g2 = 2. Second row (d-f): performance with attention switched off, g1 = g2 = 0.
Panels (a,d) report the learned readout weights wk for the two configurations, showing comparable sparsity patterns and
magnitude distributions, consistent with an analogous linear recombination of quantum features in both regimes. Panels (b,e)
display the distributions of the deliberative index y for the training set together with the corresponding confusion matrices.
With attention active (b), the model achieves TP = 150, TN = 136, FP = 14, FN = 0, corresponding to an accuracy of 95.3%,
precision of 91.5%, recall (sensitivity) of 100%, and specificity of 90.7%.
In the absence of attention (e), we obtain TP = 150, TN = 138, FP = 12, FN = 0, yielding an accuracy of 96.0%, precision of
92.6%, recall of 100%, and specificity of 92.0%.
Panels (c,f) show the corresponding test-set results. With attention active (c), the confusion matrix gives TP = 40, TN = 38,
FP = 2, FN = 0, corresponding to an accuracy of 97.5%, precision of 95.2%, recall of 100%, and specificity of 95.0%.
With attention switched off (f), we find TP = 39, TN = 38, FP = 2, FN = 1, corresponding to an accuracy of 96.3%, precision
of 95.1%, recall of 97.5%, and specificity of 95.0%.
Overall, the two configurations exhibit statistically indistinguishable performance on both training and test sets, indicating
that, within this hardware-compatible implementation, the inclusion of the dynamical attention term does not produce a
measurable advantage in terms of classification accuracy, precision, recall, or specificity.
20

where the operator Ow has been expressed in terms of its real eigenvalues λi and of its eigenvectors |ψi⟩,
which form an orthonormal basis of the D-dimensional Hilbert space. The spectral decomposition allows one
to express the deliberative index
y = Tr[ρ(z; τ) Ow]
(22)
in the eigenbasis of the learned deliberative operator. Indeed, using the spectral representation of Ow, one
easily obtains:
y =
D
X
i=1
λi pi,
(23)

| where pi = ⟨ψi | ρ(z; τ) | ψi⟩. The quantities pi satisfy |

pi ≥0,
D
X
i=1
pi = 1,
(24)
and therefore define a probability distribution over the eigenstates of Ow. From the standpoint of quantum
cognition, pi represents the probability that, in a single projective measurement of the deliberative operator,
the mental state ρ(z; τ) collapses onto the eigenstate |ψi⟩, yielding the corresponding elementary deliberative
outcome λi.
Since y represents the expectation value associated with an ensemble of projective measurements of the
deliberative observable, the index y is a convex combination of the eigenvalues of the deliberative operator.
Thus, denoting by λmin and λmax the minimum and maximum eigenvalues of Ow, respectively, one necessarily
has
λmin ≤y ≤λmax.
(25)
Thus, the spectrum of the deliberative operator fixes the maximal range accessible to the deliberative index,
while the actual value of y depends on the cognitive weight pi assigned by the evolved mental state to the
elementary deliberative outcomes λi.
A further quantity of interest is the mean value λ of the spectrum of the deliberative operator, defined as
the average over all its eigenvalues, namely
λ = 1
D
D
X
i=1
λi = Tr(Ow)
D
.
(26)
The quantity ¯λ depends on the trace of Ow, which can be evaluated explicitly by exploiting the tensor-product
structure of the operators Qk. Using the linearity of the trace, one has
Tr(Ow) =
X
k
wk Tr(Qk).
(27)
Moreover, for Pauli strings τ1 ⊗· · · ⊗τN, the trace factorizes as
Tr(τ1 ⊗· · · ⊗τN) =
N
Y
j=1
Tr(τj),
(28)
where τj ∈{I, σx, σy, σz}. Since Tr(σx) = Tr(σy) = Tr(σz) = 0 and Tr(I) = 2, every Pauli string has
vanishing trace unless all its factors are equal to the identity, so that we obtain:
Tr(Qk) = 0
for all Qk ̸= I⊗N,
(29)
while Tr(I⊗N) = 2N = D. As a consequence, if the identity string I⊗N is included among the operators Qk,
with associated coefficient wM, one obtains Tr(Ow) = wM D and therefore λ = wM. In the opposite case,
Tr(Ow) = 0 and the spectrum has zero mean (i.e. λ = 0). Thus, we have demonstrated that the average value
of the spectrum of the deliberative operator is entirely controlled by the coefficient of the identity operator,
while the presence of all other Pauli strings only affects the eigenvalues dispersion around their mean.
21

The previous result also has a direct implication for the qualitative structure of the spectrum. Unless
all eigenvalues vanish identically, which is not expected for a meaningful deliberative operator, the condition
Tr(Ow) = 0 necessarily implies the coexistence of both positive and negative eigenvalues, giving rise to
distinct spectral sectors.
Moreover, even when Tr(Ow) ̸= 0, the presence of eigenvalues of opposite sign remains a generic feature
of a nontrivial deliberative operator, under the requirement that the index y reproduces target values of
opposite sign for different classes.
Despite the above arguments, the distribution of the eigenvalues of the deliberative operator Ow is deter-
mined by the learned weights wk and, in general, does not exhibit any symmetry with respect to zero. Even
in the case Tr(Ow) = 0, which ensures that the spectrum has zero mean, no pairwise symmetry λ ↔−λ is
implied.
An exact symmetry of the spectrum with respect to zero requires a stronger structural condition. In
particular, suppose that there exists a unitary and Hermitian operator Γ such that
Γ2 = I,
(30)
ΓOwΓ = −Ow.
(31)
Then the spectrum of Ow is symmetric, which implies that if λ is an eigenvalue, then −λ is also an eigenvalue
with the same multiplicity.
Indeed, if

| Ow  | ψ⟩= λ | ψ⟩, |

(32)
then

| Ow(Γ | ψ⟩) = −ΓOw | ψ⟩= −λ(Γ | ψ⟩), |

(33)
showing that Γ|ψ⟩is an eigenvector with eigenvalue −λ.
This condition is analogous to a chiral symmetry and is not generically satisfied by a linear combination
of Pauli strings with arbitrary coefficients. Therefore, in the absence of additional constraints on the set
{Qk} and on the weights wk, one should not expect the spectrum of Ow to be exactly symmetric, even when
its mean vanishes.
One could, in principle, enforce such a symmetry by restricting the admissible mental categories {Qk} so
that the learned deliberative operator Ow anticommutes with a symmetry operator Γ. For example, choosing
Γ = σx ⊗I⊗(N−1),
(34)
the condition
{Γ, Ow} = 0
(35)
implies that only Pauli strings whose first factor is σy or σz can contribute to the deliberative operator, since
these operators change sign under conjugation by σx. The resulting operator therefore takes the form
Ow =
X
α
w(z)
α (σz ⊗Pα) +
X
β
w(y)
β (σy ⊗Pβ),
(36)
where Pα and Pβ are arbitrary Pauli strings acting on the remaining qubits. In this way, the symmetry
constraint selects a restricted family of mental categories and guarantees an exactly symmetric deliberative
spectrum.
However, it is not a priori clear whether imposing such structural constraints preserves the expressive
power of the model, since it reduces the accessible operator subspace. In particular, enforcing an exactly
symmetric spectrum may limit the capability of the learned operator to represent intrinsically asymmetric
decision landscapes.
On the other hand, symmetry-constrained constructions could provide a natural framework for the devel-
opment of physics-informed deliberative architectures [56].
We now turn to the estimation of the spectral radius of the deliberative operator. To this end, it is
convenient to introduce the operator norm and some of its basic properties.
22

For a linear operator A acting on a Hilbert space, the operator norm is defined as
∥A∥= sup
∥ϕ∥=1
∥Aϕ∥,
(37)
and satisfies the standard properties:

| ∥cA∥= | c   | ∥A∥, |

(38)
∥A + B∥≤∥A∥+ ∥B∥,
(39)
∥AB∥≤∥A∥∥B∥.
(40)
Moreover, the operator norm of the operator A ⊗B is given by:
∥A ⊗B∥= ∥A∥∥B∥.
(41)
If A is Hermitian, the operator norm coincides with the largest absolute value of its eigenvalues,
∥A∥= max
i

| µi  | ,   |

(42)
where {µi} denotes the spectrum of A.
Using the operator norm properties, an estimate of the spectral radius of Ow can be obtained. To this
purpose, let us consider a generic Pauli string Qk. Since every Pauli matrix squares to the identity, one has
(Qk)2 = I⊗N, which implies that the eigenvalues of Qk are restricted to q = ±1. Therefore, the spectrum
of any Pauli string is contained in the set {+1, −1}, and its operator norm is ∥Qk∥= 1. Thus, using the
triangle inequality and the fact that each Pauli string has unit norm, one finds
∥Ow∥=

X
k
wkQk

≤
X
k

| wk  | ∥Qk∥= |

X
k

| wk  | .   |

(43)
Since Ow is Hermitian, this implies the bound
max
i

| λi  | ≤   |

X
k

| wk  | ,   |

(44)
where {λi} are the eigenvalues of Ow. Hence, the spectral radius of the deliberative operator is controlled
by the ℓ1 norm of the learned weight vector and shows the tendency to increase with the cardinality of the
operator basis retained in the readout layer. Of course, the bound given above is generally not saturated,
since cancellations due to the noncommutativity of the different Pauli strings may substantially reduce the
actual spectral radius. Nevertheless, we conclude that increasing the expressive complexity of the readout
enlarges the range of possible eigenvalues of the learned deliberative operator.
The obtained spectral radius estimate immediately implies that an arbitrary eigenvalue λi of the deliber-
ative operator is subject to the following inequality:

| λi  | ≤∥Ow∥≤ |

X
k

| wk  | .   |

(45)

A further spectral characterization can be obtained by considering the variance $\sigma^2_\lambda$ of the eigenvalue distribution. Exploiting the Hilbert-Schmidt orthogonality of Pauli strings,
$\text{Tr}(Q_k Q_{k'}) = D \delta_{kk'}$,
(46)

one obtains:

$$\overline{\lambda^2} = \frac{1}{D} \sum_i \lambda_i^2 = \frac{\text{Tr}(O_w^2)}{D} = \sum_k w_k^2,$$

(47)

where $D$ is the Hilbert-space dimension. As a consequence, the variance of the eigenvalue distribution $\sigma^2_\lambda$ is directly determined by the weight vector,

$$\sigma^2_\lambda = \overline{\lambda^2} - (\overline{\lambda})^2 = \sum_{k \ne M} w_k^2,$$

(48)

while the corresponding root-mean-square spectral scale is given by
σλ =
s X
k̸=M
w2
k ≤
X
k̸=M

| wk  | .   |

(49)
This observation provides an additional interpretation of the role played by Tikhonov regularization within
the ridge-regression learning procedure. Indeed, the regularization term penalizes large values of the weight
vector norm,
X
k
w2
k,
(50)
which, according to the previous relations, directly controls the variance of the deliberative spectrum. As
a consequence, ridge regression naturally favors learned deliberative operators characterized by a reduced
spectral width, thereby suppressing excessively large fluctuations of the deliberative index. From this per-
spective, the regularization procedure can be interpreted as driving the model toward an optimal-variance
representation, balancing expressive capability and spectral stability.
Up to this point, the analysis has focused on spectral properties of the deliberative operator that can
be characterized in a model-independent way, such as the spectral mean value, variance, and support. A
more detailed description of the spectrum would, in general, require explicit knowledge of the specific mental
categories entering the construction of the model. Nevertheless, further general considerations can still be
formulated in the opposite limit in which the set of admissible mental categories becomes close to maximal,
densely spanning the space of Pauli strings.
When the set of admissible mental categories becomes sufficiently large to densely sample the space
of Pauli strings, one may conjecture that the learned deliberative operator approaches the behavior of a
generic random Hermitian matrix. In such a regime, the spectral properties of Ow are expected to become
increasingly universal, with the eigenvalue distribution plausibly converging toward a Wigner semicircle law
[57], largely independently of the specific task.
Under this perspective, excessive proliferation of mental
categories could progressively wash out task-dependent spectral structures, driving the deliberative operator
toward a universal random-matrix regime.
In practice, however, the performance of extreme-learning architectures does not typically collapse [23,
26, 58] as the number of available features increases, but rather tends to saturate beyond a certain threshold.
Within the present framework, this behavior may admit a natural spectral interpretation associated with
the ridge-regression stage. Indeed, the regularization procedure suppresses non-informative or redundant
mental categories by driving many coefficients toward negligible values, thereby selecting an effective low-
dimensional subspace of relevant observables. As a consequence, the learned deliberative operator avoids
entering a fully universal random-matrix regime and retains the task-dependent spectral structures necessary
for discrimination.
From a dynamical perspective, this mechanism may also be interpreted as an effective reduction of the
accessible informational sector.
Although the global quantum evolution remains unitary, restricting the
readout to a reduced subset of relevant categories effectively resembles the monitoring of a subsystem, where
part of the available information is discarded. Such a restriction induces a form of effective dissipative coarse
graining in the accessible information dynamics. Since weak dissipation and partial information loss are known
to play a beneficial role in reservoir and extreme-learning architectures [59], ridge regression may effectively
stabilize the learning dynamics by balancing expressive complexity against excessive spectral universality.
Within this perspective, the empirically observed saturation of performance with increasing feature-space
dimension emerges as a natural consequence of the regularized spectral selection performed by the learning
stage.

| We now turn to the distribution of the spectral weights pi = ⟨ψi | ρ(z; τ) | ψi⟩, which encode how the evolved |

state populates the eigenbasis of the deliberative operator. In general, these probabilities are not directly
constrained by the algebraic structure of Ow, but are instead determined by the interplay between the input-
dependent dynamics and the optimization of the readout layer.
It is important to observe that the loss function minimized in the ridge regression step imposes only a
weak constraint on the spectral structure of Ow. In particular, the optimization targets the expectation value
y =
X
i
λipi,
(51)
24

without explicitly constraining the individual probabilities pi or enforcing any particular organization of
the Hilbert space into sharply defined subspaces.
As a consequence, one should not expect, in general,
the emergence of strictly separated or well-defined deliberative subspaces associated with disjoint sets of
eigenstates. Rather, the model is free to exploit the full spectral richness of Ow, distributing probability over
a large portion of the spectrum in a way that optimally reproduces the target labels.
A further insight can be obtained by considering the relative scale of the target values and of the spectral
radius of the deliberative operator. As discussed above, the spectral radius ∥Ow∥typically grows with the
complexity of the model, and can be substantially larger than the target values associated with the different
classes. In such a regime, where

| y   | ≪∥Ow∥, |

(52)
the deliberative index must arise from a delicate balance between contributions of opposite sign.
More
precisely, one has
y =
X
i
λipi =
X
λi>0
λipi +
X
λi<0
λipi,
(53)
so that the final value of y results from a partial cancellation between positive and negative spectral sectors.

| In this situation, eigenstates associated with large values of | λi  | , i.e. those located near the spectral edges, |

acquire a particularly significant role. Indeed, for such states, even small variations in the corresponding
probabilities pi can produce finite changes in the value of y. Conversely, eigenstates in the central region of

| the spectrum, where | λi  | is small, have a weaker leverage on the deliberative index. |

This picture is fully consistent with the absence of sharp spectral constraints imposed by the learning
procedure: rather than selecting a small number of preferred states, the EQCM architecture exploits a broad
superposition of spectral components, with the extremal regions acting as sensitive control parameters for
the final outcome of the deliberation.
Remarkably, the above theoretical picture is fully corroborated by the numerical results (not reported
here) obtained in the hardware-compatible setting, where both the spectral distribution and the occupation
probabilities display the expected structure and confirm the role of extremal eigenvalues in the deliberative
process.

## 8 Discussion and conclusions

In this work, we have introduced EQCMs as a class of learning architectures explicitly grounded in the
quantum cognition paradigm and implemented within the operational framework of quantum extreme learn-
ing. The central idea is to represent inputs as maximum-entropy density matrices ρ0(z) compatible with
input-dependent local constraints, to process them through fixed quantum dynamics that generate a nonlin-
ear feature embedding, and to confine learning to a linear combination of expectation values of pre-defined
observables (internal categories). In this way, a deliberative index can be defined as the expectation value
of a learned deliberative operator Ow evaluated on the mental quantum state, described by ρ(z; τ). The
operator Ow is expressed as a linear combination, with trainable weights wk inferred from data, of fixed
internal observables Qk, interpreted as internal conceptual categories.
From a conceptual perspective, the architecture realizes a concrete synthesis of three ingredients. First,
the maximum-entropy encoding ensures that the initial state represents the least biased quantum descrip-
tion consistent with the available information, in full accordance with Jaynes' principle [60] and with the
probabilistic structure of quantum cognition (see Appendix A). Second, the unitary dynamics generated by
H0 + HI implements a coherent quantum walk in the internal state space, where exploratory mixing and
input-dependent attention shape a high-dimensional nonlinear embedding. Third, the deliberative operator
Ow learned by ridge regression encodes the task-specific aggregation of internal categories without altering
the underlying dynamical laws. This separation between fixed internal structure and linear task-level adap-
tation mirrors the distinction, emphasized in quantum cognition, between stable conceptual operators and
context-dependent evaluative outcomes.
The numerical experiments on hard deliberation tasks demonstrate that this architecture is capable of
extracting relational structure from severely coarse-grained symbolic inputs. In both linguistic benchmarks
considered in this work, discrimination does not rely on local symbol identity but on global correlations
induced by the encoding and processed by the quantum dynamics. The results show that dynamical attention
can act as a physically interpretable inductive bias, selectively enhancing relevant internal categories and
25

improving generalization. At the same time, the architecture remains robust under hardware-constrained
implementations based solely on local Ising-type interactions and nearest-neighbour correlators, as discussed
in Sec. 6. This establishes that the quantum deliberation paradigm is not tied to fully nonlocal Hamiltonians,
but can be reformulated in terms directly compatible with present-day NISQ connectivity constraints.
Beyond the specific benchmarks considered here, the EQCM framework suggests a general methodology
for tasks characterized by informational scarcity, label noise, and relational structure. Because the model
provides a continuous deliberative index rather than a sharp categorical assignment, it is naturally suited to
applications in which uncertainty, ambiguity, and graded evaluation are intrinsic. In medical image analysis,
for instance, diagnostic decisions often emerge from subtle correlations among spatially distributed features
rather than from isolated local cues. An EQCM-like architecture could extract classical features from different
regions of an image, encode them into a maximum-entropy density matrix subject to constraints, process
this representation through structured local Hamiltonians, and produce a deliberative index reflecting the
aggregated evidence for pathology. Similar considerations apply to environmental monitoring and distributed
sensing, where measurements from multiple spatial or spectral channels must be integrated into a robust
anomaly score under noisy and partially contradictory conditions.
More broadly, the encoding strategy based on maximum-entropy constraints and the emphasis on rela-
tional observables make the framework particularly attractive for sequence analysis in biological contexts.
Protein primary sequences, DNA and RNA strings, and other symbolic biological data are naturally amenable
to dichotomic or multi-bin encodings reflecting biochemical or structural attributes. The subsequent quan-
tum evolution can generate entangled and correlated features that capture collective patterns beyond local
motifs. In this perspective, quantum deliberation becomes a principled mechanism for integrating distributed
biochemical evidence into a scalar functional index, potentially relevant for tasks such as functional annota-
tion, mutation impact assessment, or structural class discrimination. Although the present study remains at
the level of proof-of-principle simulations, the formal structure of the architecture is fully compatible with
scaling strategies based on local Hamiltonians and sparse measurement sets.
An important structural aspect of the EQCM model is its intrinsic scalability in the sense of extreme
learning. The quantum subsystem implements a fixed nonlinear map from classical inputs to expectation-
value features, and the training stage reduces to a convex linear optimization problem. As a consequence,
retraining under new labels or evolving datasets requires no modification of the quantum dynamics and
can be performed efficiently.
This property is particularly relevant in agent-based or adaptive settings,
where rapid updates of deliberative criteria are required while preserving a stable internal conceptual space.
From a hardware standpoint, the restriction to one- and two-body nearest-neighbor interactions and to
local or short-range measurements (possibly implementing the classical shadow strategy [61]) ensures that
implementations on superconducting, trapped-ion, or other NISQ platforms are, in principle, feasible within
current technological constraints.
It is worth highlighting that the value of the model is not solely based on potential quantum speedups.
Even when simulated classically for moderate system sizes, the architecture provides a conceptually coherent
and physically interpretable realization of quantum cognition principles within a machine-learning framework.
The representation of mental states as density matrices, the treatment of questions as observables, the role
of non-commutativity and order effects in focused processing, and the emergence of decisions as expectation
values are not merely metaphors but operational components of the algorithm. In this sense, the EQCM
constitutes a model of quantum deliberation in its own right, independently of hardware considerations.
Several directions naturally follow from the present work. On the theoretical side, one may analyze the
expressive power of the induced feature map in relation to properties of the underlying Hamiltonian, such
as integrability versus non-integrability, spectral statistics, and entanglement generation. On the algorithmic
side, natural extensions of the present paradigm include incorporating suitable sequences of weak measure-
ments [62, 63] within the dynamics as an additional computational resource, as well as generalizing the
encoding stage to handle raw data with non-dichotomic decision elements through embeddings into appropri-
ate vector spaces, in the spirit of modern language-model representation [64]. On the applied side, systematic
benchmarks on structured image datasets, multimodal sensing problems, and biological sequence corpora will
be necessary to assess the practical advantages and limitations of the approach.
In conclusion, EQCMs provide a unified framework in which quantum cognition and quantum extreme
learning converge into a concrete architecture for deliberative decision making. The model is conceptually
26

grounded, computationally tractable, and compatible with the locality and connectivity constraints of cur-
rently available quantum hardware. These features make the proposed framework a promising platform for
exploring both quantum-inspired and quantum-native approaches to complex decision tasks, opening a path-
way toward scalable deliberative models applicable across a wide range of data-driven scientific problems.
A
Maximum-entropy construction of the initial state
Let ϱ be a density matrix acting on a finite-dimensional Hilbert space H, and let {Oα}M
α=1 be a set of
Hermitian operators representing evaluative observables. Given prescribed expectation values
Tr(ϱ Oα) = mα,
α = 1, . . . , M,
the maximum-entropy principle in the sense of Jaynes [60] selects the quantum state ϱ⋆that maximizes the
von Neumann entropy
S(ϱ) = −Tr(ϱ ln ϱ),
under the constraints of normalization (i.e., Tr(ϱ) = 1) and fixed expectation values.
Introducing Lagrange multipliers λ0, λ1, . . . , λM, the constrained optimization problem can be formulated
through the functional
L[ϱ] = −Tr(ϱ ln ϱ) −λ0
(Tr ϱ −1
)
−
M
X
α=1
λα
(Tr(ϱOα) −mα
)
.
Taking the functional derivative of L with respect to ϱ, also considering the relation
δ Tr(ϱ ln ϱ) = Tr((ln ϱ + I)δϱ),
and setting it to zero yields the stationary condition
ln ϱ + (1 + λ0)I +
M
X
α=1
λαOα = 0,
which leads to the formal solution
ϱ⋆= e−P
α λαOα
Z
,
Z = Tr
(
e−P
α λαOα)
.
The Lagrange multipliers {λα} are determined implicitly by enforcing the constraints
Tr(ϱ⋆Oα) = mα.
In the general case, when the operators Oα do not commute, these equations constitute a set of coupled
nonlinear equations. As a consequence, the explicit determination of ϱ⋆typically requires numerical methods
and does not admit a closed-form solution. This feature reflects the genuinely noncommutative nature of
quantum probability and the emergence of correlations induced by constraints written in terms of incompat-
ible observables.
The construction simplifies considerably when the constraint operators commute pairwise,
[Oα, Oβ] = 0
∀α, β.
In this case, all Oα can be simultaneously diagonalized and the operator, defining the formal solution ϱ⋆,
factorizes accordingly.
This situation corresponds to the assumptions adopted in the main text for the
initialization of the mental state.
Specializing to a system of N qubits with Hilbert space H = (C2)⊗N, we consider local observables
Ok = σ(k)
z ,
k = 1, . . . , N,
and impose the constraints
Tr(ϱ σ(k)
z ) = mk,
mk ∈[−1, 1].
27

Under these assumptions, the maximum-entropy solution factorizes as
ϱ⋆=
N
O
k=1
ϱk(mk),
where each single-qubit state takes the form
ϱk(mk) =
e−λkσz
Tr(e−λkσz) = 1
2
(I + mkσz
)
,
mk = −tanh λk.
This state is the unique maximum-entropy state compatible with the specified local expectation values.
From an information theory perspective, it represents the least structured quantum state consistent with the
available data, containing no correlations beyond those explicitly imposed by the constraints. In the context
of the present work, this construction provides a natural representation of an unbiased initial mental state
encoding the input information solely through its prescribed local averages.
B
Binary-class confusion matrix and performance metrics
In this Appendix we summarize the classification metrics employed throughout the manuscript for binary
discrimination tasks. We adopt the convention that the positive class (+) corresponds to label t+ and the
negative class (−) to label t−. Given a set of N labeled samples, let y denote the continuous deliberative
index produced by the model and ˆt ∈{t+, t−} the predicted label obtained through a fixed decision rule. In
the present work we adopt the simple sign-based rule ˆt = t+ if y > 0 and ˆt = t−if y < 0.
The performance of the classifier is conveniently summarized by the confusion matrix, which counts how
predicted labels compare with the true ones. Four basic integer quantities are defined. True positives (TP)
denote the number of samples belonging to the positive class that are correctly predicted as positive. False
negatives (FN) correspond to positive samples incorrectly predicted as negative. False positives (FP) denote
negative samples that are incorrectly classified as positive, while true negatives (TN) correspond to negative
samples correctly identified as such. These four counts exhaust the dataset and therefore satisfy
N = TP + TN + FP + FN.
It is also convenient to introduce the class supports
N+ = TP + FN,
N−= TN + FP,
which represent the total number of positive and negative samples in the dataset, respectively.
From these basic quantities, one constructs several standard rates used to characterize the performance
of a binary classifier. The true positive rate (TPR), also called recall or sensitivity, measures the fraction of
positive samples that are correctly identified:
TPR = Recall =
TP
TP + FN = TP
N+
.
The true negative rate (TNR), also referred to as specificity, measures instead the fraction of negative samples
that are correctly classified:
TNR = Specificity =
TN
TN + FP = TN
N−
.
Complementary quantities are the false positive rate (FPR) and false negative rate (FNR), which quantify
the fraction of incorrect predictions within each class:
FPR =
FP
FP + TN = 1 −TNR,
FNR =
FN
FN + TP = 1 −TPR.
A widely used global indicator is the overall accuracy, defined as the fraction of correctly classified samples
over the entire dataset, i.e.
Accuracy = TP + TN
N
.
28

However, accuracy can be misleading in the presence of class imbalance, since a classifier may obtain a large
value simply by favoring the most populated class. For this reason we also report the balanced accuracy,
defined as the arithmetic mean of the per-class recalls, i.e.
BA = 1
2
(
TP
TP + FN +
TN
TN + FP
)
= 1
2 (TPR + TNR) .
This quantity weighs the two classes symmetrically and therefore provides a more robust measure of perfor-
mance when the dataset is unbalanced.
Another important indicator is precision, also called positive predictive value (PPV), which quantifies the
reliability of positive predictions:
Precision = PPV =
TP
TP + FP.
The analogous quantity for the negative class is the negative predictive value (NPV), defined as
NPV =
TN
TN + FN.
While recall measures the ability of the classifier to detect positive samples, precision quantifies how trustwor-
thy the predicted positives are, and the two quantities are therefore often considered together when evaluating
classification performance.
All the metrics introduced above are defined with respect to a given decision rule mapping the continuous
model output y to a discrete prediction ˆt. Changing the threshold (or, more generally, the decision rule)
modifies the values of TP, TN, FP, and FN and therefore affects all derived quantities.
In the present
work the sign of the deliberative index is used as the decision criterion for clarity and simplicity, although
alternative thresholds can be introduced to tune the trade-off between precision and recall depending on the
application and on the relative cost associated with false positives and false negatives.
Acknowledgments
The research activity of F R received support from the PNRR MUR Project PE0000023--NQSTI, through the
cascade-funded Projects SPUNTO (CUP E63C22002180006, D.D. MUR No. 1564/2022) and TOPQIN (CUP
J13C22000680006, D.D. MUR No. 1243/2022). J S acknowledges the contribution from PRIN (Progetti di
Rilevante Interesse Nazionale) TURBIMECS, Grant No. 2022S3RSCT CUP H53D23001630006, and PNRR
MUR Project PE0000023--NQSTI through the secondary Projects 'ThAnQ' J13C22000680006. Open access
funding provided by CRUI-CARE Agreement.
Author contributions
Francesco Romeo: Conceptualization (lead), Data curation (lead), Formal analysis (lead), Funding acquisition
(lead), Investigation (lead), Methodology (lead), Supervision (lead), Writing - original draft (lead)
Jacopo Settino: Conceptualization (lead), Investigation (lead), Validation (lead), Visualization (lead), Writ-
ing - review & editing (lead)
Data availability
All data are available in the submitted manuscript. The data that support the findings of this study are
available upon reasonable request from the authors.

## References

[1] Frank Rosenblatt. The perceptron: a probabilistic model for information storage and organization in
the brain. Psychological review, 65(6):386, 1958.
[2] John J Hopfield. Neural networks and physical systems with emergent collective computational abilities.
Proceedings of the national academy of sciences, 79(8):2554-2558, 1982.
[3] Daniel J Amit, Hanoch Gutfreund, and Haim Sompolinsky.
Spin-glass models of neural networks.
Physical Review A, 32(2):1007, 1985.
29

[4] David H Ackley, Geoffrey E Hinton, and Terrence J Sejnowski. A learning algorithm for boltzmann
machines. Cognitive science, 9(1):147-169, 1985.
[5] Warren S McCulloch and Walter Pitts. A logical calculus of the ideas immanent in nervous activity.
The bulletin of mathematical biophysics, 5(4):115-133, 1943.
[6] Eduardo R Caianiello. Outline of a theory of thought-processes and thinking machines. Journal of
theoretical biology, 1(2):204-235, 1961.
[7] Royal Swedish Academy of Sciences.
Scientific background to the nobel prize in physics 2024: For
foundational discoveries and inventions that enable machine learning with artificial neural networks,
2024. Nobel Prize Scientific Background.
[8] WA Little and Gordon L Shaw. A statistical theory of short and long term memory. Behavioral biology,
14(2):115-133, 1975.
[9] David J Willshaw, O Peter Buneman, and Hugh Christopher Longuet-Higgins. Non-holographic asso-
ciative memory. Nature, 222(5197):960-962, 1969.
[10] Teuvo Kohonen. Correlation matrix memories. IEEE transactions on computers, 100(4):353-359, 2009.
[11] John J Hopfield. Neurons with graded response have collective computational properties like those of
two-state neurons. Proceedings of the national academy of sciences, 81(10):3088-3092, 1984.
[12] Daniel J Amit, Hanoch Gutfreund, and Haim Sompolinsky. Storing infinite numbers of patterns in a
spin-glass model of neural networks. Physical review letters, 55(14):1530, 1985.
[13] Yann LeCun, Yoshua Bengio, and Geoffrey Hinton. Deep learning. nature, 521(7553):436-444, 2015.
[14] J¨urgen Schmidhuber. Deep learning in neural networks: An overview. Neural networks, 61:85-117, 2015.
[15] David E Rumelhart, Geoffrey E Hinton, and Ronald J Williams. Learning representations by back-
propagating errors. nature, 323(6088):533-536, 1986.
[16] Roy Schwartz, Jesse Dodge, Noah A Smith, and Oren Etzioni. Green ai. Communications of the ACM,
63(12):54-63, 2020.
[17] Peter Henderson, Jieru Hu, Joshua Romoff, Emma Brunskill, Dan Jurafsky, and Joelle Pineau. Towards
the systematic reporting of the energy and carbon footprints of machine learning. Journal of machine
learning research, 21(248):1-43, 2020.
[18] Cynthia Rudin. Stop explaining black box machine learning models for high stakes decisions and use
interpretable models instead. Nature machine intelligence, 1(5):206-215, 2019.
[19] Wolfgang Maass, Thomas Natschl¨ager, and Henry Markram. Real-time computing without stable states:
A new framework for neural computation based on perturbations. Neural computation, 14(11):2531-2560,
2002.
[20] Herbert Jaeger and Harald Haas. Harnessing nonlinearity: Predicting chaotic systems and saving energy
in wireless communication. science, 304(5667):78-80, 2004.
[21] Guang-Bin Huang, Qin-Yu Zhu, and Chee-Kheong Siew. Extreme learning machine: theory and appli-
cations. Neurocomputing, 70(1-3):489-501, 2006.
[22] Gouhei Tanaka, Toshiyuki Yamane, Jean Benoit H´eroux, Ryosho Nakane, Naoki Kanazawa, Seiji Takeda,
Hidetoshi Numata, Daiju Nakano, and Akira Hirose. Recent advances in physical reservoir computing:
A review. Neural Networks, 115:100-123, 2019.
[23] Keisuke Fujii and Kohei Nakajima. Harnessing disordered-ensemble quantum dynamics for machine
learning. Physical Review Applied, 8:024030, 8 2017.
30

[24] Maria Schuld, Ryan Sweke, and Johannes Jakob Meyer. Effect of data encoding on the expressive power
of variational quantum-machine-learning models. Physical Review A, 103:032430, 3 2021.
[25] Weijie Xiong, Giorgio Facelli, Mehrad Sahebi, Owen Agnel, Thiparat Chotibut, Supanut Thanasilp,
and Zo¨e Holmes. On fundamental aspects of quantum extreme learning machines. Quantum Machine
Intelligence, 7:1-33, 6 2025.
[26] J. Settino, L. Salatino, L. Mariani, F. D'Amore, M. Channab, L. Bozzolo, S. Vallisa, P. Barill`a, A. Polici-
cchio, N. Lo Gullo, A. Giordano, C. Mastroianni, and F. Plastina. Memory-augmented hybrid quantum
reservoir computing. Phys. Rev. Appl., 24:024019, Aug 2025.
[27] Sanjib Ghosh, Kohei Nakajima, Tanjung Krisnanda, Keisuke Fujii, and Timothy C.H. Liew. Quan-
tum neuromorphic computing with reservoir computing networks.
Advanced Quantum Technologies,
4:2100053, 9 2021.
[28] Pere Mujal, Rodrigo Mart´ınez-Pe˜na, Johannes Nokkala, Jorge Garc´ıa-Beni, Gian Luca Giorgi, Miguel C.
Soriano, and Roberta Zambrini. Opportunities in quantum reservoir computing and extreme learning
machines. Advanced Quantum Technologies, 4:2100027, 8 2021.
[29] Giovanni Finocchio, Jean Anne C. Incorvia, Joseph S. Friedman, Qu Yang, Anna Giordano, Julie Grol-
lier, Hyunsoo Yang, Florin Ciubotaru, Andrii V. Chumak, Azad J. Naeemi, Sorin D. Cotofana, Riccardo
Tomasello, Christos Panagopoulos, Mario Carpentieri, Peng Lin, Gang Pan, J. Joshua Yang, Aida Todri-
Sanial, Gabriele Boschetto, Kremena Makasheva, Vinod K. Sangwan, Amit Ranjan Trivedi, Mark C.
Hersam, Kerem Y. Camsari, Peter L. McMahon, Supriyo Datta, Belita Koiller, Gabriel H. Aguilar,
Guilherme P. Tempor˜ao, Davi R. Rodrigues, Satoshi Sunada, Karin Everschor-Sitte, Kosuke Tatsumura,
Hayato Goto, Vito Puliafito, Johan ˚Akerman, Hiroki Takesue, Massimiliano Di Ventra, Yuriy V. Per-
shin, Saibal Mukhopadhyay, Kaushik Roy, I. Ting Wang, Wang Kang, Yao Zhu, Brajesh Kumar Kaushik,
Jennifer Hasler, Samiran Ganguly, Avik W. Ghosh, William Levy, Vwani Roychowdhury, and Supriyo
Bandyopadhyay. Roadmap for unconventional computing with nanotechnology. Nano Futures, 8:012001,
3 2024.
[30] Casper Gyurik, Filip Wudarski, Evan Philip, Antonio Sannia, Hossein Sadeghi, Oleksandr Kyriienko,
Davide Venturelli, and Antonio A Gentile. From quantum feature maps to quantum reservoir computing:
perspectives and applications. 2025.
[31] Tanjung, Paterek Tomasz, Liew Timothy C H Ghosh Sanjib, and Krisnanda. Realising and compressing
quantum circuits with quantum reservoir computing. Communications Physics, 4:105, 5 2021.
[32] J Settino, GG Luciano, A Di Bartolomeo, P Silvestrini, M Lisitskiy, B Ruggiero, and F Romeo. Topology-
enhanced superconducting qubit networks for in-sensor quantum information processing. Quantum Sci-
ence and Technology, 11(1):015019, 2026.
[33] Francesco Romeo and Jacopo Settino.
Probing graph topology from local quantum measurements.
Quantum Science and Technology, 11(1):01LT01, 2026.
[34] Jerome R. Busemeyer and Peter D. Bruza. Quantum Models of Cognition and Decision. Cambridge
University Press, Cambridge, 2012.
[35] E M Pothos and J R Busemeyer.
Can quantum probability provide a new direction for cognitive
modeling? Behav. Brain Sci., 36:255-274, 2013.
[36] Andrei Khrennikov. Information dynamics in cognitive, psychological, social, and anomalous phenomena.
Fundamental Theories of Physics, 138, 2004.
[37] Diederik Aerts. Quantum structure in cognition. J. Math. Psychol., 53:314-348, 2009.
[38] Luigi Accardi. Topics in quantum probability. Phys. Rep., 77:169-192, 1981.
[39] Stanley Gudder. Foundations of quantum probability. Int. J. Theor. Phys., 32:1747-1762, 1993.
31

[40] Ashish Vaswani, Noam Shazeer, Niki Parmar, Jakob Uszkoreit, Llion Jones, Aidan N Gomez,  Lukasz
Kaiser, and Illia Polosukhin.
Attention is all you need.
Advances in neural information processing
systems, 30, 2017.
[41] Claude Elwood Shannon. A mathematical theory of communication. The Bell system technical journal,
27(3):379-423, 1948.
[42] George J. Klir and Bo Yuan. Fuzzy Sets and Fuzzy Logic: Theory and Applications. Prentice Hall, 1995.
[43] John M Beggs and Dietmar Plenz. Neuronal avalanches in neocortical circuits. Journal of neuroscience,
23(35):11167-11177, 2003.
[44] Dante R Chialvo. Emergent complex neural dynamics. Nature physics, 6(10):744-750, 2010.
[45] Woodrow L Shew and Dietmar Plenz. The functional benefits of criticality in the cortex. The neurosci-
entist, 19(1):88-100, 2013.
[46] Fritz Haake. Quantum Signatures of Chaos. Springer Series in Synergetics. Springer, Berlin, 2010.
[47] Vojtˇech Havl´ıˇcek, Antonio D C´orcoles, Kristan Temme, Aram W Harrow, Abhinav Kandala, Jerry M
Chow, and Jay M Gambetta.
Supervised learning with quantum-enhanced feature spaces.
Nature,
567(7747):209-212, 2019.
[48] Michael R. Geller, Andrew Arrasmith, Zoe Holmes, Bin Yan, Patrick J. Coles, and Andrew Sornborger.
Quantum simulation of operator spreading in the chaotic ising model. Phys. Rev. E, 105:035302, 2022.
[49] Arthur E Hoerl and Robert W Kennard. Ridge regression: Biased estimation for nonorthogonal problems.
Technometrics, 12(1):55-67, 1970.
[50] George Kingsley Zipf. Human behavior and the principle of least effort. Addison-Wesley Press, Oxford,
England, 1949.
[51] Marina Nespor, Marcela Pe˜na, and Jacques Mehler. On the different roles of vowels and consonants in
speech processing and language acquisition. Lingue e linguaggio, 2(2):203-230, 2003.
[52] Onofrio Mazzarisi, Amanda de Azevedo-Lopes, Jeferson J Arenzon, and Federico Corberi. Maximal
diversity and zipf's law. Physical review letters, 127(12):128301, 2021.
[53] Karl Pearson.
On the theory of contingency and its relation to association and normal correlation,
volume 1. Cambridge University Press, 1904.
[54] George A Miller and Patricia E Nicely. An analysis of perceptual confusions among some english conso-
nants. The Journal of the Acoustical Society of America, 27(2):338-352, 1955.
[55] A. De Lorenzis, M. P. Casado, M. P. Estarellas, N. Lo Gullo, T. Lux, F. Plastina, A. Riera, and J. Settino.
Harnessing quantum extreme learning machines for image classification. Phys. Rev. Applied, 23:044024,
2025.
[56] George E. Karniadakis, Ioannis G. Kevrekidis, Lu Lu, Paris Perdikaris, Sifan Wang, and Liu Yang.
Physics-informed machine learning. Nature Reviews Physics, 3(6):422-440, 2021.
[57] Terence Tao. Topics in Random Matrix Theory, volume 132 of Graduate Studies in Mathematics. Amer-
ican Mathematical Society, Providence, RI, 2012.
[58] Yecheng Jing, Pengfei Wang, Shuai Zhang, Zhoujie Zeng, Shi-Jun Liang, and Wei Chen.
Quantum
transport reservoir computing. Phys. Rev. Appl., 24:044036, Oct 2025.
[59] Antonio Sannia, Rodrigo Mart´ınez-Pe˜na, Miguel C. Soriano, Gian Luca Giorgi, and Roberta Zambrini.
Dissipation as a resource for quantum reservoir computing. Quantum, 8:1291, 2024.
[60] E. T. Jaynes. Information theory and statistical mechanics. Phys. Rev., 106:620-630, May 1957.
32

[61] Hsin-Yuan Huang, Richard Kueng, and John Preskill. Predicting many properties of a quantum system
from very few measurements. Nature Physics, 16(10):1050-1057, 2020.
[62] Yakir Aharonov, David Z. Albert, and Lev Vaidman. How the result of a measurement of a component
of the spin of a spin-1/2 particle can turn out to be 100. Phys. Rev. Lett., 60:1351-1354, Apr 1988.
[63] Justin Dressel, Mehul Malik, Filippo M. Miatto, Andrew N. Jordan, and Robert W. Boyd. Colloquium:
Understanding quantum weak values: Basics and applications. Rev. Mod. Phys., 86:307-316, Mar 2014.
[64] Tomas Mikolov, Ilya Sutskever, Kai Chen, Greg Corrado, and Jeffrey Dean. Distributed representations
of words and phrases and their compositionality. Advances in Neural Information Processing Systems,
26, 2013.
33
