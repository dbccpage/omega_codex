# Local Green, Global Red: Evaluated Path Kernels for Composed Agent Reliability
*Boundary Sufficiency, Defect Mass, and Proposal-Weighted Trajectories*

**Author:** Jeremy H. Carroll  
**Date:** May 2026   
**Version:** v1.0 Pre-Print  

---

## Abstract

We introduce **Evaluated Path Kernels**, a finite calculus for measuring non-compositional verification in composed agent systems. The core claim is structural: local validator success is not compositional in general. In symbols, $E(\gamma_2)=1$ and $E(\gamma_1)=1$ do not imply $E(\gamma_2\star\gamma_1)=1$. Agent executions are represented as finite trajectories weighted by path cost and projected by hard evaluators. We prove a conditional kernel composition theorem: evaluated path kernels compose by summing over a declared intermediate boundary slice when paths decompose uniquely, actions add, and evaluator judgments factorize. When evaluator factorization fails, the composition law acquires a measurable residual, the **Evaluator Gluing Defect**. We derive path-level and kernel-level defect metrics and propose benchmark protocols for measuring non-compositional verifier failure, activation-density behavior in tool/expert orchestration, and Product-of-Experts versus Mixture-of-Experts reliability tradeoffs. LLM agents are the primary application target in this pre-print. We provide theorem-consistent proof fixtures, tested code, and synthetic diagnostics, but do not claim benchmark-level empirical validation. A follow-on POCv2 extends this finite calculus to proposal-weighted LLM trajectories. The central practical test is deliberately simple: for each composed trace, record local pass/fail, global pass/fail, and compute $\Delta_E=E_g-E_1E_2$. This pre-print is one layer in a broader finite-obstruction program; publication numbering of companion papers is archival rather than a claim of intrinsic logical order.

---

## Section 1 — Introduction

This paper presents a theory-to-code reliability framework that detects when local validation fails to compose into global correctness. It bridges mathematical modeling, reliability engineering, test harness design, and AI evaluation.

As Large Language Model (LLM) agents are deployed on increasingly complex, multi-step tasks, evaluating their reliability remains a critical bottleneck. Traditional benchmarks evaluate isolated tasks, but modern evaluations are shifting toward repository-scale software engineering and hardware bug repair (e.g., **HWE-Bench**), which require containerized execution and native simulation/regression flows. Empirical failure analyses of these systems reveal that agents rarely fail from simple output errors; instead, they fail due to faults in localization, hardware-semantic reasoning, and cross-artifact coordination. The theorem itself is broader than LLMs: it applies to finite composed systems with local and global evaluators.

In production, this manifests as a recurring failure mode: **agents that pass every local step check and validator but fail the global integration test**.

This paper's central sentence is:

> Local green is not global correctness. It is only evidence of global correctness when the evaluator factorizes across the composition boundary. Projection is not error; projection without residual accounting is error.

This is not merely an observation about local versus global failure. Method pluralism, finite falsifiability, and paradigm change are disciplined by obstruction accounting. When institutions outsource authority to fluent proposal systems, they confuse generation with descent. The result is not intelligence; it is unmanaged projection. This paper formalizes this phenomenon through a finite path calculus, asking the central question:

\[
\boxed{
\text{What did your system project away, and where did the residue go?}
}
\]

By treating agent execution traces as trajectories in a state space, we show that global failure can arise as a composition boundary defect from non-compositional evaluation. Reliability does not propagate across task boundaries unless the evaluator does. We define a finite evaluated path kernel, prove its exact gluing law under stated assumptions, identify the residual defect when those assumptions fail, and establish a quantitative reliability calculus to analyze agent failure, verifier composition, and tool orchestration.

### Section 1.1 — A Finite Path Integral for LLMs

This paper gives a finite, non-mystical path-integral formalism for LLMs:

*   LLMs induce finite proposal measures over trajectories.
*   Evaluator projection turns those trajectories into an evaluated partition function.
*   No phase means this is not a quantum-mechanical model of the LLM.
*   Composition fails when boundary sufficiency/factorization fails.

\[
Z_{\lambda,\mu}^{\theta}(x \to y) = \sum_{\gamma: x \to y} E(\gamma) P_{\theta}(\gamma) e^{-\lambda C[\gamma] - \mu R[\gamma]}.
\]

This directly extends the EPK paper, where local validator success is already shown not to imply global composed success:
\[
E(\gamma_1)=1,E(\gamma_2)=1 \not\Rightarrow E(\gamma_2 \star \gamma_1)=1.
\]

---

### Section 1.2 — Canonical Counterexample

The failure mode can be stated in one finite counterexample:
\[
E(\gamma_1)=1,\quad E(\gamma_2)=1,\quad E(\gamma_2\star\gamma_1)=0.
\]
Then:
\[
\Delta_{\mathrm{Eval}}=E(\gamma_2\star\gamma_1)-E(\gamma_2)E(\gamma_1)=-1.
\]
Equivalently, for a one-sample fixture:
\[
\mathrm{LPR}=1.0,\quad \mathrm{GPR}=0.0,\quad \mathrm{NGD}=1.0.
\]
This is the local-green/global-red pattern. The remainder of the paper formalizes exactly when it can and cannot occur.

---

### Section 1.3 — Program Context

This paper sits inside a broader program on finite obstruction and compositional reliability. The relation used here is structural, not chronological:
1. projection/factorization can induce non-compositional obstruction in reduced coordinates,
2. declared observer assumptions constrain admissible defect geometry,
3. agent trajectory reliability inherits these obstructions as path-space composition defects.

Accordingly, this document uses the projection and diagnostic-classification results as formal context, without requiring any intrinsic ordering claim across companion papers.

---

### Section 1.4 — Representational Nature of LLMs

To contextualize this path integral formulation, we must clarify the structural limits of the systems generating these trajectories.

\[
Z_{\lambda,\mu}^{\theta}(x \to y) = \sum_{\gamma: x \to y} E(\gamma) P_{\theta}(\gamma) e^{-\lambda C[\gamma] - \mu R[\gamma]}
\]

This notation resembles a quantum path integral, but there are critical structural differences:
*   **No complex phase**
*   **No interference**
*   **No Born rule**
*   **No wavefunction**

This is a partition function over proposals, not a physical amplitude system. The formalism used here contains no hidden quantum structure: only nonnegative trajectory weights and evaluator projection.

This motivates a separation between proposal geometry and evaluator logic:
\[
\text{Geometry} = (\Gamma,\;P_\theta,\;\Phi)
\quad\perp\quad
\text{Logic} = E(\gamma) \in \{0,1\}
\]
\[
\boxed{
\text{Proposal geometry does not by itself certify truth; correctness is imposed by the declared evaluator.}
}
\]

Because local logical validity does not compose into global validity ($E_1=1, E_2=1, E_g=0$), truth is not internally stabilized inside the system. Acceptance is applied to trajectories, not stored in the system. Authority is therefore an external selection over generated paths. A system that does not enforce compositional validity does not by itself provide authority over composed outputs. In practice, correctness emerges from shared evaluation protocols, not isolated internal states.

**Position Statement:**
LLMs implement a finite trajectory aggregation system analogous in form to a path integral, but lacking phase, interference, and the Born rule. They define a geometry over possible trajectories via proposal distributions, while correctness is imposed by external evaluators. Because local correctness does not compose, 
\[
\boxed{
\text{Internal state is not authority-bearing without evaluator composition and terminal validation.}
}
\]
Thus, authority does not reside within the model, but emerges through external evaluation and composition.

\[
\boxed{
\text{LLMs generate geometry; logic is applied to the result.}
}
\]

---

## Section 2 — Evaluated Path Kernels

Let $\mathsf S$ be a finite state space. For states $S_a,S_b\in\mathsf S$, let $\Omega(S_a,S_b)$ be the finite set of agent trajectories from $S_a$ to $S_b$. A trajectory may include model calls, tool calls, file edits, verifier calls, test runs, or policy checks.

Each path $\gamma \in \Omega(S_a, S_b)$ has:
*   An cumulative path cost, risk, or resource consumption:
    \[
    \mathcal A[\gamma] \in \mathbb R_{\ge 0}.
    \]
*   A hard evaluator gate (e.g., unit test, compiler, linter):
    \[
    \mathbf 1_{\mathrm{EvalPass}}(\gamma) \in \{0, 1\}.
    \]

We define the **evaluated path kernel** as the total evaluated proposal mass:
\[
\boxed{
Z_\theta(S_b\mid S_a) = \sum_{\gamma\in\Omega(S_a,S_b)} \mathbf 1_{\mathrm{EvalPass}}(\gamma) e^{-\beta\mathcal A[\gamma]}.
}
\]
The subscript $\theta$ denotes the proposal policy or agent system that generates the finite trajectory set and associated costs; the theorem below depends only on realized finite path records. The parameter $\beta \ge 0$ is an inverse-temperature weight controlling how strongly path cost suppresses evaluated mass.

Interpretation:
\[
\boxed{
Z_\theta(S_b\mid S_a) = \text{total evaluated proposal mass from } S_a \text{ to } S_b.
}
\]
This is not a metaphor; it is a finite kernel over agent states where proposal dynamics do not create authority.

---

## Section 3 — Kernel Composition Theorem

The fundamental question is whether evaluated mass over composed trajectories can be recovered from evaluated mass over sub-trajectories.

Let $S_a, S_c \in \mathsf S$. We define three structural conditions:

### G1. Unique intermediate decomposition over a boundary slice
Let $\mathsf B \subseteq \mathsf S$ be a declared intermediate boundary slice (or cut) in the state space. Every path $\gamma: S_a \to S_c$ decomposes uniquely through some state $S_b \in \mathsf B$:
\[
\gamma = \gamma_2 \star \gamma_1,
\]
with $\gamma_1: S_a \to S_b$ and $\gamma_2: S_b \to S_c$. Equivalently, the path space decomposes as a disjoint union:
\[
\Omega(S_a, S_c) \cong \bigsqcup_{S_b\in\mathsf B} \Omega(S_b,S_c) \times \Omega(S_a,S_b).
\]
This slice formulation avoids the objection that paths may pass through multiple intermediate states arbitrarily.

### G2. Action additivity
\[
\mathcal A[\gamma_2 \star \gamma_1] = \mathcal A[\gamma_2] + \mathcal A[\gamma_1].
\]

### G3. Evaluator factorization
\[
\mathbf 1_{\mathrm{EvalPass}}(\gamma_2\star\gamma_1) = \mathbf 1_{\mathrm{EvalPass}}(\gamma_2) \mathbf 1_{\mathrm{EvalPass}}(\gamma_1).
\]

### Theorem — Evaluated Path-Kernel Composition
Under conditions G1–G3, the evaluated path kernels compose under finite matrix multiplication:
\[
\boxed{
Z_\theta(S_c\mid S_a) = \sum_{S_b\in\mathsf B} Z_\theta(S_c\mid S_b) Z_\theta(S_b\mid S_a).
}
\]

### Proof:
By definition:
\[
Z_\theta(S_c\mid S_a) = \sum_{\gamma\in\Omega(S_a,S_c)} \mathbf 1_{\mathrm{EvalPass}}(\gamma) e^{-\beta\mathcal A[\gamma]}.
\]
By unique intermediate decomposition G1, every path decomposes uniquely through some $S_b \in \mathsf B$ as $\gamma = \gamma_2 \star \gamma_1$. Thus:
\[
Z_\theta(S_c\mid S_a) = \sum_{S_b\in\mathsf B} \sum_{\gamma_1:S_a\to S_b} \sum_{\gamma_2:S_b\to S_c} \mathbf 1_{\mathrm{EvalPass}}(\gamma_2\star\gamma_1) e^{-\beta\mathcal A[\gamma_2\star\gamma_1]}.
\]
By evaluator factorization G3:
\[
\mathbf 1_{\mathrm{EvalPass}}(\gamma_2\star\gamma_1) = \mathbf 1_{\mathrm{EvalPass}}(\gamma_2)\mathbf 1_{\mathrm{EvalPass}}(\gamma_1).
\]
By action additivity G2:
\[
e^{-\beta\mathcal A[\gamma_2\star\gamma_1]} = e^{-\beta(\mathcal A[\gamma_2]+\mathcal A[\gamma_1])} = e^{-\beta\mathcal A[\gamma_2]} e^{-\beta\mathcal A[\gamma_1]}.
\]
Substitute:
\[
Z_\theta(S_c\mid S_a) = \sum_{S_b\in\mathsf B} \sum_{\gamma_1:S_a\to S_b} \sum_{\gamma_2:S_b\to S_c} \mathbf 1_{\mathrm{EvalPass}}(\gamma_2)\mathbf 1_{\mathrm{EvalPass}}(\gamma_1) e^{-\beta\mathcal A[\gamma_2]} e^{-\beta\mathcal A[\gamma_1]}.
\]
Since all sums are finite, we factor:
\[
Z_\theta(S_c\mid S_a) = \sum_{S_b\in\mathsf B} \left( \sum_{\gamma_2:S_b\to S_c} \mathbf 1_{\mathrm{EvalPass}}(\gamma_2) e^{-\beta\mathcal A[\gamma_2]} \right) \left( \sum_{\gamma_1:S_a\to S_b} \mathbf 1_{\mathrm{EvalPass}}(\gamma_1) e^{-\beta\mathcal A[\gamma_1]} \right).
\]
By definition:
\[
\sum_{\gamma_2:S_b\to S_c} \mathbf 1_{\mathrm{EvalPass}}(\gamma_2) e^{-\beta\mathcal A[\gamma_2]} = Z_\theta(S_c\mid S_b),
\]
and
\[
\sum_{\gamma_1:S_a\to S_b} \mathbf 1_{\mathrm{EvalPass}}(\gamma_1) e^{-\beta\mathcal A[\gamma_1]} = Z_\theta(S_b\mid S_a).
\]
Thus:
\[
Z_\theta(S_c\mid S_a) = \sum_{S_b\in\mathsf B} Z_\theta(S_c\mid S_b) Z_\theta(S_b\mid S_a). \quad \blacksquare
\]

---

## Section 4 — Evaluator Gluing Defect

The theorem is only true when evaluation and action costs compose cleanly. In real-world systems, evaluators often fail to factorize because steps depend on context. 

We define the **Evaluator Gluing Defect** as:
\[
\boxed{
\Delta_{\mathrm{Eval}}(\gamma_1, \gamma_2) := \mathbf 1_{\mathrm{EvalPass}}(\gamma_2 \star \gamma_1) - \mathbf 1_{\mathrm{EvalPass}}(\gamma_2) \mathbf 1_{\mathrm{EvalPass}}(\gamma_1).
}
\]
Since each evaluator is binary, the defect is restricted to:
\[
\Delta_{\mathrm{Eval}}(\gamma_1, \gamma_2) \in \{-1, 0, 1\}.
\]
The safety-critical failure mode is:
\[
\mathbf 1_{\mathrm{EvalPass}}(\gamma_1) = 1, \quad \mathbf 1_{\mathrm{EvalPass}}(\gamma_2) = 1, \quad \text{but} \quad \mathbf 1_{\mathrm{EvalPass}}(\gamma_2\star\gamma_1) = 0 \quad\implies\quad \boxed{\Delta_{\mathrm{Eval}}(\gamma_1, \gamma_2) = -1.}
\]
This represents a non-compositional verification failure (both local steps passed, but the composed task failed).

Similarly, costs may not compose additively. We define the **Action Gluing Defect** as:
\[
\boxed{
\Delta_A(\gamma_1, \gamma_2) := \mathcal A[\gamma_2 \star \gamma_1] - \mathcal A[\gamma_2] - \mathcal A[\gamma_1].
}
\]

### Defect-Corrected Kernel Formula

If action additivity G2 holds but evaluator factorization G3 fails, we write:
\[
\mathbf 1_{\mathrm{EvalPass}}(\gamma_2 \star \gamma_1) = \mathbf 1_{\mathrm{EvalPass}}(\gamma_2) \mathbf 1_{\mathrm{EvalPass}}(\gamma_1) + \Delta_{\mathrm{Eval}}(\gamma_1, \gamma_2).
\]
Substituting into the definition of $Z_\theta(S_c\mid S_a)$:
\[
Z_\theta(S_c\mid S_a) = \sum_{S_b\in\mathsf B} Z_\theta(S_c\mid S_b) Z_\theta(S_b\mid S_a) + R_{\mathrm{Eval}}(S_c, S_a),
\]
where the evaluator residual is:
\[
\boxed{
R_{\mathrm{Eval}}(S_c, S_a) = \sum_{S_b\in\mathsf B} \sum_{\gamma_1:S_a\to S_b} \sum_{\gamma_2:S_b\to S_c} \Delta_{\mathrm{Eval}}(\gamma_1, \gamma_2) e^{-\beta(\mathcal A[\gamma_2]+\mathcal A[\gamma_1])}.
}
\]
Thus, the failure of kernel composition is exactly tracked by the residual:
\[
\boxed{
Z_\theta(S_c\mid S_a) - \sum_{S_b\in\mathsf B} Z_\theta(S_c\mid S_b) Z_\theta(S_b\mid S_a) = R_{\mathrm{Eval}}(S_c, S_a).
}
\]
A sufficient, pointwise condition for composition is:
\[
\boxed{
\Delta_{\mathrm{Eval}}(\gamma_1, \gamma_2) = 0 \quad \forall \gamma_1, \gamma_2 \implies R_{\mathrm{Eval}} = 0.
}
\]
We note that $R_{\mathrm{Eval}} = 0$ means no net weighted residual, not necessarily no local gluing defects. Pointwise evaluator factorization is not guaranteed because positive and negative defects can cancel in the aggregate residual sum. This makes tracking pointwise absolute metrics (such as the Negative, Positive, Zero, and absolute Evaluator Gluing Defect rates) essential, as average/aggregate indicators can mask localized non-compositional failures.

If both G2 and G3 fail, the fully corrected kernel formula is:
\[
\boxed{
Z_\theta(S_c\mid S_a) = \sum_{S_b\in\mathsf B} \sum_{\gamma_1, \gamma_2} \left[ \mathbf 1_{\mathrm{EvalPass}}(\gamma_2)\mathbf 1_{\mathrm{EvalPass}}(\gamma_1) + \Delta_{\mathrm{Eval}}(\gamma_1, \gamma_2) \right] e^{-\beta(\mathcal A[\gamma_2]+\mathcal A[\gamma_1])} e^{-\beta\Delta_A(\gamma_1, \gamma_2)}.
}
\]
This characterizes two independent failure channels:
*   $\Delta_{\mathrm{Eval}} \ne 0 \implies$ Evaluation fails to compose.
*   $\Delta_A \ne 0 \implies$ Cost/risk accounting fails to compose.

---

## Section 5 — Metrics

For $N$ sampled composed trajectories $(\gamma_{1,i}, \gamma_{2,i})$, we define:

*   **Joint Local Pass Rate (LPR)**: The rate at which both local segments pass verification:
    \[
    \mathrm{LPR} = \frac{1}{N} \sum_{i=1}^N \mathbf 1_{\mathrm{EvalPass}}(\gamma_{1,i}) \mathbf 1_{\mathrm{EvalPass}}(\gamma_{2,i}).
    \]
*   **Global Pass Rate (GPR)**: The rate at which the composed path passes the global check:
    \[
    \mathrm{GPR} = \frac{1}{N} \sum_{i=1}^N \mathbf 1_{\mathrm{EvalPass}}(\gamma_{2,i} \star \gamma_{1,i}).
    \]
*   **Negative Gluing Defect Rate (NGD)** (safety-critical hidden failures):
    \[
    \mathrm{NGD} = \frac{1}{N} \sum_{i=1}^N \mathbf 1\left[ \mathbf 1_{\mathrm{EvalPass}}(\gamma_{1,i})=1 \wedge \mathbf 1_{\mathrm{EvalPass}}(\gamma_{2,i})=1 \wedge \mathbf 1_{\mathrm{EvalPass}}(\gamma_{2,i}\star\gamma_{1,i})=0 \right].
    \]
    Because hidden failure is exactly the $\Delta_{\mathrm{Eval}}(\gamma_{1,i}, \gamma_{2,i}) = -1$ case:
    \[
    \boxed{
    \mathrm{NGD} = \frac{1}{N} \sum_{i=1}^N \mathbf 1\left[ \Delta_{\mathrm{Eval}}(\gamma_{1,i}, \gamma_{2,i}) = -1 \right].
    }
    \]
*   **Evaluator Defect Mass**:
    \[
    \mathrm{GPR} - \mathrm{LPR} = \frac{1}{N} \sum_{i=1}^N \Delta_{\mathrm{Eval}}(\gamma_{1,i}, \gamma_{2,i}).
    \]
*   **Positive Gluing Defect Rate (PGD)** (rescue effects / global-only success):
    \[
    \mathrm{PGD} = \frac{1}{N} \sum_{i=1}^N \mathbf 1\left[ \Delta_{\mathrm{Eval}}(\gamma_{1,i}, \gamma_{2,i}) = 1 \right].
    \]
*   **Zero Defect Rate (ZDR)** (exact local-global composition agreement):
    \[
    \mathrm{ZDR} = \frac{1}{N} \sum_{i=1}^N \mathbf 1\left[ \Delta_{\mathrm{Eval}}(\gamma_{1,i}, \gamma_{2,i}) = 0 \right].
    \]
*   **Absolute Evaluator Gluing Defect Rate (EGD)** (absolute non-compositionality rate):
    \[
    \mathrm{EGD} = \frac{1}{N} \sum_{i=1}^N \mathbf 1\left[ \Delta_{\mathrm{Eval}}(\gamma_{1,i}, \gamma_{2,i}) \neq 0 \right] = \mathrm{NGD} + \mathrm{PGD}.
    \]
    The defect rate partition satisfies the unity identity:
    \[
    \mathrm{NGD} + \mathrm{PGD} + \mathrm{ZDR} = 1.
    \]
*   **Residual Kernel Error (RKE)**:
    \[
    \boxed{
    \mathrm{RKE} := \left| Z_\theta(S_c\mid S_a) - \sum_{S_b\in\mathsf B} Z_\theta(S_c\mid S_b) Z_\theta(S_b\mid S_a) \right|.
    }
    \]
*   **Normalized Residual Kernel Error (nRKE)**:
    \[
    \boxed{
    \mathrm{nRKE} := \frac{\left| Z_\theta(S_c\mid S_a) - \sum_{S_b\in\mathsf B} Z_\theta(S_c\mid S_b) Z_\theta(S_b\mid S_a) \right|}{Z_\theta(S_c\mid S_a) + \epsilon}.
    }
    \]
    This directly measures how badly local kernel composition misestimates global success.

---

## Section 6 — Predictions

### 6.1 Prediction 1: Evaluator Gluing Defect Dominance
**Hypothesis:** There exist repository-scale agentic tasks where the local step success rate remains high, but the global integration pass rate is low. This gap is explained by the evaluator gluing defect:
\[
\boxed{
\Delta_{\mathrm{Eval}} \text{ can predict global agent failure better than local step accuracy.}
}
\]
This explains failure modes in benchmarks like **HWE-Bench**, where agents successfully generate locally valid modifications to individual HDL files but fail to resolve cross-artifact dependencies, resulting in compilation or simulation failures upon composition.

### 6.2 Prediction 2: Activation Density Reversal (Model Condition)
Let $\alpha = M/M_{\max} \in [0, 1]$ represent active support density of tools/experts in an agentic system. Let base capability $C(\alpha)$ increase with $\alpha$:
\[
C'(\alpha) > 0.
\]
Let the coupling defect $D(\alpha)$ also increase with $\alpha$:
\[
D'(\alpha) > 0.
\]
Define actual success as $S(\alpha) = C(\alpha)(1 - D(\alpha))$. Taking the derivative:
\[
S'(\alpha) = C'(\alpha)(1 - D(\alpha)) - C(\alpha)D'(\alpha).
\]
The reversal threshold $\alpha^*$ satisfies the equilibrium condition:
\[
\boxed{
C'(\alpha^*)(1 - D(\alpha^*)) = C(\alpha^*)D'(\alpha^*).
}
\]
For $\alpha < \alpha^*$, we have $S'(\alpha) > 0$. For $\alpha > \alpha^*$, we have $S'(\alpha) < 0$.
\[
\boxed{
\text{More active tools help until marginal capability gain is exceeded by marginal compositional defect.}
}
\]
This is a conditional model prediction, not an empirical law. Depending on the regime, observed synthetic or empirical curves may be monotone or may exhibit an interior optimum.

### 6.3 Prediction 3: PoE vs. MoE Reliability Tradeoff
We distinguish between Mixture of Experts (OR-like routing) and Product of Experts (AND-like constraint conjoining).

#### Mixture of Experts (MoE)
\[
p_{\mathrm{MoE}}(W\mid x) = \sum_e g_e(x)\,p_e(W), \quad g_e(x)\ge 0, \quad \sum_e g_e(x)=1.
\]

#### Product of Experts (PoE)
\[
p_{\mathrm{PoE}}(W) = \frac{\prod_e p_e(W)}{\sum_{\eta}\prod_e p_e(\eta)}.
\]
If each expert has action/energy form $p_e(W) = \frac{e^{-J_e(W)}}{Z_e}$, then:
\[
p_{\mathrm{PoE}}(W) = \frac{e^{-\sum_e J_e(W)}}{\sum_\eta e^{-\sum_e J_e(\eta)}} \quad\implies\quad \boxed{J_{\mathrm{PoE}}(W) = \sum_e J_e(W).}
\]
If any expert imposes a hard rejection ($J_k(W) = +\infty$), it forces $p_{\mathrm{PoE}}(W) = 0$.
\[
\boxed{
\text{PoE suppresses any path rejected by any hard expert.}
}
\]
This yields the qualitative tradeoff:
\[
\boxed{
\text{PoE reduces false success by conjunction, but increases false refusal by overconstraint.}
}
\]

---

## Section 7 — Benchmark Protocol

To transition this framework from abstract mathematical definitions to empirical testing, we outline a two-layered verification strategy: (1) instrument existing industry-standard agent benchmarks as external testbeds, and (2) extract and measure the trajectory parameters $\gamma = \gamma_k \star \dots \star \gamma_1$ to record local pass, global pass, action cost, and gluing defects.

### 7.1 Target Benchmark Mapping
We identify and rank six prominent agent execution benchmarks based on their suitability for verifying evaluated path-kernel composition:

| Rank | Benchmark | Trajectory Split ($\gamma_1 \to \gamma_2$) | Local Evaluator ($E$) | Global Evaluator | Why it is useful for Path-Kernel verification |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **1** | **SWE-bench Verified** | $\gamma_1$: Candidate patch edit  <br>$\gamma_2$: Test file adaptation | Local syntax, linting, tests touching modified files | Full execution of repository fail-to-pass test suite | Clean software repair; clear local/global test split; high industry relevance. |
| **2** | **HWE-Bench** | $\gamma_1$: Fault localization + edit <br>$\gamma_2$: Testbench / dependent RTL edit | Syntax, module compile, local isolated testbench | Full project regression and hardware native simulation | Strongest cross-artifact coordination; native execution checks for RTL. |
| **3** | **$\tau$-bench** | $\gamma_1$: Dynamic tool-use dialogue <br>$\gamma_2$: DB update / state modification | API call schemas, local rule compliance checks | Database final state validation against goal state | Evaluates tool-agent-user interaction, policy following, and state consistency. |
| **4** | **OSWorld** | $\gamma_1$: OS file/app action <br>$\gamma_2$: App-to-app workflow gluing | GUI grounding validation, step-wise exit status | Application-native state script evaluation | Real computer tasks; best for multi-application data piping and execution checks. |
| **5** | **WebArena** | $\gamma_1$: Navigation/form filling <br>$\gamma_2$: Terminal transaction execution | HTML schema check, DOM state change validator | Functional state match on e-commerce/development site | Realistic web tasks; isolates UI element interaction correctness from task success. |
| **6** | **AgentBench** | $\gamma_1$: Multi-turn dialogue / logic <br>$\gamma_2$: Execution step proposal | Output schema syntax, environment response code | Interactive task environment terminal evaluation | Broad-spectrum verification across logic, code, and game-like agent tasks. |

For formal publication, each benchmark entry should include a citation to its primary paper/repository.

---

### 7.2 Concrete Experimental Designs

#### Design 1: SWE-bench Local-vs-Global Patch Study
*   **Protocol**: For 100 SWE-bench Verified tasks, generate candidate patches. For each patch, run local validators: static linters (e.g., Flake8, Ruff), type-checkers (Mypy), and unit tests within the modified subdirectories. Then execute the global benchmark suite (the official repository-wide tests).
*   **Metrics**: Calculate $\mathrm{LPR}$ (rate of passing all local syntax/unit tests), $\mathrm{GPR}$ (rate of passing the full suite), and the defect $\mathrm{NGD}$ where patches pass local linting but break global regressions.
*   **Hypothesis**: Local patch validity significantly overestimates global software repair success due to cross-module interactions.

#### Design 2: HWE-Bench Cross-Artifact Gluing Study
*   **Protocol**: Segment agent trajectories on hardware fix tasks into localized file modifications ($\gamma_1$) and dependent testbench edits ($\gamma_2$). Evaluate $\gamma_1$ using local HDL syntax check (e.g., Verilator) and $\gamma_2$ using local module compilation. Run the global simulator over the complete hardware project regression suite.
*   **Metrics**: Track $\Delta_{\mathrm{Eval}}$ and $\mathrm{RKE}$ across bug repairs.
*   **Hypothesis**: High-coupling tasks (e.g., editing bus widths or module ports) display a larger gluing defect than low-coupling tasks (e.g., modifying internal logic gates).

#### Design 3: $\tau$-bench Policy Composition Study
*   **Protocol**: For tool-use episodes, evaluate each tool call API format and conversation turn for local policy compliance (e.g., verifying if the agent outputted correct warning messages). Evaluate the global trajectory using the annotated database goal state validation.
*   **Metrics**: Measure LPR (valid API calls + locally coherent sentences) vs. GPR (valid database state transition).
*   **Hypothesis**: Tool call syntactic correctness and local dialog safety do not compose to ensure transaction accuracy.

#### Design 4: Activation Density Reversal Study
*   **Protocol**: Execute SWE-bench or $\tau$-bench tasks under varying expert/tool activation densities:
    \[
    \alpha = \frac{\text{active tools/experts}}{\text{available tools/experts}} \in [0, 1].
    \]
    Vary the tool schema counts in the system prompt ($M \in \{1, 2, 4, 6, 10\}$).
*   **Metrics**: Measure actual success rate $S(\alpha)$ and gluing defect rate $\mathrm{NGD}$.
*   **Hypothesis**: Success rate will peak at $\alpha^*$ and decline as tool schema overhead introduces cross-coupling conflicts, causing $\mathrm{NGD}$ to rise.

#### Design 5: Product-of-Experts vs. Mixture-of-Experts Verifier Stacks
*   **Protocol**: On a test set of SWE-bench patches, compare two verification frameworks:
    *   *MoE-style routing*: A gating model chooses a single validator to verify a patch.
    *   *PoE-style stacking*: All validators (linter, compiler, test runner) must pass concurrently.
*   **Metrics**: Track global success, false-success (hallucination), and false-refusal rates.
*   **Hypothesis**: PoE suppresses hallucinated patch success to near-zero but significantly increases the refusal rate (no valid path authorized).

---

### 7.3 Synthetic Diagnostic Simulation
We ran theorem-consistent synthetic diagnostics (with $N=1000$ trials) across varying coupling conflict probabilities, expert activation counts, and routing architectures. These are **SyntheticSimulation** artifacts used for consistency checks; they are not empirical benchmark traces.

#### Table 1A: Synthetic Diagnostic Metrics (LPR vs. GPR and NGD)
| Coupling Conflict Prob | Joint Local Pass Rate (LPR) | Global Pass Rate (GPR) | Avg $\Delta_{\mathrm{Eval}}$ | Obstructed Paths (NGD) |
| :--- | :--- | :--- | :--- | :--- |
| 0.00 | 82.0% | 82.0% | 0.0000 | 0.0% |
| 0.15 | 84.5% | 71.1% | -0.1340 | 13.4% |
| 0.35 | 83.3% | 56.7% | -0.2660 | 26.6% |
| 0.60 | 84.1% | 35.0% | -0.4910 | 49.1% |

*Analysis:* Increasing coupling conflict causes global success to drop from $82.0\%$ to $35.0\%$, while joint local accuracy remains near $\approx 82\%-84\%$. The gap $\mathrm{GPR} - \mathrm{LPR}$ equals average defect $\Delta_{\mathrm{Eval}}$ by identity.

#### Table 1B: Exact Boundary-Product Fixture (Kernel Composition Residual)
| Fixture Type | $Z_{\mathrm{actual}}(S_c\mid S_a)$ | $\sum_{S_b\in\mathsf B} Z(S_c\mid S_b)Z(S_b\mid S_a)$ | RKE | nRKE |
| :--- | :--- | :--- | :--- | :--- |
| Exact composition fixture (G1/G2/G3 satisfied) | exact | exact | 0.0000 | 0.0% |
| Hidden-failure exact fixture ($E_1=1,E_2=1,E_g=0$, $A_1=0.5$, $A_2=1.0$) | 0.00000 | $e^{-1.5}\approx0.22313$ | 0.22313 | $\approx2.2313\times10^{11}$ (with $\epsilon=10^{-12}$) |

*RKE policy:* In this work, RKE/nRKE are reported only when kernels are computed from explicit segment/composed-path records forming an exact boundary-product fixture (or equivalent empirical trace). For sampled synthetic path diagnostics without exact kernel construction, RKE is omitted as `not_computed`. The large nRKE value in the zero-actual-mass case is diagnostic and reflects normalization by $\epsilon$.

#### Table 2: Synthetic Activation-Density Diagnostic
| Active Experts ($M$) | Base Capability | Cross-Coupling Conflict | Actual Success Rate | Calculated Defect |
| :--- | :--- | :--- | :--- | :--- |
| 1 | 73.2% | 13.9% | **63.0%** (Peak) | -0.1020 |
| 2 | 78.8% | 25.9% | 58.4% | -0.2041 |
| 4 | 85.0% | 45.1% | 46.6% | -0.3833 |
| 6 | 87.7% | 59.3% | 35.7% | -0.5206 |
| 10 | 89.5% | 77.7% | 20.0% | -0.6956 |

*Analysis:* In this synthetic parameter regime, activating more experts improves base capability (from $73.2\%$ to $89.5\%$) while cross-coupling conflict grows rapidly, and actual success decreases after the first point. This is a diagnostic model behavior, not an empirical universal law.

#### Table 3: Prediction 3 Simulation (PoE vs. MoE Tradeoffs)
| Architecture | Success (Pass) Rate | False-Success Rate | Refusal Rate |
| :--- | :--- | :--- | :--- |
| **MoE Routing** (Single Expert) | 75.9% | 6.2% | 0.0% |
| **PoE Stacking** (Consensus) | 70.0% | **0.3%** | **30.0%** |

*Analysis:* PoE consensus suppresses false-success rate down to $0.3\%$ (compared to $6.2\%$ for MoE), but at the cost of a $30.0\%$ refusal rate where no valid path is authorized.

---

### 7.4 What Counts as Evidence in Empirical Runs?
We establish the following criteria for validating the predictions in empirical runs:
1.  **Metric Divergence**: $\mathrm{LPR}$ remains high and stable, but $\mathrm{GPR}$ decreases as the system size or coupling complexity increases, yielding a high negative gluing defect rate ($\mathrm{NGD}$).
2.  **Predictive Dominance**: $\mathrm{NGD}$ and (where computable from exact kernel records) $\mathrm{RKE}$ predict terminal task failure with a higher F1-score or Area Under ROC Curve (AUC) than individual baseline metrics such as step-wise model confidence, number of tool invocations, or patch edit distance.
3.  **Optimum Concentration**: Plotting actual task success $S(\alpha)$ against tool exposure density reveals a concave shape, with a statistically significant negative slope for values of $\alpha > \alpha^*$.

### 7.5 Minimal Implementation Contract
The accompanying POC is a correctness-tested finite calculus harness, not an agent framework. It implements finite states and composed paths, computes $\Delta_{\mathrm{Eval}}$, validates the metric identities, computes exact kernel residuals only from explicit kernel records, and labels sampled diagnostics as `SyntheticSimulation`.

---

## Section 8 — Design Implications

The primary alignment and system engineering lessons of this path calculus are:

### 1. Verification Boundaries
Optimizing local step alignment or safety filters is insufficient. If the verifier does not compose ($\Delta_{\mathrm{Eval}} \ne 0$), systems optimized against local filters can admit trajectories that pass locally but fail globally. Safety checks must be enforced at the boundary of composition.

### 2. The Terminal Verification Guardrail
Neither MoE nor PoE creates authority; they only reshape proposal and evaluation mass over the plan space. MoE and PoE reshape proposal and evaluation mass, but final deployment confidence still requires replay, global validation, and terminal approval.

\[
\boxed{
\mathrm{MoE} = \text{choose/blend among expert path kernels.}
}
\]
\[
\boxed{
\mathrm{PoE} = \text{multiply expert path weights, adding expert obstructions.}
}
\]
\[
\boxed{
\text{MoE controls active support }(\alpha).
}
\]
\[
\boxed{
\text{PoE controls admissible mass by conjoined constraints.}
}
\]

### 3. Scope of Claims
This calculus does not claim that all agent failure is verifier non-compositionality. It isolates one measurable failure channel: the gap between local evaluator success and global composed success. Other failure modes include insufficient search, bad state representation, weak base models, missing tools, and incorrect global evaluators.

In expectation terms, the distinction is explicit:
\[
\mathrm{LPR} \approx \mathbb E[E_1E_2],\qquad \mathrm{GPR} \approx \mathbb E[E_g].
\]
These coincide only when $E_g = E_1E_2$ on the measured distribution.

### 4. Benchmark Sufficiency Condition
A benchmark that reports only local tool/test success is incomplete as a reliability measure unless it also:
1. proves evaluator factorization across the declared composition boundary, or
2. measures global composition defects (for example, NGD/PGD/EGD and, where exact kernels are available, RKE/nRKE).

### 5. Reproducibility Challenge

Take any composed agent pipeline with at least two locally validated stages and one global task evaluator. For each trajectory, record:
\[
E_1 \in \{0,1\},\quad E_2 \in \{0,1\},\quad E_g \in \{0,1\}.
\]
Compute:
\[
\Delta_{\mathrm{Eval}} = E_g - E_1E_2.
\]
Then report:
\[
\mathrm{LPR},\quad \mathrm{GPR},\quad \mathrm{NGD},\quad \mathrm{PGD},\quad \mathrm{ZDR},\quad \mathrm{EGD}.
\]
Interpretation:
* If $\mathrm{NGD} > 0$, local validation is hiding global failures.
* If $\mathrm{PGD} > 0$, global evaluation rescues cases local validators rejected.
* If $\mathrm{EGD} > 0$, evaluator behavior is non-compositional across the measured boundary.
* If $\mathrm{EGD} = 0$, local/global evaluation agrees compositionally on the measured distribution (or the test distribution does not expose non-compositionality).

One-day implementation protocol:

```text
For each agent trajectory:
1. Record local stage-1 pass: E1 in {0,1}
2. Record local stage-2 pass: E2 in {0,1}
3. Record global/composed pass: Eg in {0,1}

Compute:
local_product = E1 * E2
delta_eval = Eg - local_product

Report:
LPR = mean(local_product)
GPR = mean(Eg)
NGD = mean(delta_eval == -1)
PGD = mean(delta_eval == 1)
ZDR = mean(delta_eval == 0)
EGD = NGD + PGD

Mandatory identity check:
GPR - LPR = mean(delta_eval)
```

We do not ask the reader to accept a benchmark claim; we ask the reader to compute a defect that their own traces already contain.

### 8.6 Five-Trace Phone Test

The defect can be computed without a benchmark harness. Take five composed traces. For each trace record:

\[
E_1=\text{local stage 1 passed},\quad
E_2=\text{local stage 2 passed},\quad
E_g=\text{global composed task passed}.
\]

| Trace | \(E_1\) | \(E_2\) | \(E_1E_2\) | \(E_g\) | \(\Delta_E=E_g-E_1E_2\) |
|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 1 | 1 | 1 | 0 |
| 2 | 1 | 1 | 1 | 0 | -1 |
| 3 | 1 | 1 | 1 | 0 | -1 |
| 4 | 1 | 0 | 0 | 0 | 0 |
| 5 | 0 | 1 | 0 | 0 | 0 |

Then:

\[
\mathrm{LPR}=\frac{1+1+1+0+0}{5}=\frac35=0.60.
\]

\[
\mathrm{GPR}=\frac{1+0+0+0+0}{5}=\frac15=0.20.
\]

\[
\mathbb E[\Delta_E]=\frac{0-1-1+0+0}{5}=-0.40.
\]

The identity check holds:

\[
\mathrm{GPR}-\mathrm{LPR}=0.20-0.60=-0.40=\mathbb E[\Delta_E].
\]

The negative gluing defect rate is:

\[
\mathrm{NGD}=\frac{2}{5}=0.40.
\]

Interpretation: the local dashboard reports a 60% joint local pass rate, but the global task succeeds only 20% of the time. Forty percent of all traces are local-green/global-red hidden failures. No model internals are needed to compute this. The only required data are local pass/fail and global pass/fail records.

If a reliability dashboard can report local pass rate, it can report this defect. If it does not, it is not measuring composed reliability. A dashboard that reports local pass rate but not $\Delta_E$, NGD, or GPR is reporting local activity, not composed reliability.

The same pattern appears in runtime data systems: a local cache repair can execute successfully while failing to preserve declared query semantics. In Boundary-Quotient Normal Form, repair is authorized only when the write defect lies in the declared repair image; otherwise the system must invalidate, recompute, serialize, lift, or terminalize residual.

---

## Section 9 — Threats to Validity

1. **Boundary choice matters.** Different decomposition boundaries can expose or hide composition defects.
2. **Global evaluator quality matters.** If $E_g$ is mis-specified, defect estimates inherit that error.
3. **Synthetic diagnostics are not empirical validation.** They test consistency of the calculus under controlled assumptions.
4. **Aggregate residuals can cancel.** Pointwise NGD/PGD/ZDR are required in addition to averages.
5. **RKE requires exact kernel records.** It is not inferred from sampled pass-rate gaps.

---

## Section 10 — Conclusion

This work does not claim solved agent reliability. It establishes a finite theorem boundary for composed verification and a measurable defect calculus for when that boundary fails.

The operational consequence is direct: local pass rate alone is an insufficient reliability statistic for composed systems.

\[
\boxed{
\text{Reliability does not propagate across task boundaries unless the evaluator does.}
}
\]

---

## Section 11 — POCv2 Extension: Proposal-Weighted LLM Trajectories

EPK POC0 models finite composed trajectories with evaluator projection:
\[
Z(S_b\mid S_a)=\sum_{\gamma:S_a\to S_b}E(\gamma)e^{-\beta\mathcal A[\gamma]}.
\]
POCv2 keeps the same finite framework and adds explicit proposal dynamics over trajectory steps. For a rollout
\[
\gamma=(x_0,a_1,x_1,\ldots,a_T,x_T),
\]
define proposal mass:
\[
P_\theta(\gamma)=\prod_{t=1}^{T}\pi_\theta(a_t\mid x_{t-1}),
\]
and proposal-weighted action:
\[
\mathcal A_\theta[\gamma]=-\log P_\theta(\gamma)+\lambda C[\gamma]+\mu R[\gamma].
\]
Then:
\[
\boxed{
Z_\theta(y\mid x)=\sum_{\gamma:x\to y}E(\gamma)\exp\!\left(-\mathcal A_\theta[\gamma]\right)
}
\]
or equivalently:
\[
Z_\theta(y\mid x)=\sum_{\gamma:x\to y}E(\gamma)P_\theta(\gamma)e^{-\lambda C[\gamma]-\mu R[\gamma]}.
\]

For POCv2, this untempered form is canonical. A tempered extension
\[
Z_{\theta,\beta}(y\mid x)=\sum_{\gamma:x\to y}E(\gamma)P_\theta(\gamma)^\beta e^{-\beta\lambda C[\gamma]-\beta\mu R[\gamma]}
\]
is optional and non-default.

### 11.1 POCv2 Composition Conditions
Let \(\gamma=\gamma_2\star\gamma_1\), with \(\gamma_1:x\to b\), \(\gamma_2:b\to y\). POCv2 composition over boundary states requires:

\[
G1:\ \Omega(x,y)\cong\bigsqcup_{b\in\mathsf B}\Omega(b,y)\times\Omega(x,b)
\]
\[
G2:\ C[\gamma_2\star\gamma_1]=C[\gamma_2]+C[\gamma_1],\quad
R[\gamma_2\star\gamma_1]=R[\gamma_2]+R[\gamma_1]
\]
\[
G3:\ E(\gamma_2\star\gamma_1)=E(\gamma_2)E(\gamma_1)
\]
\[
G4:\ P_\theta(\gamma_2\star\gamma_1)=P_\theta(\gamma_1)P_\theta(\gamma_2\mid b).
\]

Under G1–G4:
\[
\boxed{
Z_\theta(y\mid x)=\sum_{b\in\mathsf B}Z_\theta(y\mid b)Z_\theta(b\mid x).
}
\]

### 11.2 Proposal Defect in Log-Space
Define \(\ell(\gamma)=\log P_\theta(\gamma)\). Then:
\[
\boxed{
\Delta_P(\gamma_1,\gamma_2):=-\log P_\theta(\gamma_2\star\gamma_1)+\log P_\theta(\gamma_1)+\log P_\theta(\gamma_2).
}
\]
Interpretation: \(\Delta_P=0\) means proposal factorization; \(\Delta_P>0\) means composed rollout is less likely than the segment product; \(\Delta_P<0\) means more likely.

### 11.3 POCv2 Defect Channels
POCv2 tracks four independent failures:
1. Evaluator defect \(\Delta_E=E_g-E_1E_2\).
2. Cost defect \(\Delta_C=C_g-C_1-C_2\).
3. Risk defect \(\Delta_R=R_g-R_1-R_2\).
4. Proposal defect \(\Delta_P\) (log-space factorization defect).

An effective additive defect is:
\[
\Delta_{\mathrm{total}}=\Delta_P+\lambda\Delta_C+\mu\Delta_R.
\]

### 11.4 POCv2 Weighted Metrics
In addition to unweighted metrics:
\[
M_{\mathrm{prop}}=\sum_\gamma P_\theta(\gamma),\quad
M_{\mathrm{eval}}=\sum_\gamma E(\gamma)P_\theta(\gamma),\quad
L_E=1-\frac{M_{\mathrm{eval}}}{M_{\mathrm{prop}}+\epsilon},
\]
\[
M_{\mathrm{NGD}}=\sum_{\gamma:\Delta_E(\gamma)=-1}P_\theta(\gamma),\quad
\mathrm{wNGD}=\frac{M_{\mathrm{NGD}}}{M_{\mathrm{prop}}+\epsilon}.
\]

Interpretation: unweighted NGD counts how often local-green/global-red occurs; weighted NGD measures how much proposal mass flows into that failure mode.

### 11.5 Scope Guard
POCv2 is a finite statistical path-integral extension of EPK. It does not introduce amplitude mechanics or quantum measurement claims. In particular, the formulation uses nonnegative proposal weights and hard evaluators; it does not use complex phases, destructive interference, or Born-rule semantics.

---

## Section 12 — Formal Correspondence and Boundary Sufficiency

Let \(\mathcal X\) be a finite state set. A finite trajectory from \(x\) to \(y\) is
\[
\gamma=(x=s_0,a_1,s_1,\dots,a_T,s_T=y),\quad T\in\mathbb N,
\]
with trajectory set \(\Gamma_{x\to y}\).

Define:
\[
P_\theta(\gamma)=\prod_{t=1}^{T}\pi_\theta(a_t\mid s_{t-1}),\qquad
A_{\lambda,\mu}[\gamma]=\lambda C[\gamma]+\mu R[\gamma].
\]

The proposal-weighted evaluated kernel is:
\[
\boxed{
Z_{\theta}^{\lambda,\mu}(x\to y)=
\sum_{\gamma\in\Gamma_{x\to y}}
E(\gamma)\,P_\theta(\gamma)\,\exp\!\left[-A_{\lambda,\mu}[\gamma]\right].
}
\]

This is a finite sum-over-histories object with evaluator projection. It is analogous to a path integral only at this finite statistical level.

### 12.1 Partition Function, Not Amplitude Sum

All terms above are nonnegative real values. Therefore:
\[
Z_{\theta}^{\lambda,\mu}(x\to y)\ge 0,
\]
and there is no phase cancellation channel. Any composition mismatch is from factorization defects, not quantum interference.

### 12.2 Composition Conditions and Defects

For composition across boundary \(\mathsf B\):
\[
Z_{\theta}^{\lambda,\mu}(x\to z)\stackrel{?}{=}\sum_{b\in\mathsf B}
Z_{\theta}^{\lambda,\mu}(x\to b)\,Z_{\theta}^{\lambda,\mu}(b\to z),
\]
the required conditions are G1/G2/G3 plus boundary proposal sufficiency G4.

Evaluator defect:
\[
\Delta_E(\gamma_1,\gamma_2)=E(\gamma_2\star\gamma_1)-E(\gamma_2)E(\gamma_1).
\]

Log-space proposal defect:
\[
\Delta_P(\gamma_1,\gamma_2)=
-\log P_\theta(\gamma_2\star\gamma_1)
+\log P_\theta(\gamma_1)+\log P_\theta(\gamma_2).
\]

Cost and risk defects:
\[
\Delta_C=C_g-C_1-C_2,\qquad \Delta_R=R_g-R_1-R_2.
\]

Total additive defect:
\[
\Delta_{\mathrm{total}}=\Delta_P+\lambda\Delta_C+\mu\Delta_R.
\]

### 12.3 Boundary Sufficiency Crisis

Let \(\gamma=\gamma_2\star\gamma_1\) split at boundary state \(b\). Proposal compositionality requires:
\[
P_\theta(\gamma_2\mid\gamma_1)=P_\theta(\gamma_2\mid b).
\]
If this fails, boundary token/state alone is not a sufficient statistic for continuation mass. In that case exact composition requires carrying a richer boundary representation (for example, hidden-state-equivalent history summary), not just the symbolic boundary token.

### 12.4 Implication for Scaling Claims

Scaling model size changes numerical proposal probabilities but does not by itself enforce:
1. evaluator factorization (\(\Delta_E=0\)),
2. proposal factorization (\(\Delta_P=0\)),
3. additive cost/risk design (\(\Delta_C=\Delta_R=0\)).

Therefore, reliable compositionality is not an automatic consequence of scaling plus tools; it requires explicit boundary-sufficient design of evaluator, proposal representation, and additive objective definitions.

### 12.5 Minimal Synthesis

\[
\boxed{
\widehat Z_{\theta}^{\lambda,\mu}(x\to y)=
\sum_{\gamma\in\Gamma_{x\to y}}
E(\gamma)\,P_\theta(\gamma)\,e^{-\lambda C[\gamma]-\mu R[\gamma]}.
}
\]

This is the finite computable object used in POCv2: evaluator projection over proposal-weighted trajectories with cost/risk suppression, plus explicit defect accounting for composition failure channels.

---

## Section 13 — Correspondence to Projection Obstruction Framework

This section states a conditional correspondence between the EPK path-space defects and the coboundary-obstruction framework developed in:

*`001_Projection Obstruction for Factorized States: Nonlinear Dynamics, Conditional ℓ¹ Diagnostics, and Finite-Time Defect Bounds`*.

### 13.1 State-Space Object (Projection Paper)

Let \(P\) be a finite poset of regions/boundaries with edge set \(E(P)\). For a section \(s\), define edge coboundary and additive diagnostic:
\[
\delta_e(s)=r_{b,a}(s(b))-s(a),\qquad
I(s)=\sum_{e\in E(P)}\|\delta_e(s)\|.
\]
In the projection paper, the \(\ell^1\)-type diagnostic is selected conditionally under declared observer assumptions (RE1--RE5), and finite-time defect density persistence is established under the paper's finite-range hypotheses.

### 13.2 Path-Space Object (EPK/POCv2)

For composed trajectories \(\gamma=\gamma_2\star\gamma_1\):
\[
\Delta_E=E_g-E_1E_2,\qquad
\Delta_P=-\log P_g+\log P_1+\log P_2,
\]
with weighted hidden-failure mass:
\[
\mathrm{wNGD}
=
\frac{\sum_{\gamma}P_\theta(\gamma)\,\mathbf 1[\Delta_E(\gamma)=-1]}
{\sum_{\gamma}P_\theta(\gamma)+\epsilon}.
\]

### 13.3 Bridge Map and Pushforward Measure

Assume a measurable map from trajectories to sections:
\[
\Phi:\Gamma\to\mathcal S,\qquad s_\gamma:=\Phi(\gamma),
\]
and induced pushforward measure:
\[
\mu_\theta=(\Phi)_\# P_\theta.
\]
Define pulled-back trajectory obstruction:
\[
D(\gamma):=I(s_\gamma).
\]
Then by pushforward definition:
\[
\mathbb E_{\gamma\sim P_\theta}[D(\gamma)]
=
\mathbb E_{s\sim\mu_\theta}[I(s)].
\]

### 13.4 Conditional Identification with Evaluator Defect

If evaluator acceptance is threshold-compatible with obstruction (for some tolerance \(\tau\)):
\[
E(\gamma)=\mathbf 1[D(\gamma)\le\tau],
\]
then hidden failures correspond to local-vs-global obstruction emergence:
\[
\Delta_E(\gamma_1,\gamma_2)=-1
\iff
D(\gamma_1)\le\tau,\ D(\gamma_2)\le\tau,\ D(\gamma_2\star\gamma_1)>\tau.
\]
Under this compatibility assumption, \(\mathrm{wNGD}\) measures proposal mass assigned to trajectories whose induced sections are locally consistent but globally inconsistent.

### 13.5 Structural Consequence

This gives a direct interpretation:
\[
\boxed{
\text{EPK weighted defect density is a path-space realization of projection-induced coboundary obstruction density.}
}
\]
Hence these components target the same structural failure class at different levels:
1. state-space obstruction under projection,
2. trajectory-space defect mass under proposal sampling.

The implication is bounded and operational: scaling can change proposal values, but reliability guarantees still require engineered factorization/sufficiency conditions rather than parameter growth alone.

### 13.6 Unified Stack

Within the broader program, the unification used in this paper is:
\[
\boxed{\text{Projection can create obstruction in reduced/factorized views.}}
\]
\[
\boxed{\text{Observer assumptions constrain admissible defect geometry.}}
\]
\[
\boxed{\text{LLM trajectories instantiate these obstructions as non-compositional path defects.}}
\]

This is the operational bridge from state-space obstruction theory to proposal-weighted trajectory diagnostics.

### 13.7 Swarm and Scaling Implications

For multi-agent or multi-stage systems, local agreement is not a global reliability certificate unless composition defects are controlled across boundaries.

Formally, reliability claims require either:
1. proof-level factorization/sufficiency conditions (G2/G3/G4) on the declared boundary, or
2. explicit measurement of residual defect channels (unweighted and weighted).

Therefore, scaling model parameters or adding more local validators/agents does not by itself discharge the proof obligation for compositional reliability.

---

## Section 14 — Program Integration and Limits

### 14.1 Non-Intrinsic Paper Order

This paper is part of a larger finite-obstruction program. Companion paper numbering reflects publication/archive order, not logical dependency order. The operative dependency for this document is structural:
1. projection/factorization can induce obstruction in reduced views,
2. declared observer assumptions constrain admissible defect geometry,
3. proposal-weighted trajectory systems realize these obstructions as composition defects.

### 14.2 Representational Layers to Path-Space Defects

At system level, proposal outputs pass through representation and boundary interfaces before terminal evaluation. A minimal schematic is:
\[
\mathcal X \xrightarrow{\mathsf{LLM}} \mathcal P \xrightarrow{\rho} \mathcal G \xrightarrow{D} \mathcal C_{\mathrm{fin}} \xrightarrow{\mathsf{Verify}} \mathsf{Fib} \xrightarrow{\tau} \mathsf{Term}.
\]
EPK/POCv2 isolates the trajectory-measurement slice of this stack:
\[
Z_{\theta}^{\lambda,\mu}(x\to y)=\sum_{\gamma}E(\gamma)\,P_\theta(\gamma)\,e^{-\lambda C[\gamma]-\mu R[\gamma]}.
\]
When boundary representations are insufficient, factorization fails and path-space defects appear as:
\[
\Delta_E,\ \Delta_P,\ \Delta_C,\ \Delta_R.
\]

### 14.3 Limits Statement for Swarms and Scaling

For swarms or multi-stage agent systems, agreement of local evaluators is not sufficient for global authority unless composition conditions are satisfied at the declared boundary.

Formally, reliable composition requires the relevant factorization/additivity conditions (G2/G3/G4). Without these, local-positive signals can accumulate while global composition still fails.

Hence the bounded claim is:
\[
\boxed{
\text{Scaling and multi-agent aggregation can improve capability, but do not by themselves prove compositional reliability.}
}
\]

The proof obligation remains explicit: show boundary sufficiency/factorization, or report measured defect channels (including weighted channels such as \(\mathrm{wNGD}\)).

---

## Section 15 — Representational Limits of Proposal–Projection Systems

The preceding sections establish a finite measurement calculus for local/global non-compositionality. We now state the representational consequence in conservative form.

The claim is not that current systems cannot improve, nor that all future architectures belong to the same class. The claim is narrower: a system whose outputs are generated by proposal, compressed through boundary representations, and authorized only by external evaluators does not obtain global authority from local success alone.

The relevant proof obligation is explicit:

\[
G2:\text{ additive cost/risk},\qquad
G3:\text{ evaluator factorization},\qquad
G4:\text{ boundary proposal sufficiency}.
\]

If these conditions are not proved, the system must report residual defect channels.

### 15.1 Proposal–Projection Representation (PPR) Systems

We define the abstract equivalence class to which modern agents belong.

**Definition (Proposal–Projection Representation System):**
A system is **PPR** if:
1. It generates candidates via a proposal measure: $P_\theta(\gamma)$
2. It maps sequences into a **compressed state representation**: $\gamma \mapsto h \in \mathcal H$
3. It evaluates via a **non-authoritative projection**: $E(\gamma)$
4. Composition requires **factorization and sufficiency**: $P(\gamma_2 \mid \gamma_1) \stackrel{?}{=} P(\gamma_2 \mid b)$

**Fact:** 
\[
\boxed{
\text{Current LLMs, MoE systems, tool-agents, and swarms are naturally modeled as PPR systems when analyzed at the trajectory/evaluator boundary.}
}
\]

### 15.2 Bounded Compositional Authority of PPR Systems

This yields the central limit theorem of the framework.

**Theorem — Conditional Compositional Limit of Proposal–Projection Systems**

Let $S$ be represented as a finite Proposal–Projection Representation system over trajectories $\Gamma$, with proposal measure $P_\theta$, compressed boundary representation $b=\Phi(\gamma_1)$, local evaluators $E_1, E_2$, and global evaluator $E_g$. If, on a declared task family, at least one of the following fails:
\[
G2:\text{ additive cost/risk},
\]
\[
G3:\text{ evaluator factorization},
\]
\[
G4:\text{ boundary proposal sufficiency},
\]
then local positive evidence does not certify global compositional authority on that task family. In particular, if there exists a composed trajectory with
\[
E_1=1,\quad E_2=1,\quad E_g=0,
\]
then the system has a negative evaluator gluing defect:
\[
\Delta_E=-1.
\]
If such trajectories carry nonzero proposal mass, then
\[
\mathrm{wNGD}>0.
\]
Thus, the system may be locally competent while still assigning proposal mass to globally invalid composed trajectories.

**This is a structural limit relative to the declared boundary and evaluator. It is not a universal impossibility theorem about every future architecture.**

This theorem has three equivalent forms:
1. **Defect form**: $\exists \gamma_1,\gamma_2: \quad E_1=E_2=1,\;E_{12}=0$
2. **Measure form**: $\mu_\theta(\text{obstructed}) > 0$
3. **Representation form**: $\Phi(\gamma_1) = \Phi(\gamma_1') \;\not\Rightarrow\; \text{same continuations}$

This is a structural limit theorem, not an empirical one.

### 15.3 Architecture Corollaries

Applying this structural limit theorem to prevailing paradigms yields the following conditional architectural consequences:

*   **LLMs**: As canonical PPR systems with compressed hidden states, autoregressive proposal, and external evaluators, **LLMs do not produce global authority without factorization at the declared boundary.**
*   **Grokking**: Grokking discovers low-defect regions inside a PPR space. Therefore, **grokking reduces defect locally; it does not remove representational limits.**
*   **Mixture of Experts (MoE)**: MoE redistributes proposal mass $P_\theta(\gamma)$ but does not increase authority. This formally recovers the activation density result: increasing active expert/tool support can increase coupling pressure, so $\Delta_E$ should be measured rather than assumed away.
*   **Product of Experts (PoE)**: PoE modifies $E(\gamma)$ by intersection ($E = \prod_e E_e$). **PoE increases soundness but decreases completeness** (it reduces false positives but increases false negatives/refusals).
*   **World Models (LeCun-style)**: Models attempting to learn a latent state $z$ attempt to improve boundary sufficiency. However, as long as $z = \Pi(\text{world})$ is a projection, obstruction persists. **Better representations can reduce defects, but elimination requires the relevant sufficiency and factorization conditions.**

### 15.4 The ASI Limit and Structural $H^1 = 0$

For purposes of this paper, define the relevant ASI-style claim as unbounded compositional authority over claims:
\[
\boxed{
\text{ASI = system with unbounded compositional authority over claims}
}
\]
Scaling a PPR system can improve proposal quality, reduce defect mass, and discover better local representations. But scaling alone does not prove the factorization conditions required for unbounded compositional authority. Any ASI claim based on scaling plus tools therefore inherits a proof obligation: show evaluator factorization, proposal boundary sufficiency, and additive cost/risk structure, or measure the residual defect channels.

At a topological level, an unobstructed system requires $H^1 = 0$ (all local data is globally consistent). Under nonsufficient projection boundaries, PPR systems can exhibit nonzero $H^1$-type residual structure: local data need not glue into global consistency. Consistency is not automatic. The profound implication is:
\[
\boxed{
\text{world-model authority requires consistency to be enforced, not merely inferred}
}
\]
This connects topology, representation, and authority.

### 15.5 Alignment as Boundary Governance

In this formalism, alignment is not a property of the model alone. A model defines proposal geometry:
\[
(\Gamma,P_\theta,\Phi).
\]
Authorization is supplied by evaluators, composition checks, and terminal acceptance:
\[
E(\gamma),\quad \Delta_E,\quad \mathrm{NGD},\quad \mathrm{wNGD}.
\]

Thus, alignment is a boundary-governance problem. The system is not aligned because its local outputs appear valid; it is aligned only to the extent that its authorized outputs remain valid under composition.

\[
\boxed{
\text{Alignment}=\text{control of residual defect across declared composition boundaries.}
}
\]

Adding agents, tools, context, or data expands proposal support. If boundary sufficiency and evaluator composition do not improve, additional proposal mass can create additional residual channels rather than additional authority.

This mirrors ordinary institutional authority: claims and actions are not authorized because a mind produces them; they are authorized through shared procedures, verification, records, signatures, audits, and terminal acceptance.

### 15.6 The Exit Condition: Authority Closure Layer (ACL)

To escape the PPR class, a system must satisfy that every locally admissible object admits a globally consistent lift. That is, $\Delta_E = 0$ globally.

PPR fails this because it lacks closure under composition in its representational layer. It explores possibility space and accumulates obstruction, but does not enforce global invariants. A sufficient enrichment, for the declared task family, is an authority layer that enforces closure, consistency, and boundary sufficiency.

**Definition (Authority Closure Layer - ACL)**
A system escapes PPR if it includes a structure $\mathcal A:\; \text{Claims} \to \{0,1\}$ such that:
1. **Closure**: $\mathcal A(c_1)=\mathcal A(c_2)=1 \Rightarrow \mathcal A(c_1 \star c_2)=1$
2. **Consistency**: $\mathcal A(c)=1 \Rightarrow \text{no internal contradiction}$
3. **Sufficiency**: Boundary state encodes all information needed for continuation: $P(c_2 \mid c_1) = P(c_2 \mid \Phi(c_1))$ for a sufficient representation $\Phi$.

**Theorem (Minimal Escape from PPR)**
Let $S$ be a PPR system. $S$ exits the PPR-only regime, for the declared task family, when there exists a pair $(\Phi, \mathcal A)$ such that:
1. **Representation sufficiency**: $\Phi(\gamma)$ is a sufficient statistic for continuation.
2. **Authority closure**: $\mathcal A$ is closed under composition.
3. **Compatibility**: $\mathcal A(\gamma)=1 \iff I(\Phi(\gamma))=0$.

**Consequence**: within the declared descended subcategory, the relevant obstruction class vanishes:
\[
H^1_{\mathrm{declared}}(\Phi(\Gamma_{\mathrm{desc}}))=0.
\]
This does not imply that no obstruction exists outside the declared authority closure.

### 15.7 Conclusion: Shadows That Descend

The transition from PPR to an ACL system does not expand the space of search; it restricts it. A PPR system explores a large, heterogeneous, and obstructed space $\Gamma$. An ACL system restricts to the valid, coherent subcategory $\Gamma_{\text{desc}} \subset \Gamma$ where $\delta = 0$.

\[
\boxed{
\text{LLMs propose. Authority descends.}
}
\]

\[
\boxed{
\text{PPR generates shadows; escaped systems admit only shadows that descend.}
}
\]

Scaling or swarms enlarge proposal support and can redistribute defect mass, but unless they alter boundary sufficiency or authority closure, they do not discharge the obstruction proof obligation.

The final thesis of this framework is:
\[
\boxed{
\begin{aligned}
&\text{LLMs, swarms, MoE, and current paradigms are proposal–projection systems.}\\
&\text{These systems do not obtain compositional authority merely by increasing proposal mass, data, agents, or parameters.}\\
&\text{Therefore, scaling does not discharge the factorization proof obligation.}
\end{aligned}
}
\]

Governance is adding an authority structure on top of a PPR system. Unbounded compositional authority requires authority closure; proposal expansion alone is insufficient.

\[
\boxed{
\text{Intelligence proposes. Intelligibility descends. Authority terminalizes.}
}
\]

\[
\boxed{
\text{An agent swarm without authority closure is unmanaged proposal mass, not a global authority system.}
}
\]

---

## Section 16 — Projection Limits and Defect Accounting

We formalize the structural limits of projection systems across two regimes: finite proposal aggregators (LLMs) and other projected computation systems where local consistency, repair, and terminal readout matter. In both, the mechanism of failure is identical: projection can destroy boundary sufficiency. When the omitted information is evaluator-relevant and remains in proposal support, positive defect mass can appear.

### 16.1 Limit Theorem I: Projection–Obstruction Limit (LLM / PPR)

Let a system be defined by $(\Gamma, P_\theta, \Phi, E)$, where $\Gamma$ is a space of finite trajectories, $P_\theta(\gamma)$ is the proposal measure, $\Phi:\Gamma \to \mathcal H$ is the boundary projection, and $E(\gamma)\in\{0,1\}$ is the evaluator.

Assume:
1. **Projection (information loss)**: $\exists \gamma_1 \ne \gamma_1'$ such that $\Phi(\gamma_1)=\Phi(\gamma_1')$.
2. **Non-sufficient boundary**: $P_\theta(\gamma_2 \mid \gamma_1) \ne P_\theta(\gamma_2 \mid \Phi(\gamma_1))$.
3. **External evaluation**: $E$ depends on the full trajectory $\gamma$.

Define the **Defect Set**:
\[
\mathcal D := \{\gamma_2 \star \gamma_1 : E(\gamma_2\star\gamma_1)\ne E(\gamma_2)E(\gamma_1)\}
\]
And the **Defect Mass**:
\[
\mu_\theta(\mathcal D) := \sum_{\gamma\in\mathcal D} P_\theta(\gamma)
\]

**Theorem 1 (Projection–Obstruction Limit, support-relative form)**

Let $S=(\Gamma,P_\theta,\Phi,E)$ be a finite PPR system. Suppose there exist prefixes $\gamma_1\ne\gamma_1'$ and a continuation $\gamma_2$ such that:

1. $\Phi(\gamma_1)=\Phi(\gamma_1')$;
2. the boundary is not sufficient for continuation:
   \[
   P_\theta(\gamma_2\mid \gamma_1)\ne P_\theta(\gamma_2\mid \Phi(\gamma_1));
   \]
3. the evaluator separates the composed histories:
   \[
   E(\gamma_2\star\gamma_1)\ne E(\gamma_2\star\gamma_1');
   \]
4. at least one separated composed trajectory has positive proposal mass.

Then the defect set
\[
\mathcal D=\{\gamma_2\star\gamma_1:E(\gamma_2\star\gamma_1)\ne E(\gamma_2)E(\gamma_1)\}
\]
has positive proposal mass whenever the local evaluator product agrees on the compressed boundary but the global evaluator separates the hidden histories:
\[
\mu_\theta(\mathcal D)>0.
\]

\[
\boxed{
\text{Non-sufficient projection creates the possibility of hidden evaluator defect;}
}
\]

\[
\boxed{
\text{positive defect mass appears when proposal support and evaluator separation expose it.}
}
\]

**Scaling Consequence:**
If scaling concentrates the measure ($P_\theta \to P_{\theta'}$), the system concentrates probability mass. 

\[
\boxed{
\text{Scaling can concentrate mass; if unresolved defect regions remain in high-probability support, scaling can concentrate failure rather than remove it.}
}
\]

### 16.2 Limit Theorem II: Coherence–Obstruction Limit (Generalized Systems)

Consider a system defined by local updates and a global consistency constraint (e.g., a quantum-style system or formal reasoning engine). Local operations must compose into globally valid structure.

Let $\delta(\text{local data}) = \text{global defect}$. Global coherence requires $\delta = 0$. 

Let there be a reduced representation $\Pi: \text{full state} \to \text{compressed state}$. If $\Pi$ is not sufficient, then even if local pieces are consistent ($\delta(\text{local}) = 0$), the global composition is not: $\delta(\Pi(\text{data})) \ne 0$.

**Theorem 2 (Coherence–Obstruction Limit)**
\[
\boxed{
\text{In any system where global consistency is required, projection of local structure can induce} \atop \text{nonzero coboundary defect whenever the projected boundary forgets relation data required by the global consistency constraint.}
}
\]

If $\Pi$ loses relational information, there will exist configurations with local consistency but global inconsistency. Linear projection of structured systems induces coboundary defect, or curvature-like residual when a geometric structure has been declared, at composition boundaries. As system complexity increases, more projection boundaries are crossed, meaning defect accumulation increases faster than resolution.

### 16.3 The Unified Scaling Statement

Both limits share a structural identity: $\Phi$ acts as $\Pi$, $\Delta_E$ acts as $\delta$, and NGD acts as curvature.

\[
\boxed{
\begin{aligned}
&\text{Projection destroys boundary sufficiency.}\\
&\text{Therefore local consistency does not guarantee global consistency.}\\
&\text{Under scaling, unresolved inconsistencies persist and concentrate.}\\
&\text{This manifests as defect density (PPR) or curvature (coboundary systems).}
\end{aligned}
}
\]

\[
\boxed{
\text{Projection systems do not scale into consistency merely by increasing proposal mass; unresolved inconsistency can concentrate in high-probability regions unless boundary sufficiency improves.}
}
\]

Scaling without resolving projection induces a collapse into high-density unresolved defect regions (analogous to a concentration phenomenon, not a physical singularity). 

### 16.4 The Ontology of Defect (Singularities and Experience)

This structural formulation resolves common ontological errors regarding singularities and consciousness. 

A "singularity" is not a physical object; it is a breakdown of a representational model. A singularity appears when the chosen representation fails to extend consistently. In our language, a singularity is simply an unresolved obstruction under a given representation. Calling it a "physical thing" mixes ontology (what exists) with representation (how we describe it).

Similarly, this framework attributes failure to structural projection and composition, not to missing internal "properties." In the philosophy of mind, the "hard problem" assumes that experience is an intrinsic property attached to a system state ($h \in \mathcal H \Rightarrow \text{experience}$). However, as shown by Theorem 1, $\Phi(\gamma_1) = \Phi(\gamma_1') \not\Rightarrow \text{same continuations}$. State does not determine behavior, and more strongly, state does not carry invariant meaning. 

In projection systems, compressed state is not automatically a sufficient carrier of meaning, experience, or authority. Any stronger claim requires an additional observer/semantics layer. The hard problem arises from reifying a non-sufficient projection as a fundamental property. Meaning and correctness arise from shared evaluation structures, not internal states.

\[
\boxed{
\begin{aligned}
&\text{Singularities = breakdowns of representation, not physical objects.} \\
&\text{States in projection systems are not sufficient carriers of meaning.} \\
&\text{Therefore no intrinsic "experience property" can stably attach to them.} \\
&\text{What appears as experience is a derived view, not a fundamental property.}
\end{aligned}
}
\]

\[
\boxed{
\text{Mistaking a projection artifact for a primitive is the root of both scaling and ontological errors.}
}
\]

---

## Appendix X — Quantum Computation as Finite Obstruction Management

This appendix is not used in the proof of the EPK theorem. It records a conservative extension of the finite-obstruction viewpoint.

The main body analyzes composed agent systems by tracking when local validation fails to compose into global validation. The same formal pattern appears in any physical computation that must preserve a global state through local operations, bounded transport, noisy interaction, correction, and terminal readout.

A fault-tolerant quantum computation may be viewed, at this level of abstraction, as a finite consistency-maintenance process. The device attempts to preserve a computational carrier while repeatedly detecting and repairing local deviations. Error correction does not remove obstruction; it supplies a repair complex.

In the language of finite obstruction calculus, one may schematically write:

\[
C^0 \xrightarrow{d_0} C^1 \xrightarrow{d_1} C^2,
\qquad d_1d_0=0.
\]

Here:

\[
B^1=\operatorname{im}(d_0)
\]

represents repairable deviations,

\[
Q^1=C^1/B^1
\]

represents residual deviation modulo available repair, and

\[
H^1=\ker(d_1)/\operatorname{im}(d_0)
\]

represents closed but non-exact residual structure. In quantum error-correction language, the dangerous case is not merely local noise, but residual structure that survives the available repair procedure as a logical error.

Thus, at this level of abstraction:

\[
\boxed{
\text{A quantum computation succeeds only to the extent that its residual classes remain finitely repairable until terminal readout.}
}
\]

This should not be read as a claim that quantum computation is impossible. It is a consistency condition on scalable quantum authority. A quantum computer does not escape finite descent; it depends on finite descent. Physical noise, syndrome extraction, recovery, locality, and measurement define an obstruction-management process.

Locality bounds further suggest that repair and correlation cannot be assumed to propagate with arbitrary speed. Any scalable architecture must therefore maintain a finite causal budget for detecting, transporting, and repairing residuals before they become terminal logical errors.

The conservative implication is:

\[
\boxed{
\text{fault-tolerant quantum computation is finite obstruction suppression under locality, repair, and terminal measurement.}
}
\]

This appendix is only a structural correspondence. It does not assert a full physical derivation, nor does it replace the standard operational theory of quantum computation. This is a consistency framing, not a new quantum-computing model. It records the proof obligation: scalable quantum computation requires that the relevant obstruction classes remain in the exact or repairable sector throughout the computation.