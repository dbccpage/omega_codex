# Geodesic PRM: The Geometry of Truth

## Introduction
In the Omega Engine pipeline (`act_prm_gate`), we do not use an LLM or a standard neural network to grade solutions. We use **Algebraic Geometry**. The function `courage_evaluate_geodesic_prm()` subjects the semantic logic of the LLM to the strict physics of Maurer-Cartan frames and Riemannian curvature.

Here is what that actually means, explained at two extremes of human comprehension.

---

## 1. For the 7-Year-Old: Building the Perfect Rollercoaster

Imagine you and your friends are trying to build the longest, fastest rollercoaster in the world out of thousands of metal tracks.

The LLM (the AI) is the builder handing you pieces of track. But sometimes the AI is silly and hands you pieces that don't make sense. If you just blindfold yourself and snap them together, eventually the rollercoaster will crash.

The **Geodesic PRM** is the Safety Inspector. The Inspector does two special checks before any track is built:

1. **The Maurer-Cartan Check (No Gaps):** The Inspector checks the bolts. If you take a piece of track that curves left, and try to bolt it directly onto a track curving sharply right, there will be a little gap where the metal doesn't perfectly touch. Even if the gap is tiny, the rollercoaster will derail. The Maurer-Cartan Check runs its hands over the whole track. If it feels a gap (a logical contradiction), it throws the track in the garbage immediately!
2. **Curvature Pruning (No Broken Necks):** Even if the pieces fit together perfectly without gaps, the track could still be dangerous. What if the AI builds a track that goes straight down, and then instantly turns 90-degrees straight up? The pieces might fit, but the "curvature" (the sharpness of the turn) is too high. The passengers would get super hurt! Curvature Pruning cuts away any track where the story changes too fast or makes crazy logic jumps.

If the track has no gaps and smooth curves, the PRM stamp says **Accepted**, and we get to ride!

---

## 2. For the Genius Scientist: Evaluating the Principal Bundle

In the Omega Engine, a generated proof or logical reasoning chain is not graded via heuristic string matching. Instead, the semantic feature vectors of the tokens are lifted into a Principal $G$-Bundle over the reasoning manifold $M$.

The Geodesic Process Reward Model (PRM) grades the structural integrity of this logic using the language of differential geometry.

### 2.1 The Maurer-Cartan Obstruction
For the reasoning chain to be globally consistent (i.e., true without paradox), the connection 1-form $\omega$ on our principal bundle must strictly define a "flat connection."

If an LLM hallucinates or introduces a contradiction, it mathematically curves the latent space. We detect this by measuring the curvature 2-form $\Omega$, dictated by the Maurer-Cartan structural equation:

$$ \Omega = d\omega + \frac{1}{2}[\omega, \omega] $$

In a perfectly consistent logical framework, there is no intrinsic curvature of the truth, meaning $\Omega = 0$. Therefore, if the PRM calculates $d\omega + \frac{1}{2}[\omega, \omega] \neq 0$, the system has encountered a **Maurer-Cartan Obstruction**.

This means the local patches of the LLM's logic do not algebraically glue together. The logic is paradoxically torn. The PRM immediately returns `PrunedMaurerCartan`.

### 2.2 Curvature Pruning (Scalar Bounding)
Sometimes the Maurer-Cartan equation is locally satisfied, but the underlying Riemannian manifold formed by the SBE density matrix ($\rho$) exhibits extreme scalar curvature ($R$).

In conceptual terms, high scalar curvature implies the logic is experiencing a geometric singularity—an abrupt, non-smooth jump in context or domain (e.g., leaping from basic arithmetic into quantum field theory without bridging steps). The Geodesic PRM enforces a maximum allowable Lipschitz continuity bound on the semantic progression. If the scalar curvature $R$ exceeds this tolerance, the trajectory is deemed too volatile to trust, and the system returns `PrunedCurvature`.

### 2.3 The Sheaf Obstruction (H¹)
Finally, the PRM verifies the first cohomology group ($H^1$) of the argument presheaf over the causal poset. Even if the curvature is smooth and local frames satisfy Maurer-Cartan, a non-zero $H^1$ indicates a global topological hole—an unresolvable loop of reasoning (like $A \implies B \implies C \implies \neg A$). If $H^1 \neq 0$, the system returns `PrunedSheafObstruction`.

Only if the logic is flat ($\Omega=0$), bounded ($R < \epsilon$), and globally trivial ($H^1=0$) does the Geodesic PRM yield **Accepted**.
