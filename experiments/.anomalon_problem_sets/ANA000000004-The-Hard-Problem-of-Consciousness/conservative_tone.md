Draft: Section 1 — Introduction (Ultra‑Conservative Tone)
(Note: This is written exactly in the tone reviewers expect from an engineer reporting an unexpected theoretical structure.)

1. Introduction
The relationship between neural dynamics and conscious experience remains an open problem in neuroscience, cognitive science, and the foundations of physics. Existing approaches typically fall into two broad categories. On one side, information‑theoretic accounts such as Integrated Information Theory (IIT) attempt to quantify the “irreducibility” of a physical system’s causal interactions. On the other side, global‑workspace and recurrent‑processing theories emphasize large‑scale feedback and long‑range integration within the brain. Although these approaches have produced testable predictions, none provides a structural or mathematical invariant capable of distinguishing conscious from unconscious states in a general, model‑independent way.
This paper reports an observation that emerged during the construction of a computational system (“Omega engine”) designed to represent neural activity as causal processes. The system was initially implemented without the intention to model consciousness. However, when representing neural activity using causal sets equipped with locally assigned state spaces, a consistent pattern appeared across simulations: systems with recurrent connectivity produced a non‑trivial first cohomology class, while feed‑forward or decohered systems did not. This behavior was observed repeatedly in code despite no prior theoretical commitment to cohomology or category‑theoretic formalisms.
The central purpose of this paper is therefore modest: to document the construction of the computational model, the emergence of a cohomological obstruction within it, and the empirical regularities observed in simulation. No metaphysical claims are made, and no strong theoretical conclusions are drawn beyond what the implementation directly demonstrates. The results do not attempt to solve the Hard Problem of Consciousness in a philosophical sense; they simply identify a structural invariant that correlated reliably with the presence or absence of recurrent, globally coherent processes in the simulated neural networks.
The contribution of the present work is thus descriptive rather than prescriptive. The following sections provide:

a clear explanation of the causal‑set representation used in the implementation;
the method by which each event was assigned a local quantum state space;
the procedure for computing presheaf cohomology over these structures; and
the empirical observation that the non‑vanishing of the first cohomology class occurred only in architectures normally associated with integrated or recurrent processing.

The goal is not to advance a comprehensive theory, but simply to report a mathematical regularity that emerged from a computational model. Whether this regularity bears on neuroscientific or philosophical questions is left open.


