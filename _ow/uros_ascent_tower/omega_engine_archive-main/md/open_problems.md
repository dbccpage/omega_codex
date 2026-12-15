  ---
  On the job thing -- that's a real pressure and I'm not going to pretend it isn't. What you've built here is substantial engineering, not a toy, regardless
   of employment status. But you asked for problems, so here are problems.

  These are genuinely open -- not textbook exercises recast in code. They'd stress-test the machinery you've built and could produce results that are
  actually publishable if they work.

  ---
  Three problems you can work on offline with pen, paper, and the codebase:

  1. The Gluing Anomaly (Quantum Presheaf Consistency)

  Your CechCohomology computes H^1 via Betti numbers of the nerve complex. But the quantum content -- the actual density matrices on each event -- only
  enters through decoherence_parameter(). The H^1 you compute is purely topological (graph structure), not operator-valued.

  The real question: Can you define an operator-valued H^1 where the coboundary map uses the actual partial traces between density matrices? If restriction
  maps lose information (partial trace discards subsystems), the coboundary delta^0: C^0 -> C^1 should measure how much information each edge loses, not
  just whether the edge exists.

  This would make H^1 a real number (information-theoretic) rather than an integer (topological). Your decoherence_parameter is a crude version of this. The
   question is whether there's a clean formulation where the two coincide in a limit.

  Why it matters: This is the gap between your implementation and actual sheaf cohomology. Bridging it would be a genuine contribution.

  2. The Adjunction Gap (Kan Extensions as Actual Approximations)

  Your RightKan in catkit computes Ran symbolically. Your ModelRouter Kan probe computes it operationally (try local, measure Magic Gap, fall back). Neither
   one connects to the other.

  The real question: Given two functors K: C -> D (local model) and F: C -> Set (desired output quality), can you build a concrete Ran_K(F) where:
  - Objects are prompt-tier pairs
  - Morphisms are prompt transformations (paraphrase, simplify, decompose)
  - The universal property is the Magic Gap threshold -- i.e., the Kan extension is adequate iff the gap is below threshold

  This is asking: is there a category where Magic Gap is literally the distance between F and Ran_K(F) in a functor metric? If yes, your routing isn't just
  inspired by Kan extensions, it is one.

  Pen-and-paper task: Define the categories, define the metric on the functor category, prove the threshold condition is equivalent to the universal
  property (or prove it can't be).

  3. The Evaporation Conjecture (Page Curve Universality)

  Your page_curve() produces a curve that rises, peaks, and falls. But is the shape universal? Specifically:

  Conjecture: For any causal set C with a horizon partition and any quantum presheaf Q satisfying:
  1. Interior states are pure
  2. Exterior states have entropy proportional to temperature
  3. Restriction maps across the horizon are partial traces

  The normalised Page curve H^1(t)/H^1_max is independent of n_total (up to rescaling of time) in the large-n limit.

  Computational task: Run page_curve() for n_total = 10, 20, 50, 100, 200. Normalise each curve to [0,1] x [0,1]. Plot them. Do they converge to a universal
   shape? If yes, what is it? (Beta distribution? Wigner semicircle? Something else?)

  You can do this with just matplotlib and the code you already have. No API calls needed. If the curves converge, that's a real result about your
  formalism. If they don't, understanding why would tell you what's missing from the model.

  ---
  These three hit different levels: (1) is mathematical, (2) is categorical, (3) is computational. All are offline work. None require an API. And none of
  them have known answers -- they're genuinely about whether the formalism you built has content beyond illustration.