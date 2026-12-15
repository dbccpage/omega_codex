/-
  ExternalGates.lean

  Track A zero-Mathlib reconstruction of the two-qubit EPR preparation
  circuit behind the Bell-amplitude row of the population table of paper.md
  §3.2 (`FQ-POP-TABLE`, claim [TFQM-56]).

  Blueprint: the vendored external library
  `fm/lean/External/LeanQuantum-main` (inQWIRE/LeanQuantum, MIT), in
  particular `Quantumlib/Data/Gate/Basic.lean` (`hadamard`,
  `hadamardK`, `cnot`) and `Quantumlib/Computation.lean`
  (`EPRpair_create : cnot * (hadamard ⊗ (1 : CSquare 2)) * ∣00⟩ = EPRpair`,
  proved over Mathlib's complex matrix API).

  Scope differences, per the Omega Codex intake policy
  (atlas/documentation/external_lean_sources.md, Track A): LeanQuantum's
  `hadamard` is the normalized complex matrix `sqrt 2 ⁻¹ • !![1, 1; 1, -1]`;
  this module reconstructs the circuit on unnormalized integer amplitude
  4-tuples, where the local Hadamard is `(a, b) ↦ (a + b, a - b)` and CNOT
  with the first factor as control swaps the last two entries. The
  normalization, the complex entries, and the ket-bra notation are not
  reconstructed. The Born weights are explicit numerator-denominator pairs on the
  nonzero fixtures, not `Rat` divisions or necessarily reduced pairs. This is one circuit, not the Gottesman-Knill
  theorem and not a device claim.

  Local FiniteQM plus Init only. No Mathlib, no `sorry`, no `native_decide`,
  no `Classical.choice`. AuthorityEffect: None.
-/

/-- The unnormalized integer Hadamard on one qubit. -/
def hadamard2 (v : Int × Int) : Int × Int :=
  (v.1 + v.2, v.1 - v.2)

/-- `H ⊗ I` on an amplitude 4-tuple, first factor slow. -/
def hFirst (v : Int × Int × Int × Int) : Int × Int × Int × Int :=
  let (a, b, c, d) := v
  (a + c, b + d, a - c, b - d)

/-- `I ⊗ H` on an amplitude 4-tuple. -/
def hSecond (v : Int × Int × Int × Int) : Int × Int × Int × Int :=
  let (a, b, c, d) := v
  (a + b, a - b, c + d, c - d)

/-- CNOT with the first factor as control: swaps the last two entries, the
    integer reading of the blueprint's `cnot` matrix. -/
def cnotAmpl (v : Int × Int × Int × Int) : Int × Int × Int × Int :=
  let (a, b, c, d) := v
  (a, b, d, c)

def scale4 (k : Int) (v : Int × Int × Int × Int) : Int × Int × Int × Int :=
  let (a, b, c, d) := v
  (k * a, k * b, k * c, k * d)

/-- Entrywise squared population of an amplitude 4-tuple. -/
def pop4 (v : Int × Int × Int × Int) : Int × Int × Int × Int :=
  let (a, b, c, d) := v
  (a * a, b * b, c * c, d * d)

/-- CNOT is an involution on amplitude 4-tuples. -/
theorem cnot_is_an_involution (v : Int × Int × Int × Int) :
    cnotAmpl (cnotAmpl v) = v := by
  match v with
  | (a, b, c, d) => rfl

/-- The local Hadamard applied twice scales the tuple by 2: the unnormalized
    integer identity `K * K = 2 • 1`. The blueprint's normalized
    Hadamard instead squares to the identity. -/
theorem hadamard_first_doubles (v : Int × Int × Int × Int) :
    hFirst (hFirst v) = scale4 2 v := by
  match v with
  | (a, b, c, d) =>
    have e1 : (a + c) + (a - c) = 2 * a := by omega
    have e2 : (b + d) + (b - d) = 2 * b := by omega
    have e3 : (a + c) - (a - c) = 2 * c := by omega
    have e4 : (b + d) - (b - d) = 2 * d := by omega
    simp only [hFirst, scale4, e1, e2, e3, e4]

/-- The intermediate superposition after `H ⊗ I` on `|00⟩`, with population
    `(1, 0, 1, 0)`. -/
theorem hadamard_first_on_ket00 : hFirst (1, 0, 0, 0) = (1, 0, 1, 0) := by
  rfl

/-- The blueprint's `EPRpair_create` on the integer carrier: CNOT after
    `H ⊗ I` applied to `|00⟩` produces the Bell amplitude, whose population
    is the `(1, 0, 0, 1)` row of the §3.2 table. -/
theorem epr_circuit_bell_amplitude :
    cnotAmpl (hFirst (1, 0, 0, 0)) = (1, 0, 0, 1) := by
  rfl

/-- The product amplitude of §3.2 is `I ⊗ H` applied to `|00⟩`, a different
    population row `(1, 1, 0, 0)`. -/
theorem product_amplitude_is_local_hadamard :
    hSecond (1, 0, 0, 0) = (1, 1, 0, 0) := by
  rfl

def bellAmpl : Int × Int × Int × Int := (1, 0, 0, 1)

def productAmpl : Int × Int × Int × Int := (1, 1, 0, 0)

theorem bell_amplitude_differs_from_product_amplitude :
    bellAmpl ≠ productAmpl := by
  decide

theorem bell_population_is_fixed_points : pop4 (1, 0, 0, 1) = (1, 0, 0, 1) := by
  rfl

theorem product_population_is_fixed_points : pop4 (1, 1, 0, 0) = (1, 1, 0, 0) := by
  rfl

/-- Raw squared-entry / total-square pairs. They represent Born weights
    only on nonzero tuples and are not generally reduced fractions.
    The zero tuple has denominator zero and is outside the Born domain. -/
def born4 (v : Int × Int × Int × Int) :=
  let (a, b, c, d) := v
  ((a * a, a * a + b * b + c * c + d * d),
   (b * b, a * a + b * b + c * c + d * d),
   (c * c, a * a + b * b + c * c + d * d),
   (d * d, a * a + b * b + c * c + d * d))

theorem bell_born_weights :
    born4 (1, 0, 0, 1) = ((1, 2), (0, 2), (0, 2), (1, 2)) := by
  rfl

theorem product_born_weights :
    born4 (1, 1, 0, 0) = ((1, 2), (1, 2), (0, 2), (0, 2)) := by
  rfl

theorem bell_and_product_weights_differ :
    born4 (1, 0, 0, 1) ≠ born4 (1, 1, 0, 0) := by
  decide
