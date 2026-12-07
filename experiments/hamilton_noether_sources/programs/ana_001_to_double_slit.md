# U0 to the double-slit experiment

program_id: double-slit
role: program

This is a reading line over the folder's double-slit notes. It is separate from the Everettian relative-state program. The relative-state reading and the worlds verdict live there. This line stays with the experiment the public note describes.

## Start

The shared U0 comparison is the pair of maps D: X → X → R and Z: R → Prop in [virtual work from primitive difference](../ana_001_to_dynamics/virtual_work_from_difference.md). N(x, y) := Z(D(x, y)) is the zero test. The double-slit notes do not derive the screen rule from that pair.

[The research receipt](../ana_001_to_double_slit/double_slit_research_receipt.md) states the imports the public note relies on: complex amplitudes, the squared-size rule, the tensor-product combined state, and the partial trace. The receipt's residual obligation is that the paper can report what that formalism predicts and cannot claim that any of it follows from primitive difference. No audited source in the receipt bridges a report-fiber criterion to physical decoherence, so the public note keeps that idea as plain-language bookkeeping.

## Steps

1. The experiment, as the public note states it. Electrons go one at a time toward a barrier with two slits and land on a screen. Each electron arrives at one spot. After many arrivals the screen shows bands. A device that records which slit each electron went through removes the bands, and the hits pile up behind the two slits. The note's question is why that record changes the result. The note says the mathematics answers that question and does not answer what is really going on.

2. Add, then square. When nothing tells the two routes apart, the amplitudes add first and are squared afterward. With amplitude a through the left slit and b through the right,

$$
P = |a + b|^2 = |a|^2 + |b|^2 + 2 \operatorname{Re}(a^* b).
$$

The first two terms are the separate-route contributions. The third term is the interference term. It depends on the relative phase of a and b, and that phase changes from place to place on the screen. The note's small example is the pair of amplitudes (1, 1) and (1, −1). They share per-slit weights. Mixing them, as a beam splitter does up to an overall factor, sends one to a multiple of (2, 0) and the other to a multiple of (0, 2). A tally of how many electrons took each slit does not contain the relative phase.

3. A which-path record multiplies the interference term by the detector overlap. The detector state is d_L or d_R according to the slit, and the combined state is

$$
\Psi = a |L\rangle|d_L\rangle + b |R\rangle|d_R\rangle,
$$

with nothing collapsed. The probability of a hit at a screen point, counting every detector state, is

$$
P = |a|^2 + |b|^2 + 2 \operatorname{Re}(a^* b \langle d_L|d_R\rangle).
$$

The interference term has simply been multiplied by the overlap ⟨d_L|d_R⟩, a number of size between 0 and 1. Overlap of size 1 leaves the fringes untouched. Overlap 0 means the detector states are perfectly distinguishable, the interference term is multiplied by zero, and the fringes vanish whether or not anyone looks at the detector. In between, the fringes are partial. For equally lit slits the note sets the fringe contrast equal to the size of the overlap, and for pure detector states it records V^2 + D^2 = 1. Noisy detectors give V^2 + D^2 ≤ 1. The overlap accounting does not depend on settling the momentum-kick debate the note cites.

4. The combined state stays one coherent state. "No fringes" is what the screen alone shows. In a quantum eraser the later measurement cannot tell the slits apart, and fringes reappear only inside subsets sorted by that later result. The complete set shows none. The note says nothing travels backward in time, and deleting a record is not quantum erasure. When path information spreads into air, light, and heat, the overlap can become extremely small. The loss of local fringes is then effectively irreversible because controlling all those records is impractical. Unitary evolution does not make that loss permanent in principle: coherently reversing the recording interactions before detection can restore interference. Spreading information among more systems does not imply an exactly zero overlap.

## What this experiment does not establish

This experiment does not establish consciousness, simulation, or many worlds.

Consciousness. The calculation never uses an observer. The overlap is fixed by physical interactions. A stray gas molecule bumped differently by the two routes suppresses fringes in the same formula.

Simulation. The double-slit experiment alone cannot tell a simulated world from an unsimulated one. A simulation that reproduced these predictions would produce these bands. If a simulation hypothesis predicts something extra, that extra claim can be tested. If it does not, calling the world a simulation adds nothing the mathematics has not already said about the bands.

Many worlds. Writing a sum does not make its terms places. The same mathematics, with the same predictions, is also read as alternatives rather than worlds. The public note says the many-worlds reading is coherent, that none of this disproves many worlds, and that the experiment does not establish them. The receipt licenses no stronger public claim: the repository has no theorem that excludes many worlds, only the non-entailment that relabelling terms as worlds adds no prediction.

## Terms

Parties to the screen formula agree on complex amplitudes and on squaring sizes to get probabilities. Parties to the record formula agree on the combined state in the tensor product and on counting every detector state when the detector is unread. The overlap is the inner product of the two detector states. Distinguishability and contrast use the relations the note quotes from Jaeger, Shimony, and Vaidman and from Englert, including the pure-state equality and the noisy-detector inequality.

The (1, 1) versus (1, −1) comparison uses the public note's own reading of that algebraic example. The receipt says complex amplitudes and the squared-size rule are recorded as supplied inputs for the kernel check the public note cites.

## Checked and paper

[check_math.py](../ana_001_to_double_slit/check_math.py) is the receipt's numerical verification of the equations in the public note. [test_measurement_boundaries.py](../ana_001_to_everettian_qm/test_measurement_boundaries.py) checks unequal-weight visibility, an exact rational unitary dilation of dephasing, and coherent reversal of distributed records. The receipt and the Everett README both say these are computational checks, not new Lean proofs and not experimental evidence for collapse. Equal record overlap alone does not fix visibility without the path weights. This program does not rerun those scripts.

The overlap formula is presented in the public note as standard quantum mechanics, with the physics citations listed there. The receipt says the reduced-state formula has written conditional proofs and no general Lean statement in the audited sources.

## Bound

This program does not derive Born probabilities, Everett's interpretation, Bell correlations, or physical laws from marks alone.

The public note's three non-establishments stand: consciousness, simulation, and many worlds. The relative-state program is the separate line for Everett's reading of records. The historical sentence in [start_here.md](../archive/start_here.md) stays in place. This program is new text beside that package.

## Sources

- [virtual_work_from_difference.md](../ana_001_to_dynamics/virtual_work_from_difference.md), U0 comparison
- [double_slit_measurement_and_interpretation.md](../ana_001_to_double_slit/double_slit_measurement_and_interpretation.md)
- [double_slit_research_receipt.md](../ana_001_to_double_slit/double_slit_research_receipt.md)
- [everett/README.md](../ana_001_to_everettian_qm/README.md), status of the computational checks
- [check_math.py](../ana_001_to_double_slit/check_math.py)
- [test_measurement_boundaries.py](../ana_001_to_everettian_qm/test_measurement_boundaries.py)
