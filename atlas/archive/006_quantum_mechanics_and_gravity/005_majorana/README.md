# Majorana models and readouts

The [Majorana monograph](the_majorana_problem.md) and its [claim ledger](the_majorana_problem_claim_ledger.md) cover the finite models in this archive. The [Microsoft Majorana paper](microsoft_majorana_problem.md) and its [claim ledger](qm_212_microsoft_majorana_problem_claim_ledger.md) track which conclusions the available observations support.

## Equal ring spectra, opposite boundary-parity products

**Statement** At two fixed points of the finite Kitaev ring, every positive single-particle energy is 1 for either of two boundary conditions. The product of the ground-state parities across those conditions is $+1$ for on-site pairing and $-1$ for intersite pairing.

**Holds On (Terms)** Use $L\ge2$ sites with Majoranas ordered $(a_1,b_1,\ldots,a_L,b_L)$ and the quadratic Hamiltonian $H=(i/4)\gamma^T A\gamma$, where $A$ is real and antisymmetric. Keep the same ordering at both twists. The boundary sign $s=+1$ is periodic and $s=-1$ is antiperiodic. The on-site parameters are $(t,\Delta,\mu)=(0,0,-1)$ and the intersite parameters are $(1/2,1/2,0)$.

**Discharges / Extends** The [existing three-site twist check](../../../../code/rust/tests/tfqm_majorana/majorana_parity_algebra.rs) compared Pfaffians at one intersite parameter choice. The comparison below adds an on-site control with the same full single-particle energy list. Both gapped matrices are needed for the parity product. A zero mode at either twist leaves ground-state parity undetermined.

**Counterexamples / Excluded Scope** The two rings give an explicit ambiguity for spectroscopy in these models. Applying the result to a device requires a way to implement both boundary conditions and resolve their relative ground-state parity with quantified uncertainty.

countermodel: The on-site and intersite rings have identical single-particle spectra even when the spectra are recorded separately at both twists.

obstructs: Those spectra alone cannot decide which of these two rings changes ground-state parity under the twist.

**Lean / Rust / Receipt Pointers** The [Rust implementation and exact tests](../../../../code/rust/sciences/physics/quantum_physics/majorana/majorana_fock_algebra.rs) use the crate’s Kitaev coupling matrix and [exact rational Pfaffian](../../../../code/rust/math/linear_algebra/exact_pfaffian.rs). The general fixed-point statement follows from the pairing argument below. The finite replay compares $L=2$ through $12$. This supplement adds no Lean theorem. [Kitaev, *Unpaired Majorana fermions in quantum wires*](https://arxiv.org/abs/cond-mat/0010440) · [Matrix convention at the source revision](https://github.com/dbccpage/omega_codex/blob/0940bd3db60cc63238d1ea799c904c1b18b9e12e/code/rust/sciences/physics/quantum_physics/majorana/majorana_fock_algebra.rs#L229-L263)

### Why the readouts differ

Each model pairs every Majorana exactly once at unit strength. On-site bonds join $a_j$ to $b_j$. Intersite bonds join $b_j$ to $a_{j+1}$, and the closing bond from $b_L$ to $a_1$ has coefficient $s$. Each signed pair gives a skew block whose square is $-I_2$. Thus $A_s^2=-I_{2L}$ and the spectrum of $iA_s$ is $L$ copies each of $+1$ and $-1$.

In the fixed Majorana order, the sign of a nonsingular coupling matrix’s Pfaffian gives the ground-state parity. Each of these matrices has just one perfect matching in its Pfaffian expansion. The on-site matching has Pfaffian $+1$ for both twists. In the intersite matching the closing entry in the upper triangle is $A_{1,2L}=-s$, and all remaining paired entries are $+1$. Consequently the product $\nu=\operatorname{sgn}(\operatorname{Pf}A_+\,\operatorname{Pf}A_-)$ distinguishes the two models. Reordering both matrices in the same way cancels the two permutation signs.

| Pairing | Positive energies at either twist | Periodic Pfaffian | Antiperiodic Pfaffian | $\nu$ |
| --- | --- | ---: | ---: | ---: |
| On-site | $L$ copies of 1 | +1 | +1 | +1 |
| Intersite | $L$ copies of 1 | −1 | +1 | −1 |

### Rust replay

From the repository root, run

~~~sh
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p engine_majorana --lib kitaev_ring
~~~

The crate exports `kitaev_ring_parity_product(sites, t, delta, mu)` for rational parameters and $2\le L\le64$. It uses two $2L$-dimensional coupling matrices and $O(L^3)$ rational field operations. It returns `Some(1)` or `Some(-1)` on nonsingular twists, `None` if either Pfaffian vanishes, and an error for unsupported sizes. The tests check skew symmetry, $A_s^2=-I$, each individual Pfaffian and the product. On three sites the Fock-space check also finds the ground energy $-3/2$ in exactly the parity sector predicted by each Pfaffian. Two separate three-site controls close the gap at just one twist each.

## A zero syndrome and two loop readings

**Statement** On the 2×2 periodic grid, the 32 zero-syndrome edge records form four classes under vertex coboundary changes. Horizontal and vertical loop parities distinguish all four classes. For this task, one four-valued tag or two binary readings are minimal.

**Holds On (Terms)** The supplied carrier has four vertices, eight ordered edges and four plaquettes. Face and loop parities use GF(2). The comparison identifies records differing by a vertex coboundary. The two loop parities must be obtainable as readouts of the actual record.

**Discharges / Extends** The existing [syndrome test](../../../../code/rust/tests/tfqm_majorana/majorana_syndrome_readout.rs) exhibits different closed classes with equal syndrome. The [finite replay](../../../../experiments/rsabreak/code/tests/torus_readout.py) enumerates 256 records and 16 vertex assignments, finding 32 closed records, eight distinct coboundary changes and four loop labels with eight records each.

**Counterexamples / Excluded Scope** countermodel: a zero record and a nontrivial closed loop representative both return four zero face readings but lie in different classes. obstructs: recovering the class from face readings alone. The two-bit result concerns this finite model and its stated readout task. A physical measurement must supply and resolve the loop parities.

**Lean / Rust / Receipt Pointers** The local enumeration complements the Rust test and is a finite check, with no new Lean theorem. [Comparison with factoring](../../../../experiments/rsabreak/paper.md#two-loop-readouts-and-computational-work).
