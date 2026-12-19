# ANA-110 working manuscript

**AuthorityEffect:** None.

This file is the working manuscript. It does not replace `primitive_axiomatics.md`, `primitive_axiomatics.tex`, or `primitive_axiomatics.pdf`. Those remain the deposited edition. Checksums of the tree are regenerated because this file was added. The deposited statements are not rewritten here.

## What the deposited edition already distinguishes

The carrier is not fixed to one concrete set. Section 1.0 states carrier-general defect systems. Exactness is membership in the image of `d0`. The quotient is `Q^1 = C^1 / im d0`. The descended closure is `κ^1([h]) = d1 h`. The deposited notation table sets `H^1` to `ker(κ^1)`, the closed residual. Section 1.3 says the exact sequence `0 → H^1 → Q^1 → im(d1) → 0` is an extension. A splitting `Q^1 ≅ H^1 ⊕ im(d1)` needs a chosen section and is not canonical.

`Φ1` is quotient mass. `Γ2` is closure mass `‖d1 h‖_1`. The classes named in deposited section 1.3 are `ExactClass`, `ClosedResidual`, `ActiveClosureFailure`, and `NoRule`. `ε` in the deposited text is an approximate-witness tolerance and, in the infinite-run discussion, a positive lower bound used in a squeeze. It is not a summand of `H^1`. This manuscript does not state an equality between the group `H^1` and a scalar.

Closed and nonclosed sectors are the split in deposited section 1.3. Dual observability, observer passivity, resolution and grammar capacity, contextual congruence, witness-rank, and the licensed lift contract stay as stated in sections 1.6 through 1.8 and section 1.10. Higher degree is section 2.0, claims L1 through L7, with the restrictions written there. Those sections are not collapsed into the degree-1 cycle below.

## Raw closure is not repaired closure

The deposited $\Gamma_2$ is raw closure, $\|d_1 h\|_1$. ANA-108 uses the same printed name for repaired closure, $\min_u\|d_1 x+a_2 u\|_1$. This manuscript does not rename either quantity to a shared $\Gamma_2$.

Take $C^0=0$, $C^1=C^2=\mathbb Q$, $d_0=0$, $d_1=I$, $a_2=I$, and $x=1$. Then $\Phi_1=1$, raw closure is $1$, and repaired closure is $0$. The deposited classification of raw closure $1$ is ActiveClosureFailure. ANA-108 classifies repaired closure $0$ with positive $\Phi_1$ as CoherentResidual. Both labels match their own definitions.

Write $M_1=\operatorname{im} d_0$ and $M_2=\operatorname{im} a_2$. Raw closure descends to $\kappa:C^1/M_1\to C^2$, and repaired closure descends to $\bar\kappa:C^1/M_1\to C^2/M_2$. Then $\ker\kappa\subseteq\ker\bar\kappa$, with equality exactly when $\operatorname{im} d_1\cap M_2=\{0\}$. The sequence $0\to H^1_{\mathrm{raw}}\to H^1_{\mathrm{repair}}\to\operatorname{im} d_1\cap M_2\to 0$ is a proposed bridge. It is not a theorem of this manuscript and not a Lean result opened here.

`fm/lean/Aleph/0.4.1.13.5.ResidualDistance.lean` records `gammaRepair_le_gammaRaw`, `zero_tests_on_image_iff`, and `intersection_eq_zero_of_hit` for integer lists. Those statements were opened. They were not recompiled, and they do not prove the sequence.

ANA-666 One does not supply the cochain, the gauge, or the historical partition $\mathrm{Real}_0=\text{Primitive Difference}\cup\text{Structure}$. That partition stays out of the active account of this working note.

## Conditional reflection

Section 1.9 labels Conditional Reflection `[CONJECTURE, CONDITIONAL]`. The sketch's universal-property step assumes Lemma S6 (PL-000-1), the initiality of the certified minimal constructor increment. S6 is the deposited open obligation. Nothing in sections 1.0 through 1.8 depends on it. This manuscript does not close S6.

This manuscript adds a further question: whether a repeated lawful structural extension can shorten proofs that have already been written. The Aleph measurement in ANA-668 is local. `Adequate` is definitionally fiber constancy of one total step, and deleting the Discovery forwarders removes a second import path. That measurement is not a law for every module, and it is not a proof of Conditional Reflection.

## What Aleph's three-edge period is not

`fm/lean/Aleph/0.4.0.0.0.CyclePeriod.lean` defines `period` as the sum of three integer edge values on one cycle `0 → 1 → 2 → 0`. `exact_iff_period_zero` says `IsExact g ↔ period g = 0` for those maps. `twisted_period_is_one`, declared in that file beside `nonzero_period_not_exact`, says `period twistedOneCochain = 1` and that the cochain is not exact. The value `1` is an integer. It is not an element of `ker(κ^1)`, and the theorem does not mention `ε`.

The relationship is a genuine separation. The cycle's `d0` is an edge difference of vertex integers. ANA-110's `d0`, `d1`, and `κ^1` are the operators of the deposited complex, including the extension that is not a canonical direct sum. Agreement of the word "exact" on one finite cycle is not an identification of the two constructions.

## Obstructions kept

- Lemma S6 is not proved.
- A splitting of `Q^1` is not canonical.
- `H^1 = 0` over `ℚ` for the deposited `ℝP^2` witness is a rational-cohomology statement in section 2.0. It is not the integer period of the Aleph cycle, and it is not `0 + ε`.
