# U0 to finite QM and WDP, as inputs and obstructions

program_id: finite-qm-wdp
role: program

This is a reading line over the finite-QM and WDP crosswalk. It records the algebraic generator, the Born boundary, the record boundary, and the Bell boundary as that note states them: inputs or obstructions, not a derivation from marks. The classical area-preserving flow stays in the dynamics program. The relative-state reading stays in the Everett program.

## Start

The shared U0 comparison is the pair of maps D: X → X → R and Z: R → Prop in [virtual work from primitive difference](../../../../../../experiments/ana_001_to_dynamics/virtual_work_from_difference.md). N(x, y) := Z(D(x, y)) is the zero test. The crosswalk below (see [Source connections crosswalk](#source-connections-crosswalk)) reads later finite-QM and WDP passages against the picture sheets. Its opening sequence is declared comparisons, composable histories, signed differences, reports that may forget needed distinctions, an observer-relative pairing, a compatible quarter-turn, and conditional quantum states and transformations. Each arrow has a hypothesis. The crosswalk does not claim that the hypotheses follow from an unstructured mark.

The signed-mixing and quarter-turn steps of that sequence are the L1–Hilbert program. This line starts from the same comparison and then follows §§4–5 of the crosswalk, where the Hamiltonian result, Born, records, and Bell are given their limits.

## Steps

1. The algebraic generator (§4 of the crosswalk, and the closing section of [math sheet v5](../../../../../../experiments/ana_001_to_dynamics/math_sheet_v5.md)). Supply the full matrix algebra M_d(Q(i)), its conjugate-linear adjoint, and a Q(i)-linear map δ that obeys the product rule δ(AB) = δ(A)B + Aδ(B) and δ(A†) = δ(A)†. The sheet sets S = Σ_j δ(E_{j1}) E_{1j}, replaces S by (S − S†) / 2, and puts H_0 = iS. Then H_0 is self-adjoint and δ = −i[H_0, ·], unique modulo a rational scalar multiple of the identity. The product rule is a substantial assumption. It is not obtained by showing two frames of an arrow. The result supplies no clock, no exponential flow, no physical energy, and no selected continuous interpolation. Proofs §4.3, as the crosswalk reports it, adds a visual limit: a two-label toggle has no half-step among two-label maps, and a fixed unitary full step has more than one logarithm. The endpoints do not determine the motion between them.

2. Direction after joining, as an obstruction to a report-only update (§5). Equal square reports can separate after the same mixing map. Population descent for integer matrices holds exactly when each row has at most one nonzero entry. The signed carrier, the report, and the mixing operation remain inputs. The crosswalk calls this a failure of a particular report, not a failure of all l1 geometry. The normalized rational example is ψ± = (3, ±4) / 5 with the orthogonal U displayed in the crosswalk's §7. The square report stays supplied.

3. A squared readout, inside a stated family (§5). The crosswalk's power-family fact is that (3/5)^p + (4/5)^p = 1 selects p = 2 within that family. The Pythagorean context, the power family, and the normalization requirement are inputs. The crosswalk does not call this uniqueness among all readouts. A broader trace form, as the crosswalk reports FQM §13.8.13, needs positive normalized valuations additive on all effects of the supplied rational or Hermitian matrix carrier. Matrix order and effect additivity are inputs. Projection-only rational frame additivity is a weaker boundary, and the account retains it.

4. Records, without a many-worlds selection (§5). A coherent joint state and its dephased mixture can share pointer reports and still respond differently to an admitted joint control. The joint carrier, the preparation, the coupling, the readout, and the ability to reverse the coupling are inputs. The crosswalk says this picture must not identify an entangled pure state with a classical mixture, and it does not prove many worlds uniquely. Finite equal-weight counting represents rational weights and cannot exactly represent the irrational weights the crosswalk exhibits. A branch decomposition, and any reading of counts as probabilities, stay inputs. The worlds verdict itself is the Everett program: worlds are not needed and not excluded.

5. Bell, as a stated obstruction and a stated model (§5). A positive common joint law bounds CHSH by 2. A supplied rational quantum model gives 14/5. A real algebraic model attains 2√2. The state, the tensor composition, the measurements, and the Born pairing are inputs. Physical locality and setting independence belong to the physical interpretation and are not derived here. The crosswalk notes that a minus sign changes position between sections of the source it read, and that the bounds match under a local sign relabeling.

## Terms

Parties to the generator agree on the full algebra over Q(i), the adjoint, and the product rule. Uniqueness is modulo a rational scalar identity. Parties to the squared-rule sentence agree on the power family and the normalization (3/5)^p + (4/5)^p = 1. Parties to the Bell sentence agree on a positive common joint law for the classical bound, and on the supplied models for 14/5 and 2√2. Nothing in this list selects physical energy, a clock, or a unique outcome.

The crosswalk's later corrections stay in force as limits on this line. Trace-norm shape, under all-dimensional contractivity for every CPTP channel, is fixed up to one common scale, and the domain and the normalization remain inputs. The rational turns Q/Z complete to the circle R/Z in the usual circle metric, not to the time line.

## Checked and paper

The crosswalk is a targeted reading. It says it is not a full audit of the WDP monograph, not a Lean build, and not a verification of publication history. It records SHA-256 values of the three supplied files it read and says the associated Lean code was not run there. The independent core review is preserved verbatim in the historical adversary note. This program does not edit that note and does not rerun Lean or Cargo.

The generator identities and the CHSH numbers above are the crosswalk's and the math sheet's stated results under the inputs those passages name. This program does not promote them to a derivation from the zero test alone.

## Bound

This program does not derive Born probabilities, Everett's interpretation, Bell correlations, or physical laws from marks alone.

Balance, the algebraic generator, Born, records, and Bell remain inputs or obstructions on this line. A product-rule generator on matrices is not the classical area-preserving Hamiltonian flow; that flow is the dynamics program. This program is new text beside that package.

## Sources

- [virtual_work_from_difference.md](../../../../../../experiments/ana_001_to_dynamics/virtual_work_from_difference.md), U0 comparison
- [math_sheet_v5.md](../../../../../../experiments/ana_001_to_dynamics/math_sheet_v5.md), the separate algebraic Hamiltonian route
- [l1_hilbert_source_map.md](l1_hilbert_source_map.md), the preceding signed-mixing line

## Source connections crosswalk

*(Merged from `09_finite_qm_and_wdp_source_connections.md`, read 2026-11-03 against FQM v0.56.0, Proofs 2026-10-26, and WDP v2.4.5.)*

**Opening sequence:** Declared comparisons → composable histories → signed differences → reports that may forget needed distinctions → an observer-relative pairing → a compatible quarter-turn → conditional quantum states and transformations. Each arrow has a hypothesis; these texts do not claim that the hypotheses follow from an unstructured mark.

- **Noether-adjacent balance (WDP §5.12):** $\sum_v (d_0^* x)(v) = 0$ and $\langle A + d_0 \lambda, \gamma \rangle = \langle A, \gamma \rangle$ ($\partial \gamma = 0$) are static balance/loop identities; adding $z_{k+1} = z_k + d_0^* j_k$ gives discrete conservation $\sum_v z_{k+1}(v) = \sum_v z_k(v)$ without deriving Noether's symmetry/action theorem.
- **Addition and observer-relative pairing (WDP §§17.7–17.8):** Finite alternative formation and signed completion $\mathbb{N}^{(X)} \to \mathbb{Z}^{(X)}$ give unique additive extension; an additive observer $L$ defines $g_L(a, b) = L(a)^T L(b)$ with $\operatorname{Rad}(g_L) = \ker L$.
- **Quarter-turn (WDP §17.9, Proofs §4.2):** A supplied rational-linear $J$ with $J^2 = -I$ and $g(Jx, y) = -g(x, Jy)$ yields Gaussian-rational scalar action $(a+ib)x = ax + bJx$ and Hermitian form $h(x, y) = g(x, y) + i\,g(Jx, y)$ ($-J$ reverses orientation).
- **Algebraic generator (WDP §19A.6, Proofs §4.3):** A linear $\delta$ on $M_d(\mathbb{Q}(i))$ obeying the product rule and adjoint gives $S = \sum_j \delta(E_{j1})E_{1j}$, $\delta = -i[H_0, \cdot]$ with $H_0^\dagger = H_0$ (unique mod rational scalar identity), distinct from classical area-preserving flow; a two-label toggle has no two-label half-step and a fixed unitary has multiple logarithms.
- **Born, Everett, and Bell boundaries:**
  - *Direction after joining (Proofs §§1.2–1.4):* equal square reports separate after mixing; population descent holds iff each row has at most one nonzero entry.
  - *Squared rule (Proofs §2.2, FQM §13.8.13):* $(3/5)^p + (4/5)^p = 1$ selects $p = 2$ in the power family; positive normalized effect-additive valuations have trace form on the supplied matrix carrier.
  - *Records & branch counting (FQM §13.4, Proofs §4.5):* coherent joint state and dephased mixture share pointer reports yet differ under joint control; finite equal-weight counting cannot represent irrational weights.
  - *Bell (Proofs §§3.1–3.3):* positive common joint law bounds CHSH by $2$; rational quantum model gives $14/5$; real algebraic model attains $2\sqrt{2}$.
- **Later-source resolutions:** FQM §11.2 distinguishes scalar-identity vertex divergence (trace-zero repairs) from literal zero divergence (unrestricted Hermitian); FQM §11.3 shows in this model that all-dimensional CPTP contractivity selects trace norm up to scale; WDP §8.5 states strong disjoint additivity directly.

## Consolidated Working-Paper Reconciliation (`FQW-01`–`FQW-07`)

The consolidated experiment working paper [`experiments/ana_001_to_finite_qm_wdp/paper.md`](../../../../../../experiments/ana_001_to_finite_qm_wdp/paper.md) and its ledger [`experiments/ana_001_to_finite_qm_wdp/paper_claim_ledger.md`](../../../../../../experiments/ana_001_to_finite_qm_wdp/paper_claim_ledger.md) index the seven bounded steps above as `[FQW-01]` through `[FQW-07]`, matching this reading line and connecting directly to the sibling Everettian derivation in [`u0_to_everettian_qm.md`](u0_to_everettian_qm.md):

| Claim ID | Topic | Reconciled Scope in TFQM |
|---|---|---|
| `FQW-01` | Opening sequence `(D, Z) -> g_L -> J` | Matches `TFQM-54` (§2.4) and `S0`–`S2` of [`u0_to_everettian_qm.md`](u0_to_everettian_qm.md); balance identities (`WDP §5.12`) stay separate from Noether. |
| `FQW-02` | Algebraic generator $\delta = -i[H_0,\cdot]$ on $M_d(\mathbb{Q}(i))$ | Matches `TFQM-54` (§6.1) and `DYN-08`; supplies no clock, exponential flow, or physical energy; distinct from classical symplectic flow. |
| `FQW-03` | Mixing non-descent for $\psi_\pm = (3, \pm 4)/5$ | Matches `TFQM-11`, `TFQM-54` (§2.4, §3.2), and `EVE-02`; row-sparsity iff descent (`PhaseBlindFiber`). |
| `FQW-04` | $(3/5)^p + (4/5)^p = 1$ ($p=2$) vs. effect additivity | Matches `TFQM-14` and `TFQM-16` (§4.1); projection-only rational frame additivity stays a weaker boundary (`TFQM-17`). |
| `FQW-05` | Coherent records vs. mixture & branch-counting bound | Matches `TFQM-25`, `TFQM-29`, `TFQM-54`, and `TFQM-63` (`EVE-03`–`EVE-06`); worlds stay neither needed nor excluded. |
| `FQW-06` | Bell hierarchy $2 < 14/5 < 2\sqrt{2}$ | Matches `TFQM-23` (§5.2) and `TFQM-54`; sign conventions agree up to local sign relabeling; locality & setting independence stay interpretive. |
| `FQW-07` | Later-source resolutions (`FQM §11.2–11.3`, `WDP §8.5`) & $\mathbb{Q}/\mathbb{Z} \to \mathbb{R}/\mathbb{Z}$ | Matches `TFQM-07`, `TFQM-08`, and `TFQM-54` (§2.3, §2.4, §3.3); target reading only, not a standalone Lean/Cargo run. |

---

## Package witnesses (edition 1.2.0)

**AuthorityEffect:** None. $\mathcal{W} \notin \operatorname{args}(\operatorname{Pred})$.

Executable checks for this edition are [`code/python/wdp_generator_crosswalk_control.py`](../../code/python/wdp_generator_crosswalk_control.py), [`code/python/exact_carriers.py`](../../code/python/exact_carriers.py), and the slit and Everett controls linked from [`u0_to_everettian_qm.md`](u0_to_everettian_qm.md) and [`u0_to_double_slit.md`](u0_to_double_slit.md). The historical experiment paper remains an origin note.

**Witnessed [Python].** On $H = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ one has $H^2 = -I$. The commutator $\delta(A) = HA - AH$ satisfies the Leibniz rule $\delta(AB) = \delta(A)B + A\delta(B)$ for the sample pair $A = \begin{pmatrix} 1 & 2 \\ 0 & 3 \end{pmatrix}$ and $B = \begin{pmatrix} 0 & 1 \\ 4 & 1 \end{pmatrix}$ (`leibniz_holds`). The power defect $3^p + 4^p - 5^p$ equals $2, 0, -34, -288$ at $p = 1, 2, 3, 4$. Only $p = 2$ vanishes inside that set (`power_family_defect`, `exponent_selects_two`). The rational Bell comparison satisfies $2 < 14/5$ and $(14/5)^2 = 196/25 < 8$ (`rational_chsh_bounds`). Row sparsity holds for the identity and fails for the $(3/5, -4/5; 4/5, 3/5)$ block.

**Lamperti (Supplied; Derived [prose] for the separation actually checked).** Lamperti (Pacific J. Math. **8**, 459, 1958) and Li and So (1994) are external literature. Their full texts were not ingested. The cited statement is that a linear isometry of an $\ell^q$ space admits non-permutation isometric mixing with interference only for $q = 2$. This package does not formalize that classification. The in-repo separation is the power family above: inside $\{1, 2, 3, 4\}$ only the exponent $2$ has defect zero. OWE-3067 (the cases $p \in \{1, 3, 4\}$ as a general theorem) stays Open.

**Paper 080, two issues (Supplied, already the later-source reading).** Issue 1: FQM §11.2 distinguishes scalar-identity vertex divergence, repaired by trace-zero data, from literal zero divergence of an unrestricted Hermitian. Issue 2: CPTP monotonicity alone leaves a positive scale free (080:C2); all-dimensional contractivity together with an embedding and a left inverse pins that scale (FQM §11.3). WDP §8.5 states strong disjoint additivity directly. No third issue is added.

**Sakana routes and QM_091.** The route list (Lemma 0, Routes A, B1, B2, B3, and C) is written in [`u0_to_everettian_qm.md`](u0_to_everettian_qm.md). Route B2's conjugate is the Everett control, not a new WDP theorem. QM_091 is a scope fence: these witnesses do not decide Deutsch, Everett, or a threshold theorem. QM_094 stays the downgraded finite-overlap statement citing DER-24425 and DER-24440, which are not re-implemented here.

**Receipt.** `receipt=wdp_generator_crosswalk`, `AuthorityEffect=None`.

