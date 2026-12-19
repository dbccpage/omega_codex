# Paper 012 — QM branch section (Child C draft, for coordinator integration)

> **Integration fence.** Drafted against the local staged copy
> `track_d_repair3/stage/experiments/012_gr_sr_gm_bell_aleph_one/paper.md`
> (4,365 lines; EXP-12–16, Part IV §IV.1–IV.9, OP-04, ledger A-20–A-30).
> That staged tree is Track D / PR #1530 territory: **do not splice this
> text into `paper.md` on that branch without re-pinning the current head
> and checking for parallel commissions** — main and the PR head move
> within hours, and a direct edit here is a merge-conflict and
> stale-head risk. This file is a standalone section for the coordinator
> to place (suggested: after §IV.9, before Part V, or as a replacement
> spine for Part IV retaining IV.1–IV.9 as evidence annexes).
> Declaration names in `⟨decl:…⟩` are placeholders to be reconciled
> against the canonical Lean owners by the coordinator; none is asserted
> to exist.

## IV.10 The QM branch as a witnessed spine

The quantum branch is not a derivation of Hilbert space or of the Born
rule, and no node below is a privileged container (no ambient Hilbert
space, probability space, or spacetime is assumed in order to state the
records). It is a chain of finite, checkable demands. Each edge states
what is **admitted**, what is **demanded**, the **obstruction** that
witnesses failure of the cheaper presentation, the **extension** that
repairs it, the **adequacy** actually established (forget∘lift recovers
exactly the demanded records, no more), and the **assumptions** priced
as Terms. Statuses use the paper's CODA vocabulary (§0): `PROVED`,
`CHECKED`, `CONDITIONAL`, `ASSUMED`, `CONJECTURE`, `REFUTED`,
`NOT DERIVED`; records are `[S]` stipulated or `[M]` model-generated,
never laboratory data.

```
witnessed distinction → records → context comparisons → weights
  → composition / interference → classical obstruction → amplitude
  → inner product → finite QM → conditional continuum
```

### Edge 1 — Witnessed distinction → records
- **Admitted:** local coincidence, reliable event/setting/outcome
  identity, local row order (T-P-01; §2.2). No global simultaneity,
  external time, or manifold.
- **Demand:** a finite record that two preparations/settings/outcomes
  differ, joinable across ships only by trial identity.
- **Obstruction:** order alone does not determine durations or a
  privileged process (T-P-01 collision); one ping leaves the echo
  interval $a\prec b\prec a'$ unresolved.
- **Extension:** local ledger rows $(k,\tau_{A,k},x_k,a_k)$,
  $(k,\tau_{B,k},y_k,b_k)$ (EXP-12), retained unjoined until reunion.
- **Adequacy:** records recover exactly the witnessed distinctions and
  coincidences; nothing about unchosen settings is encoded.
- **Assumptions:** identity/coincidence reliability `ASSUMED`;
  acyclicity only where a partial order is formed.
- **Ref:** ⟨decl:qm_witnessed_distinction⟩, ⟨decl:qm_local_record⟩.

### Edge 2 — Records → context comparisons
- **Admitted:** the joined finite count table $N(x,y,a,b)$, sixteen
  nonnegative integers, $x,y,a,b\in\{0,1\}$ (EXP-12 `[S]`).
- **Demand:** compare the four context tables $(x,y)$ on their overlaps;
  decide marginal consistency (no-signaling read from the tables).
- **Obstruction:** none at this level for the isotropic family — local
  marginals are $1/2$ and no-signaling holds. Local-green is not
  global-green (Part V.3); that gap is Edge 6, not a defect here.
- **Extension:** context-indexed tables $p_C$ with explicit overlap
  (marginalization) maps; setting labels retained, not forgotten.
- **Adequacy:** marginalization recovers each one-party table exactly;
  counterfactual outcomes remain unrecorded, as they must.
- **Assumptions:** reliable trial pairing `ASSUMED`. Setting
  independence and Bell-local factorization are *additional* physical
  assumptions, not properties of the counts.
- **Ref:** ⟨decl:qm_context_table⟩, ⟨decl:qm_no_signaling_of_isotropic⟩.

### Edge 3 — Context comparisons → weights
- **Admitted:** nonnegative counts with $Z=\sum_i w_i>0$ (§IV.1).
- **Demand:** normalized weights $p_i=w_i/Z$ comparable across contexts
  and repetitions.
- **Obstruction:** normalization is a convention, not a discovery:
  proportions exist only after repetition/normalization conventions are
  declared; no probability space is supplied by finite counts.
- **Extension:** the isotropic family
  $p_\eta(a,b\mid x,y)=(1\pm\eta)/4$ by $a\oplus b=xy$, with exact
  rational instances $\eta=1$ (PR), $3/4$ ($(7,1,1,7)/16$), $3/5$
  ($(4,1,1,4)/10$) (EXP-12/13).
- **Adequacy:** $p_\eta$ reproduces all sixteen counts and both
  marginals exactly at each displayed $\eta$ `CHECKED`.
- **Assumptions:** repetition identification across trials `ASSUMED`;
  exact/noiseless reading `[S]` — at finite resolution every "$=$"
  becomes interval feasibility (§0 finite-test rule).
- **Ref:** ⟨decl:qm_normalize_weights⟩, ⟨decl:qm_isotropic_table⟩.

### Edge 4 — Weights → composition / interference
- **Admitted:** joint tables with identical uniform local marginals —
  independent, correlated, anticorrelated (EXP-14); separate vs
  recombined two-alternative weights at $\phi=0,\pi,\pi/2$ (EXP-15).
- **Demand:** (i) retain correlations that marginalization forgets;
  (ii) distinguish adding separate weights from combining alternatives
  before readout; (iii) represent order effects of sequential
  operations.
- **Obstruction:** products of local weights represent only
  independence; separate nonnegative weights cannot produce the
  destructive row $P_0=0,P_1=1$ at $\phi=\pi$ within the additive model.
  Noncommutation alone forces nothing quantum: reset maps and
  3-state permutations are finite classical countermodels (§IV.8).
- **Extension:** joint (not marginal) tables as the compositional
  record; sequential operation words retained. Tensor closure
  $V_A\otimes V_B$ only under bilinearity + product spanning + local
  tomography — classical joint tables satisfy the same bookkeeping, so
  tensor notation is not QM.
- **Adequacy:** joint tables recover marginals and the correlation
  residual; operation words recover both composition orders.
- **Assumptions:** additive amplitude combination is admitted only
  where the interference obstruction is claimed (Edge 7); bilinearity /
  spanning / local tomography priced separately `CONDITIONAL`.
- **Ref:** ⟨decl:qm_joint_vs_marginal⟩, ⟨decl:qm_noncommuting_classical⟩.

### Edge 5 — Composition/interference records → classical obstruction
- **Admitted:** the four context tables of Edge 3, locally consistent.
- **Demand:** one common nonnegative assignment over
  $(a_0,a_1,b_0,b_1)$ — a positive global joint whose marginals are
  the context tables.
- **Obstruction:** CHSH. Each of the 16 deterministic assignments has
  $S=\pm2$; every nonnegative mixture has $|S|\le2$, but the isotropic
  family has $S=4\eta$, violating for $\eta>1/2$ (T-Q-01 `PROVED`).
  At $\eta=1$ this is a support contradiction
  ($a_0=b_0,a_0=b_1,a_1=b_0$, yet $a_1\ne b_1$); for $1/2<\eta<1$ it
  is numerical convex infeasibility with full support — not holonomy
  (Part V.4). Violation implies neither signaling, nor negative
  observed probabilities, nor Hilbert space. PR ($S=4>2\sqrt2$) is not
  a standard quantum record at all.
- **Extension:** exactly one demand is relaxed per repair (§IV.3):
  retain context labels, retain separate tables, duplicate variables,
  or admit signed global weights. Signed repair is priced exactly:
  $N^*(\eta)=\eta-\tfrac12=(S-2)/4$ for the isotropic family
  (T-Q-02 `PROVED and CHECKED`; $N^*=1/2,1/4,1/10$ at
  $\eta=1,3/4,3/5$). For general tables the residual is a separate LP,
  class-relative, minimizer not necessarily unique; it is not an
  observed physical negativity.
- **Adequacy:** signed $q$ marginalizes to the context tables exactly;
  the forget map (marginalization) is unchanged — only positivity was
  surrendered. No repair recovers a positive context-free joint; a
  positive decoding of residual records would recreate the forbidden
  joint.
- **Assumptions:** finite-test scope (§0): exact $S>2$ excludes the
  positive-joint class *conjoined with* the protocol assumptions
  (pairing, identities); it does not identify which conjunct failed,
  nor certify a universal quantum law.
- **Ref:** ⟨decl:qm_chsh_bound⟩, ⟨decl:qm_isotropic_no_positive_joint⟩,
  ⟨decl:qm_signed_residual_optimum⟩.

### Edge 6 — Classical obstruction → amplitude
- **Admitted:** EXP-15 interference table `[S]`; EXP-13 root
  coordinates, e.g. $p=(1/4,1/4,1/2)$,
  $\psi=(1/2,1/2,1/\sqrt2)$.
- **Demand:** a presentation in which alternatives combine *before*
  readout and can cancel, while readout weights stay nonnegative.
- **Obstruction:** nonnegative amplitudes read by squaring and
  forgotten by summing squares *are* a positive classical joint, hence
  obey CHSH (§IV.5, A-24 `PROVED`); orthogonal nonnegative vectors have
  disjoint supports. Square roots alone add no information:
  $\psi_i=\sqrt{p_i}$ is invertible on the nonnegative orthant
  (T-Q-03 `PROVED`), and the layer-cake lift embeds $\sqrt{d_1}$, not
  ordinary $L^1$, in a Hilbert space (T-Q-04 `PROVED`) — Hellinger
  geometry, not quantization. Roots do not preserve mixtures; Markov
  maps go nonlinear in root coordinates.
- **Extension:** signed real amplitudes suffice for the $0,\pi$ rows;
  a real two-component amplitude $z=(x,y)$,
  $\mathcal N(z)=x^2+y^2$, with vector addition and rotation as phase
  shift, represents the full table:
  $P_0(\phi)=(1+\cos\phi)/2$, $P_1(\phi)=(1-\cos\phi)/2$ (§IV.6,
  A-25 `CHECKED within additive model`). Complex notation $z=x+iy$ is
  convenient, **not forced**; a real two-qubit $\Phi^+$ model attains
  $S=2\sqrt2$, so Bell violation does not force $\mathbb C$.
- **Adequacy:** $\mathcal N$ forgets exactly sign/relative-phase
  information (modulus-square fiber); two readouts
  $q_+=(1+\cos\theta)/2$, $r_+=(1-\sin\theta)/2$ recover
  $(\cos\theta,\sin\theta)$ up to the common-phase gauge; one readout
  leaves $\theta\leftrightarrow-\theta$ ambiguous.
- **Assumptions:** additive combination `ASSUMED` for this model
  class; contextual readouts, nonlinear wave models, and other
  coherent models remain compatible alternatives (EXP-15).
- **Ref:** ⟨decl:qm_nonneg_amplitude_chsh⟩, ⟨decl:qm_sqrt_lift⟩,
  ⟨decl:qm_real_plane_interference⟩.

### Edge 7 — Amplitude → inner product
- **Admitted:** amplitude records with both combination signs
  available and a quadratic readout $\mathcal N$ (Edge 6).
- **Demand:** a bilinear comparison $B(x,y)$ recovered from readouts of
  combined alternatives — relative phase as a number, not a picture.
- **Obstruction:** polarization alone is insufficient:
  $\mathcal N(x)=x^4$ has sums and squares but fails the parallelogram
  law and its polarization expression is not bilinear (CM-Q-01
  `CHECKED`). Positivity is a further demand; the indefinite ship
  invariant $Q$ cannot be imported as a probability norm (Part V.4.6).
- **Extension:** *if* the parallelogram law holds,
  $B(x,y)=\tfrac14[\mathcal N(x+y)-\mathcal N(x-y)]
  =\tfrac12[\mathcal N(x+y)-\mathcal N(x)-\mathcal N(y)]$ is bilinear;
  a linear map preserving total squared weight for every input then
  satisfies $U^*U=I$ by polarization (§IV.7, A-26 `CONDITIONAL`).
- **Adequacy:** $B$ recovers relative inner products from the demanded
  combined readouts; it does not recover absolute phase (gauge) and
  does not supply dynamics — $U^*U=I$ is conditional algebra, not a
  derivation of unitary evolution.
- **Assumptions:** quadraticity/parallelogram + positivity priced as
  Terms; neither follows from the finite tables.
- **Ref:** ⟨decl:qm_polarization_conditional⟩,
  ⟨decl:qm_polarization_countermodel⟩.

### Edge 8 — Inner product → finite QM
- **Admitted:** finite nonnegative normalized tables with declared
  operational equivalences (preparations/measurements/sequential
  operations identified iff indistinguishable on all records; a label
  $A_0$ in two contexts is the *same* effect) (OP-04 §2.2).
- **Demand:** a finite state/effect presentation recovering every
  recorded probability, with composition and sequential operations.
- **Obstruction:** the records underdetermine the theory. The isotropic
  family classifies exactly as: positive classical joint
  $\eta\le1/2$; real *or* complex quantum $\eta\le1/\sqrt2$;
  no-signaling GPT $\eta\le1$ (OP-04 §2.4). Bell + interference do not
  distinguish real from complex, nor QM from GPT (PR is GPT-valid,
  QM-invalid). Three MUBs exclude the 2-dim rebit, not higher-dim real
  QM; local tomography excludes real-qubit composition (the
  $Y\otimes Y$ witness, OP-04 §2.6), not arbitrary GPTs.
- **Extension:** (a) the free operational GPT — preparation classes as
  probability vectors, state cone $K$, effects as affine evaluation
  functionals, order unit $u$ (OP-04-A `PROVED`) — always exists and is
  the minimal honest closure; (b) a *stipulated* finite quantum
  certificate: $\rho\succeq0$, $\operatorname{Tr}\rho=1$,
  $0\preceq E_o\preceq I$, $\sum_oE_o=I$,
  $P(o)=\operatorname{Tr}(\rho E_o)$, plus declared transformation and
  composition rules (OP-04 §2.3). (b) is admitted as a model, never
  derived from (a).
- **Adequacy:** GPT forgets exactly operationally indistinguishable
  labels and recovers all recorded $P(o\mid p,m)$ affinely; unmeasured
  preparations/effects/compositions stay underdetermined. A quantum
  certificate recovers the tables it was built for; global unitary
  basis change is gauge. Neither adequacy statement selects a unique
  theory (T-Q-05, A-30 `NOT DERIVED`).
- **Assumptions:** mixture-affinity of sequential operations demanded
  separately (excludes nonlinear root-coordinate dynamics); Born
  identity, positive cones, scalar field, tensor rule, and dynamics
  are certificate inputs, not conclusions.
- **Ref:** ⟨decl:qm_free_gpt_realization⟩,
  ⟨decl:qm_chsh_classification⟩, ⟨decl:qm_mub_rebit_exclusion⟩,
  ⟨decl:qm_local_tomography_witness⟩.

### Edge 9 — Finite QM → conditional continuum
- **Admitted:** a finite presentation from Edge 8, plus — only if
  explicitly admitted — rich infinite families: all preparations/
  effects, smoothness, completeness, a $C^*$-algebra of local
  observables with microcausality (Part VI.2).
- **Demand:** continuum QM: Hilbert-space representation, Born rule
  for all effects, reversible dynamics, relativistic locality.
- **Obstruction:** finite records neither prove nor refute continuum
  universals (§0); they test specified instances. GNS supplies a
  Hilbert representation *given* a state on a $C^*$-algebra — imported,
  conditional, and noncanonical on curved backgrounds (no preferred
  vacuum/Fock representation). Microcausality gives no-signaling with
  Bell violation, but Bell factorization is stronger, and compatibility
  of the EXP-16 stipulated model (T-J-01) is not a joint obstruction
  theorem nor backreaction.
- **Extension:** conditional continuum models only, each labelled with
  its imported Terms (algebra, state, regularity, topology,
  renormalization where applicable). The Lorentzian metric is never
  identified with the positive inner product.
- **Adequacy:** restriction of a continuum model to the finite records
  recovers them; the converse lift is many-to-one (real/complex/GPT
  and continuum variants share finite restrictions), so finite
  adequacy never certifies the continuum member.
- **Assumptions:** everything continuum — `CONDITIONAL` at best,
  `NOT DERIVED` as reconstruction (ledger F, A-30).
- **Ref:** ⟨decl:qm_continuum_restriction⟩ (statement only; no
  continuum claim is machine-checked).

## Stipulated vs reconstructed

| Item | Status |
|---|---|
| EXP-12–15 tables, $\eta$ instances, interference rows | `[S]` stipulated; not laboratory data |
| EXP-16 tidal/depolarizing tables | `[M]` model-generated in an admitted benchmark |
| CHSH bound, positive-joint obstruction, signed residual $N^*$ | reconstructed: `PROVED`/`CHECKED` from the tables (T-Q-01/02) |
| Square-root / layer-cake identities | reconstructed algebra `PROVED`; no new empirical content (T-Q-03/04) |
| Signed-real / real-plane amplitudes | representation `CHECKED` within the additive model; $\mathbb C$ not forced |
| Inner product via polarization | `CONDITIONAL` on parallelogram + positivity |
| Free operational GPT | reconstructed minimal closure `PROVED` (OP-04-A) |
| $\rho$, $E_o$, Born identity, tensor rule, dynamics | stipulated certificate inputs; unique QM `NOT DERIVED` (T-Q-05) |
| Continuum Hilbert/Born/dynamics, joint backreaction | `NOT DERIVED`; conditional models only |

Machine-check scope is unchanged by this section: the exact checker
covers the Bell-negativity instances ($\eta=1,3/4,3/5$; 16 assignments)
and mutation controls; T-Q-03–T-Q-05, CM-Q-01, and OP-04 rest on the
arguments in the text, not on exact checking (§0 correspondence table).

## Finite–continuum bridge fences

1. A finite pass licenses a universal only via a stated reduction
   theorem (exhaustive finite domain or certified rank/degree bound);
   finite compatibility with linearity/quadraticity is never universal
   linearity/quadraticity.
2. A finite fail falsifies the conjunction
   model-class ∧ protocol-assumptions, not one conjunct, and certifies
   no universal quantum law.
3. Obstruction margins ($S-2$, $N^*$) are values at this record, not
   robustness certificates without a certified variation bound against
   an error budget.
4. Continuum imports (Hölder, GNS, EPS, Minkowski reconstruction) keep
   their infinite-family hypotheses as Terms; finite instances test,
   never discharge, them.
5. "Complete / minimal / unique / iff" are relative to the named model
   class, record types, and admissible operations (T-P-07) — in
   particular "minimal GPT" and the $\eta$-classification.
6. No privileged container at any node: Hilbert space, probability
   space, and spacetime enter only as declared model classes whose
   restriction maps to the finite records are stated.

## CODA status ledger (QM branch)

- `PROVED`: T-Q-01, T-Q-02 (also `CHECKED`), T-Q-03, T-Q-04,
  OP-04-A, A-20–A-24.
- `CHECKED`: A-25 (additive model), CM-Q-01, T-C-01 independence,
  EXP-16 joint model as model (A-29).
- `CONDITIONAL`: polarization/inner product and tensor closure (A-26),
  microcausal no-signaling (A-28), $\eta$-classification's quantum
  band as a model class.
- `ASSUMED`: record identity/pairing, repetition identification,
  additive combination (Edge 6 only), operational equivalences.
- `REFUTED`: nonnegative-amplitude Bell repair; ordinary-$L^1$ Hilbert
  isometry; "Bell forces $\mathbb C$"; "noncommutation forces phase".
- `NOT DERIVED`: unique Hilbert/Born reconstruction, scalar field,
  physical tensor rule, QM dynamics, continuum limit, joint
  gravitational–quantum obstruction/backreaction (T-Q-05, T-J-01, A-30).

## Top 5 obligations

1. **Reconcile placeholders** `⟨decl:qm_*⟩` against canonical owners;
   discharge or fence each (no duplicate owner, no shim). Coordinator.
2. **General signed-residual LP**: characterization beyond the isotropic
   family (uniqueness of minimizer, dependence on admissible class),
   with exact rational certificates. (Extends T-Q-02; OP-08 adjacent.)
3. **Real/complex/GPT discrimination**: minimum-cardinality record
   separating the three classes with proved lower bounds — current
   MUB/local-tomography witnesses exclude only the rebit and real-qubit
   composition (OP-08; audit caveat on procedure counts stands).
4. **Finite-resolution bridge**: interval-feasibility versions of
   Edges 5–7 with certified margin-vs-variation robustness bounds, so
   `[S]` equalities survive an error budget.
5. **Composition law**: derive or refute mixture-affinity and local
   tomography from stated operational demands, or keep both priced as
   Terms in every finite-QM claim; without this, Edge 8's GPT→QM step
   remains stipulation, and Edge 9 remains conditional only.

## Coordinator reconciliation (2026-12-19)
Placeholder `⟨decl:qm_*⟩` names map to actual declarations in
`lean/Paper012QM.lean` (43 theorems, core-only v4.33.0, sorryAx 0):
weights/Born `weights_normalize`, `born_normalizes`,
`representation_not_derivation`, `phase_loss_sign`, `born_not_injective`;
Bell `chsh_det_bound`, `mixture_bound`, `no_nonneg_global_pr`,
`signed_pr_receipts`, `pr_marginals`; composition `nonfactorizable`,
`orthogonal_necessity`, `orthogonal_sufficiency`,
`sign_flip_preserves_weights_not_interference`; unification
`collision_blocks_decoder`, `interference_collision`, `bell_collision`,
`schur_collision`, `obstructions_not_identical`.
Splice point: after §IV.9, before Part V, on a fresh re-pin of main/#1530;
this staged section does not overwrite paper.md (conflict fence).
