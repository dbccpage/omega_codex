# Manuscript snippets (insert only after duplicate-owner diff; AuthorityEffect: None)

## 010 finite QM — Born fibers: monomial preservation, Hadamard failure
For a fixed basis, proportions w_i=|c_i|² re-encode amplitudes redundantly
(static QM-020 statement intact). Preservation under a unitary holds **iff
the unitary is monomial** (permutation ∘ diagonal phases: identity/diagonal
phase leave proportions unchanged, permutation permutes them; cross terms
U_ij conj(U_ik) must vanish row-wise). Non-monomial mixing has no finite
modulus: Hadamard mixing (a+b,a−b) sends (3/5,4/5) and (3/5,−4/5), identical
proportions (9/25,16/25), to (49/50,1/50) and (1/50,49/50), total variation
24/25 from pre-mixing variation 0. Hence no finite C bounds post-mixing
proportion TV by pre-mixing TV in general. The valid direction is the
converse: a²−b²=(a−b)(a+b), proportions are a Lipschitz image of amplitudes.
holds_on: exact rationals; general iff is written proof, Lean/Python prove
positive classes + row necessity + Hadamard counterexample. Does not
establish: Born rule, Gleason, or any continuum statement. Evidence: Lean
`born_*`, Python `born_phase_fiber_family`, `born_hadamard_tv_24_25`,
`born_*_preserve`.

## 010/011 — local data without joint witness
Bell density and the classically correlated mixture have identical one-party
reductions I/2 on both sides and differ globally (off-diagonal 1/2 vs 0); dephasing
maps the former to the latter preserving reductions. Local algebras plus local states
therefore do not determine the global state: the joint witness is additional data,
and channel action can be locally invisible. holds_on: explicit 4×4 rational matrices.
CPTP status of dephasing is a Term, not proved here.

## 011 sheaf/Born — name the descent failure witness
"Descent fails" is under-specified. The following are observed witnesses,
not an exhaustive or mutually exclusive classification; one failure can
exhibit several. Distinguish, where a witness is cited: incompatible kernels; pairwise
compatible with no global section (triangle parity, 0/8); sign-cocycle product −1
with local trivialisations; noncommuting restrictions; graded-sign flip
(Koszul τ²=id, but odd–odd τ=−plain swap; J(x,y)=(−y,x), J²=−id, is not τ);
missing joint witness with all reductions fixed; positive-extension
failure (CHSH ≤2 deterministic, PR box 4 no-signalling). Repairs differ per mode.
Consistent with CROSSWALK refutations: none of these witnesses yields Born
exponent, normalisation, or I₃=0. A normalizer/seed search failing is not
a nonexistence proof unless complete over the stated class.

## 006_mub — seeds vs universals
d=2 (3 bases) and d=3 (4 bases, ℚ(ω) slope construction over F₃) verified exactly,
cross ratios 1/2 and 1/3; Hadamard H₂/H₄/H₈ orthogonal. Prime-power constructions
are seeds: they prove existence where the field exists. Excluding seed classes at
d=6 does not prove nonexistence; MUB(6) remains open and every exclusion claim must
name its seed class and equivalence relation.

## 000 GR — boundary snippet
Locality/descent machinery (nets, causal complements, time-slice, Haag duality as
in LocalAlgebrasLean/LinearAQFT listings) supplies vocabulary and a free-field
benchmark, not a derivation of GR. No Einstein-equation, continuum-limit, or
manifold-reconstruction claim follows; descent ⟺ manifold-like stands refuted as
stated (011). Finite causal/Regge claims must carry their own exact witnesses.

## 001 quantum waves — proportions cannot carry dynamics
Classical-action wave reconstruction acts on amplitude+phase; proportion-only data
quotients out the phase fiber along which dynamics moves (fixed proportions
(9/25,16/25), post-mixing proportions sweeping to (1/2,1/2)). A proportion-only
descent of the wave is underdetermined exactly, not approximately.

## 007 QC — locality-preserving and locally invisible channels
QCA/locality-preserving automorphisms (QCALean listings) make finite propagation a
theorem-shaped purchase; conversely dephasing shows a channel can act nontrivially
globally while every one-party reduction is unchanged — tomographic claims need
joint witnesses, and MUB tomography inherits the seed/universal distinction at d=6.
