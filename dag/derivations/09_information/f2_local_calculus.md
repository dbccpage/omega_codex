# F2 local calculus: DER-9125 and DER-9126

This slice proves the local analytic content of LGGR Volume I F2 from an actual
punctured epsilon–delta definition. It assumes a decidably linearly ordered
field. DER-9124 supplies an inhabited rational instance; the literal real-valued
paper specialization is still open.

## Source and reconstruction

The source is LGGR I section 7.1 and `lean4/06_activation_density.lean`, archived
under `atlas/archive/finite_obstruction_calculus/local_green_global_red/lggr_i_evaluated_path_kernels/`,
at source revision `5a132051a6ca5f44eed0d3e72c964d524b04208f`.
The [custody manifest](der_9126/evidence/source_custody.json) binds the archived
leaf and the reused and new modules. Archive files and previous receipts are
unchanged.

The old integer `activation_derivative_formula` is an expression identity proved
by reflexivity. The old first-order condition rearranges a supplied zero-expression
hypothesis. Their definitions and proof methods are retained in `SourceAlgebra`
in the new module, with adapted names/formatting. They are not treated as calculus.
The new result proves that the expression is the derivative, and derives its
vanishing from differentiability and an interior local maximum.

## Assumptions and exact result

`LocalCalculus` imports DER-9123. Its carrier has Lean core `Field`, lawful linear
order, `OrderedRing` and explicit `DecidableLE` instances. These are supplied
mathematical data, not consequences of the initial mark. No completeness or
Archimedean property is used.

For every positive epsilon there must be a positive delta such that every
nonzero increment h with |h| < delta satisfies
`|(f(a+h)-f(a))/h - v| < epsilon`. This is `HasDerivAt f a v`.
The module proves limit uniqueness, limit arithmetic, derivative uniqueness,
differentiability implies continuity, and the product rule. A local maximum on
a full neighborhood has derivative zero. A maximum relative to [0,1] gives that
conclusion under the explicit hypotheses `0 < a` and `a < 1`.

`ActivationScore.activation_derivative` proves, for supplied derivatives c and d:

```
S(x) = C(x) * (1 - D(x))
S'(a) = c * (1 - D(a)) - C(a) * d
```

`activation_interior_condition` combines this with an interior local maximum:
`c * (1 - D(a)) = C(a) * d`. It is a necessary condition. The functions are
field-total extensions; the theorem only consumes their behavior near a.
No monotonicity or range restrictions on C,D are needed for this local identity.
Applications claiming such restrictions must supply them separately.

There are 44 registered theorems in LocalCalculus and 15 in ActivationScore
(including the two integer baseline statements). Full theorem types and actual
axiom dependencies are in each node's `evidence/theorem_types.txt`; the policy
allows only `propext` and `Quot.sound`. No `Classical.choice`, `sorryAx`, new axiom,
or Mathlib dependency is admitted.

## Inhabited examples and hypothesis controls

Over the existing rational field:

- C(x)=D(x)=x has score x(1-x), a global maximum at 1/2, derivative zero there,
  and the F2 balance equation. The exact gap is (x-1/2)^2.
- f(x)=x has a maximum on [0,1] at 1 and derivative 1. Interiority matters.
- f(x)=(x-1/2)^2 has derivative zero at 1/2 but is not a local maximum.
- f(x)=-|x-1/2| has an interior maximum there and no derivative.

The Rust exact-fraction oracle compares actual Lean evaluations on 48 ordered
rows (six points and eight signed nonzero increments). Besides the quadratic,
it uses C(x)=x*x+1 and D(x)=x to exercise both terms of the derivative formula.
Its finite observations are not proofs of a limit. The limit proof is Lean's
quantified theorem. Sixteen corrupted tables must be rejected, and ten targeted
Lean statement/definition mutants must fail with compiling originals. Mutation
rejection demonstrates that these edits break elaboration; the explicit
counterexample theorems establish the mathematical hypothesis boundaries.

## Checks and evidence

Run `lake build`, then both registered receipt checks with `--verify-receipt`.
Run `OMEGA_TEST_LEAN_MUTATIONS=1 cargo test --offline --locked --manifest-path
code/rust/Cargo.toml -p checks_g09 --test test_f2_calculus -- --test-threads=1`.
On PowerShell set the environment variable separately. Normal runs preserve the
fixture; `OMEGA_F2_RECORD_FIXTURE=1` explicitly records a new comparison table.
See [validation](der_9126/evidence/validation.json) for the actual run outcomes,
including repository regressions and the scope of checks not run.

## Remaining gaps

The admitted field has no constructed real specialization or compatibility bridge
to the paper's real derivatives. A constructive real model need not have a
decidable total order; selecting a real host and its axiom policy is a substantive
next-slice choice. Completeness is unnecessary for these local theorems, but may
be needed for later existence theorems. Arbitrary optimum existence, sufficient
conditions, uniqueness, F3/single crossing and empirical meanings of C,D are
not supplied. Thus `complete_f2_import:false` and `lggr_deletion_eligible:false`
remain literal. This slice neither resumes the compiler/hardware programme nor
claims an Omega Engine performance advantage.

## PR #165 review and current-main integration

The [fresh review record](der_9126/evidence/pr165_review.json) covers the unchanged
F2 proofs, actual gated replay and required local gates. Main advanced to
`9262b75c23ce3fd12315f6fb8117e0bebab42ca9` with the U0 registration during the
review. The integration preserves both U0 and F2, and regenerates the combined
census (580 nodes, 10,048 theorems, 372 modules). Original proof, custody and
validation receipts remain historical records; the new review supplements them.
The real-valued specialization remains open. No next F2 slice is implemented.

## Subsequent real-host audit

The separately authorized [real-host compatibility audit](f2_real_host_audit/README.md)
now supplies scoped coordinate-equivalence proofs, a conditional adapter
specification and host assessment. It identifies no compatible constructed real
host under the current policy. The original proofs and receipts above remain
unchanged, and `complete_f2_import` remains false.

## LGGR correspondence at the original merge

[The source-to-remote reconciliation](f2_reconciliation/README.md) records
receipt verification and the enabled Rust/Lean replay at e544387c. It links
the archived source to DER-9125 and DER-9126 and pins the alternative work
that used the same identifiers. The real-host and original-helper gaps
described there are dated to that replay.

## Original helper compatibility

[The source helper port](f2_activation_helper.md) binds the original two-case fixture and scalar binary64 tolerance behavior to an unconditional Rust/Lean software-model comparison. It reuses ActivationScore and does not change the theorem statements or close the real-valued specialization gap.
