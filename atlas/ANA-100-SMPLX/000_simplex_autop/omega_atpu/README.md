# omega_atpu — ATPU v0

AuthorityEffect: None. Engines propose; the host checker admits or refuses.

The software ATPU: a small instruction set (`AtpuOp`, after NF draft §16.13)
for exact boundary algebra, run against a proposing engine (CPU or CUDA). Every
result carries a certificate that the host verifies by comparison only.

| Op | Result | Certificate the host checks |
|---|---|---|
| `RankModP` | rank of `A mod p` | `X·A·Y = I_r` (lower bound) and `n−r` kernel vectors, unit on the free columns (upper bound) |
| `RankQ` | rank over Q | one mod-p certificate attaining `n − nullity`, plus an integer kernel with `A·v = 0` over Z; `Unresolved` if every supplied prime divides the top invariant factor; the residual keeps the kernel and every mod-p certificate, all host-checked |
| `BettiModP` / `BettiQ` | Betti numbers; `BettiQ` also lists primes where `rank(∂_k mod p) < rank_Q(∂_k)` (p-torsion in `H_{k−1}(Z)`) | the per-degree rank certificates |
| `Persistence` | GF(2) persistence pairs and essential classes | `R = D·V`, `V` upper unitriangular, distinct lows |
| `CheckBoundarySquaredZero` | `∂_{k−1}∂_k = 0` over Z | exact product |

Outcomes are typed: `Certified`, `Unresolved`, or `Stopped` with one of
`Refused`, `BudgetExhausted` or `CertificateRejected`. Each run has a
deterministic SHA-256 receipt over the op and the outcome (schema
`omega_atpu.receipt.v1`). The receipt's `verification` field says what was
established: `AnswerCertified` (a `Certified` answer), `ResidualChecked` (an
`Unresolved` residual whose bounds are proved by checked certificates) or
`NoAcceptedEvidence` (a stop). There are no floats.

## Run here (CPU)

```bash
cd omega_engine/crates_rs
cargo test -p omega_atpu                     # fixtures, tamper tests, omega_homology oracle agreement
cargo run --release -p omega_atpu --bin atpu_bench -- --vertices 120 --permille 300 --seed 1
```

## Replay verification

`omega_atpu::verify(op, run, budget)` decides whether a saved `(op, run)` pair is
evidence for what its receipt says. It uses nothing but the pair: no proposing
engine is needed or trusted. It checks the schema, recomputes both digests,
recomputes `outcome_kind` and `verification` from the outcome (those fields are
outside the digests), rebuilds the proposition from the op, and re-checks every
certificate against it, including the requested modulus. Every derived number
must follow from the checked certificates: ranks, Betti numbers, the complete
torsion list (`BettiQ` keeps one prime check per degree and prime; each torsion
witness points at its check by index), and the persistence pairs. Before any
certificate is checked, the verifier applies the VM's own request admission
(`admit_op`: prime moduli, a non-empty prime list with no repeats, shapes, the
cell bound), so a redigested residual over an empty prime list is
`InputRefused(NoPrimes)`, and it admits the pair's total evidence size against
`max_evidence_entries`. Its check workspace, rebuilt boundaries and supplied
kernel bits are admitted against the same budget fields as the VM. `CheckBoundarySquaredZero` has no certificate, so its product
is recomputed. A `Stopped` outcome is checked for consistent labelling only.
The verifier's own budget exhaustion is `VerifyError::BudgetExhausted`, never a
rejection.

```bash
echo '{"BettiQ":{"facets":[[0,1,2],[0,2,3],[0,1,3],[1,2,3]],"primes":[2147483647,2]}}' > op.json
cargo run -q -p omega_atpu --bin atpu_run -- op.json > pair.json        # add --features cuda --backend cuda on a GPU
cargo run -q -p omega_atpu --bin atpu_verify -- pair.json               # {"verified":"AnswerCertified"}, exit 0
```

| `atpu_verify` exit | meaning |
|---|---|
| 0 | `AnswerCertified`: the answer is proved |
| 4 | `ResidualChecked`: consistent, bounds proved, no answer |
| 5 | `NoAcceptedEvidence`: a consistent stop, nothing proved |
| 1 | rejected |
| 3 | the verifier's own budget ran out |
| 2 | bad input, including a file over `--max-input-bytes` (default 256 MiB, checked before reading) |

So only a proved answer exits 0. The receipt's `engine` and `crate_version` are
provenance labels and are not checked.

## Run on a GPU host (H200 or any CUDA device)

**The CUDA path is experimental.** It is compile-checked only and has not run on
hardware yet. Until the `atpu_cuda` tests pass on a device, treat GPU numbers as
unmeasured. Its certificates are host-checked like any engine's.

The `cuda` feature uses `cudarc` with dynamic loading, so the build needs no
CUDA toolkit; at run time it needs the NVIDIA driver (`libcuda`) and NVRTC
(`libnvrtc`, part of the CUDA toolkit or the `nvidia-cuda-nvrtc` wheel).

```bash
cd omega_engine/crates_rs
nvidia-smi                                   # record the device and driver
cargo test -p omega_atpu --features cuda --test atpu_cuda -- --ignored
for n in 60 120 200; do
  cargo run --release -p omega_atpu --features cuda --bin atpu_bench -- \
    --backend cuda --vertices $n --permille 300 --seed 1 > bench_cuda_$n.json
  cargo run --release -p omega_atpu --bin atpu_bench -- \
    --backend cpu  --vertices $n --permille 300 --seed 1 > bench_cpu_$n.json
done
```

The bench admits fixture generation and every boundary against its budget
(`--max-dense-entries`, default 4e9; `--max-cells`, default 5e6) before
allocating. A degree that does not fit is recorded as `BudgetExhausted`; at
300 vertices `∂₂` is 13,398 × 118,759 and needs 15,874,339,567 entries, so it
stops there instead of allocating about 12.7 GB.

Acceptance on the GPU host: all three `atpu_cuda` tests pass (the device's
certificates pass the host check and the pivot columns equal the CPU's), and
every bench record has `"all_checked": true`. The bench prints integer
nanoseconds for the engine and for the host check separately.

## Limits of v0, stated

- Dense elimination on `[A | I_m]` plus a worst-case kernel certificate: `rows × (cols + rows) + cols²` entries, admitted against `AtpuBudget::max_dense_entries` before anything allocates. Boundary matrices, the rational kernel and persistence `(R, V)` are admitted the same way.
- The exact rational kernel meters the bits of every numerator and denominator it *retains* against `AtpuBudget::max_rational_bits` (default 2³³ bits, 1 GiB) and stops with `BudgetExhausted(rational_bits)`.
- Retained certificates are summed across the whole op (every degree, every prime) against `AtpuBudget::max_evidence_entries` (default 2·10⁸), so a `BettiQ` over many degrees and primes stops with `BudgetExhausted(evidence_entries)` instead of growing without bound. It is a retained-value limit, not a process-memory limit: unmetered transients (a row copy, one product, one lcm) keep peak rational bits below 3× the limit, and per-object overhead is bounded by the entry budget. No peak-memory measurement backs this; it is the argument in `rational.rs`.
- Facet and simplex lengths are admitted (at most `MAX_FACET_VERTICES` = 20) from the input length before anything is copied or sorted, and a facet list longer than `max_cells` is refused before it is read.
- Receipt fields `engine`, `outcome_kind` and `verification` are not inside a digest. A digest the holder can recompute would not stop tampering anyway; `outcome_kind` and `verification` are functions of the outcome, so the planned replay verifier recomputes them from the outcome and compares.
- Every certificate is checked against the request: a valid certificate for another modulus is `CertificateRejected(ModulusMismatch)`.
- The CUDA path does one host round trip per column (the pivot index). It is a correctness baseline, not a tuned kernel.
- Certificates are dense (`(n − r) × n` kernel), so they grow quadratically; the host check is sparse in `A`.
- No tensor-core path yet. An INT8/INT32 path would need the exactness bound `k·((p−1)/2)² < 2³¹` and an overflow fixture.
- Persistence runs on the CPU only.

## Hardware checker (`hdl/`)

`hdl/` holds a Verilog twin of `check_rank_certificate_for` for small cases (m, n ≤ 16, p < 2¹⁶), with an iCEBreaker (iCE40UP5K) build. `atpu_hdl_vectors` writes its reference frames from this crate's own checker. In simulation, all 1080 verdicts equal Rust's, and `cargo test --test atpu_hdl_vectors_pin` fails if the committed vectors drift. Nothing has run on a physical board yet. See `hdl/README.md`.
