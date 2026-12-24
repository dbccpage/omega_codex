# Authority Status

This repository is a prototype demonstration, not a production authority system.

## What is implemented

- finite GF(2) carrier representation
- exact GF(2) terminalization
- `Exact`, `ClosedResidual`, `OpenObstruction`, and `RepresentationInvalid` terminals
- deterministic `carrier_hash`
- deterministic `replay_hash`
- JSONL ledger emission
- ledger replay verification
- basic Q¹ / l¹ dashboard metrics
- toy graph-to-complex adapters
- exact-algebra verifier seed

## What is not yet fully enforced

The full Omega authority stack is not yet enforced.

Missing or incomplete:

- strict packet schema
- strict replay policy object
- verifier identity registry
- terminalizer policy registry
- certificate manifest with schema validation
- no-silent-mutation transport checks
- full certificate path discipline
- signed or immutable certificate artifacts
- complete refusal taxonomy
- production audit trail

## Correct interpretation

The current project demonstrates a finite algebraic terminalizer and replayable ledger prototype.

It should not be described as a complete certified authority runtime.

## Safe claim

This repository shows that a declared finite GF(2) parity/coherence carrier can be terminalized into:

- `Exact`
- `ClosedResidual`
- `OpenObstruction`
- `RepresentationInvalid`

with deterministic replay hashes.

## Unsafe claim

Do not claim that this repository implements the full Omega authority stack or production-grade certification.

## Next authority hardening step

The next strict step is:

```text
CertificateV1
PacketV1
ReplayPolicyV1
VerifierIdentityV1
TerminalizerPolicyV1
CertificateManifestV1
```

Only after those exist should this be called a strict authority runtime.
