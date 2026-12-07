# SMPLX_005: Simplex Repo -- Non-Authoritative Teaching Fixture & Toy Model

**Author:** Jeremy H. Carroll & Anomalon Team
**Date:** May 2026
**Version:** v0.1-TOY (Teaching Fixture / Non-Authoritative Mock)
**AuthorityEffect:** `None` (mints no standing; does NOT implement PR #1915 or production lander security)

---

> [!WARNING]
> **THIS IS A NON-AUTHORITATIVE TEACHING FIXTURE.**
> This document and its accompanying Python script (`smplrepo.py`) do **NOT** implement production lander security, cryptographic authorization, git CAS mechanics, anti-ABA double collection, or mathematical quotient calculations. All operational lander logic lives strictly in the Rust lander engine (`crates/anomalon_core` / `omega_contracts`).

---

## 1. Scope & Purpose

`SMPLX-005` is an educational toy model designed exclusively for generating elementary UI test scenarios and demonstrating basic boolean flag routing.

### What This Toy Model Does NOT Do

1. **No Cryptographic Verification**: Does not verify RSA/ECDSA/Ed25519 signatures over `sealed_sha ‖ base_sha ‖ delta ‖ policy`.
2. **No Lease Validation**: Does not verify lease ownership, epoch freshness, or write-set scope.
3. **No Cochain Topology**: Does not compute $d_0$, $d_1$, matrix SNF, or quotient spaces $Q^1 = C^1 / \operatorname{im}(d_0)$.
4. **No Git Protocol**: Does not interact with Git remotes, construct candidates, perform CAS pushes, or reconcile unknown push outcomes.
5. **No Production Standing**: `FIXTURE_ZERO_FLAGS` indicates merely that four local mock flags were false. It does **not** signify an authorized landing.

---

## 2. Real Lander Architectural Requirements (PR #1915)

Production branch landing requires the Rust lander specified in PR #1915 (Epic 008):

- **Double-Collected Cut**: Multi-source initial and final observations with mandatory anti-ABA revision enforcement.
- **Bound Signatures**: Cryptographic signatures signed over `sealed_sha ‖ base_sha ‖ tree_delta_digest ‖ policy_digest`.
- **Persistent Lease Fences**: File-backed lease registry enforcing epoch monotonicity and pathspec write-set isolation.
- **Remote Reconciliation**: Fetching remote `main` on unknown push outcomes (`PUSH_OUTCOME_UNKNOWN`) to distinguish landed vs. unlanded states.
- **Fault-Injection Conformance**: Verification against the 53-case fault-injection test corpus on disposable Git repositories.
