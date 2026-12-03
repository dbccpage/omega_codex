PROVENANCE — `crates/mub` is a QUARANTINED Apache-derived port
==============================================================

**This crate is NOT native Omega work and carries NO Omega authority.** It is a
line-by-line Rust port of a third party's published artifact, kept only as a
**reproduction / comparison ("evidence") lane**. Do not cite it as a discovery,
do not represent it as clean-room Omega code, and do not build the Omega-native
reconstruction on top of it.

Source
------

* **Upstream:** "Invariant Systems" — *The exact fourth-vector feasibility wall of
  the canonical MUB triple in dimension six* (MUB(6) projector-polytope bundle).

* **License:** Apache-2.0 (code), CC BY 4.0 (docs). See `public-export/license`.
* **Archive:** Zenodo record `20682233` ("mub6-wall-artifacts-v1"); also tracked
  in-repo under
  `omega_engine/research/published/041_The Meron Sign Problem.../meron_solution/20682233/`
  and `outwire_library/invariant_systems/20682233/`.

What was ported (derivative work — Apache-2.0 §4 applies)
---------------------------------------------------------

| Rust file | Ported from (upstream Python) |
|---|---|
| `src/exact/interval.rs` | upstream `math/interval.py` † |
| `src/exact/real_algebraic_number.rs` | upstream `math/real_algebraic_number.py` † |
| `src/exact/algebraic_field.rs` | upstream `math/algebraic_field.py` † |
| `src/exact/cyclotomic.rs`, `src/wall/attainment.rs` | `public-export/python/mub6_d6_wall_attainment_exact.py` |
| `src/exact/f4.rs`, `src/wall/certificate.rs`, `src/bin/verify_global_certificate.rs` | `public-export/verify_global_certificate.py` |

† The upstream `math/` modules were part of an earlier Invariant Systems export
and are **not** vendored in this `public-export/`, which is now byte-aligned to the
published Zenodo v1.1 bundle (record `20682233`). They remain in the upstream
source archive; the Rust ports above keep their Apache-2.0 headers.

Every derived file retains the upstream `SPDX-License-Identifier: Apache-2.0` /
`Copyright (c) 2026 Invariant Systems` header and an Apache-2.0 §4(b) "ported to
Rust / modified" notice. **Do not remove those headers.**

Boundary (what this lane is and is not)
---------------------------------------

* **Is:** an exact reproduction lane — it reproduces/verifies the upstream's pinned
  result (lower bound `f(v*) = W`, upper bound `max f ≤ W` over the upstream's stored
  certificate `Q`). The real verification reads the upstream's serialized `Q` / PSD
  witness; that data is the upstream's, not ours.

* **Is NOT:** a new theorem, a discovery, native Omega code, or Omega authority.
  Matching the upstream's decimals proves reproduction, not discovery.

Shareable d=10 extension lane
-----------------------------

The `mub_d10_wall/` subtree is intentionally kept with this quarantined bundle
because it extends the same public artifact line and should be shareable back to
Noah/Invariant Systems without pulling in Omega-native IP.

Baseline source:

* Zenodo record `20682233`, DOI `10.5281/zenodo.20682233`, version `v1.1`.
* Published receipt:
  `public-export/evidence/d10-wall-closed-form-hunt-2026-06-11.json`.

* Baseline status: 60-digit d=10 critical-value/closed-form-hunt evidence,
  `closed_form_found = false`, not a MUB(10) theorem.

Local extension:

* `mub_d10_wall/d10_phase_a.py` raises the executable precision/PSLQ attack
  from the published 60-dps receipt to a 400-dps default script and a wider
  degree/radical menu; `mub_d10_wall/evidence/d10_phase_a_460_20260620.json`
  is the committed 460-dps replay receipt.

* `mub_d10_wall/d10_full_clifford_census.py`,
  `mub_d10_wall/d10_census_verify.py`, and
  `mub_d10_wall/d10_symmetry_characterize.py` correct the earlier
  trivial-stabilizer mechanism: the full `Cl(2) x Cl(5)` census has zero
  nontrivial unitary fixers and one antiunitary Clifford involution, giving a
  `Z/2` real-structure reduction.

* `src/d10_extension.rs` binds the baseline receipt, the 460-dps replay
  receipt, and these extension scripts through manifest hashes and
  claim-boundary tests.

Boundary: this is improved evidence and a better next route for the closed-form
problem. It is not an independent rediscovery of the Zenodo bundle, not a
certified global d=10 wall maximum, not a proof that no closed form exists, and
not a MUB(10) existence or nonexistence theorem.

The Omega-native reconstruction is separate
-------------------------------------------

The from-primitives Omega/GTLA reconstruction (carrier → δ → ZeroRel →
C0/C1/C2 → Q1 → Φ1/Γ2 → observer → witnesses → lift → terminalizer, built on the
`omega_*` primitive crates plus the `PrimitiveAxiomatics` and `MUB` Lean targets) lives **outside this quarantine**,
in `crates/omega_mub` (relocated there 2026-06-19) and
`lean4/012_mutually_unbiased_bases/`. It does **not** consume the upstream's serialized `Q` / witness as
authority. See `omega_engine/research/published/012_mutually_unbiased_bases/mub_n_gtoc_architecture.md` for the certification
architecture and `omega_engine/research/published/012_mutually_unbiased_bases/mub6_frontier_status_and_next_steps.md`
for the current implementation boundary and status.

**Pragmatic dependency boundary (operator ruling 2026-06-19, current state).**
The default `omega_mub` build uses its own native exact cyclotomic arithmetic and
does not depend on this crate. The optional `apache-compare` feature enables this
crate only as a verification/comparison surface (`mub::apache_verifier` and
`mub::artifact_manifest`); `global_atlas` and `local_transport` also read declared
public-export evidence paths at runtime. These diagnostic comparisons do not
consume the upstream serialized witness as authority and do not mint authority.
