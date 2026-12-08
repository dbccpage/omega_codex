# 06 · What the model supplies (`ANA-004-WDP` Stop Boundary vs. Downstream `ANA-005+` Supplies)

<!-- markdownlint-configure-file { "MD013": false } -->

**Reconstruction Stop Boundary (`ANA-004-WDP`):** The canonical Anomalon Cosmos reconstruction runs from `<>` (`00_who_is_in_scope.md`) through `D`/`Z`, 3-point failure, `U0` (`01`), `U1` (`02`), separate `S(n)` and `MSS-N` (`01`), `ANA-003-GEN` (`02`–`03`), and **stops at [`ANA-004-WDP`](../../../atlas/papers/000_anomalon_cosmos/ANA-004-WDP/CONTENTS.md)** (`03`–`05`). The two finite exercises below — Hamiltonian phase-space motion and Regge tetrahedron dihedral deficits — live downstream in the **`ANA-005+` parking lot**. They are included here solely to demonstrate the WDP stop boundary: even after WDP closes its finite cochain, sheaf, authorization, and replay pipeline, any physical or continuum model still requires newly supplied external `Terms` that neither `<>` nor WDP generates.

---

Put a dot at $(q,p)=(1,0)$ on squared paper. Both trials use the same axes and the same Hamiltonian rule for converting derivatives to motion. In the first trial use the free particle. In the second use a spring. Predict which trial leaves the dot at rest. Then build a separate picture of a shared edge with four tetrahedra around it. What does a fifth identical tetrahedron change?

## Transition 6 (Boundary Control): From `ANA-004-WDP` to Downstream Supplied Models (`ANA-005+`)

| Transition Field | Specification |
| --- | --- |
| **Old report** | (1) Canonical phase-space point $(q, p) = (1, 0)$ and symplectic form $dq \wedge dp$ alone; (2) unit edge lengths of one regular tetrahedron alone; or (3) a completed `ANA-004-WDP` finite cochain / replay receipt (`AuthorityEffect::None`). |
| **Failed demand** | Derive instantaneous phase-space velocity $(\dot q, \dot p)$, Regge edge curvature deficit $\delta$, or a calibrated continuum curvature limit from the canonical form, tetrahedron edge lengths, or WDP alone. |
| **Counterexample exposing failure** | (1) At the identical point $(1, 0)$ with the same $dq \wedge dp$, free-particle $H = p^2/2$ gives velocity $(0, 0)$ while harmonic-spring $H = (p^2 + q^2)/2$ gives $(0, -1)$; (2) identical unit regular tetrahedra give edge deficits $2\pi - 4\theta$ vs $2\pi - 5\theta$ ($\theta = \arccos(1/3)$) depending on whether 4 or 5 tetrahedra share the edge. |
| **Proposed change (`Terms`)** | Require explicit downstream model `Terms` outside WDP: for mechanics, phase space $\mathbb{R}^2$, symplectic form $dq \wedge dp$, convention $\iota_{X_H}(dq \wedge dp) = dH$, and a chosen Hamiltonian $H$; for Regge geometry, Euclidean simplex lengths, cyclic face gluing of $m$ sectors, and (for continuum limits) a refinement family, transverse area $A_h > 0$, and independently specified curvature reading. |
| **Argument that the change works** | Once those downstream `Terms` are supplied externally, $\iota_{X_H}(dq \wedge dp) = dH$ yields $(\dot q, \dot p) = (H_p, -H_q)$ separating $(0,0)$ from $(0,-1)$, and cyclic Euclidean tetrahedron gluing fixes $\cos\theta = 1/3$ so the 4-sector and 5-sector deficits differ by $\theta > 0$ (`check_slices.py`). Meanwhile, the calibration/convergence limit $\delta_h / A_h$ remains an explicitly open downstream obligation (`ANA-005+`). |

## Claim Card (Downstream `ANA-005+` Supply Boundary)

**Statement.** The same canonical phase space can carry different instantaneous motions. The same lengths on a single regular tetrahedron can occur in edge neighborhoods with different angle deficits. Neither a physical Hamiltonian nor a simplicial curvature limit is derived from `<>` or from `ANA-004-WDP`.

**Holds on.** In the first comparison the phase space is $\mathbb R^2$ with canonical form $dq\wedge dp$ and the convention $\iota_{X_H}(dq\wedge dp)=dH$. In the second, glue $m$ unit regular tetrahedra cyclically along faces containing the common edge, using the Euclidean metric on each tetrahedron and the deficit $2\pi$ minus the sum of interior dihedral angles around the edge. Both constructions lie outside the `ANA-000`..`ANA-004` WDP spine (`ANA-005+` parking lot).

**Extends.** [Chapter 05](05_what_survives_a_loop.md) completes the `ANA-004-WDP` loop, `Layer8Fda`, and replay chain. Here the added `Terms` are a Hamiltonian, or metric sectors and incidences, with explicit rules for reading each, illustrating why `ANA-004-WDP` stops without claiming physical constants or continuum dynamics. [Hamilton-Jacobi note](../../ana_001_to_hamilton_jacobi/ana_001_to_hamilton_jacobi.md) · [Regge model and return checks](../../../atlas/papers/006_quantum_mechanics_and_gravity/000_general_relativity/REGGE_WALK.md) · [WDP monograph](../../../atlas/papers/000_anomalon_cosmos/ANA-004-WDP/witnessed_difference_programme.md)

**Counterexamples.**

| Same supplied record | Additional term in the two trials | Different answer |
| --- | --- | --- |
| Canonical form and point $(1,0)$ | $H=p^2/2$ or $H=(p^2+q^2)/2$ | Velocity $(0,0)$ or $(0,-1)$ in the $(q,p)$ coordinates. |
| Unit lengths of one regular tetrahedron | Four or five incident tetrahedra | Deficits $2\pi-4\theta$ and $2\pi-5\theta$, where $\theta=\arccos(1/3)$. |

countermodel: Shared canonical point $(1, 0)$ under $dq \wedge dp$ gives velocity $(0, 0)$ for $H = p^2/2$ and $(0, -1)$ for $H = (p^2 + q^2)/2$; shared unit tetrahedron lengths give deficits differing by $\arccos(1/3) > 0$ for $m = 4$ vs $m = 5$.
obstructs: Deriving equations of motion from a phase space without $H$, deriving discrete curvature from single-simplex lengths without incidence gluing, or claiming physical/continuum laws from WDP alone.

**Proof and receipt.** Contraction of $dq\wedge dp$ with a vector $(a,b)$ gives $a\,dp-b\,dq$. Comparing coefficients with $dH$ yields $(\dot q,\dot p)=(H_p,-H_q)$. Substitution gives the two velocities. The conserved momentum in the free case follows from $H_q=0$ everywhere. In the spring case $H_q=q$, and $\dot p=-1$ at the shared point.

For the edge comparison, take the shared unit edge with endpoints $(\pm 1/2,0,0)$. The other two vertices of a unit regular tetrahedron lie in the perpendicular midplane and their radial vectors $u,v$ have squared lengths $3/4$. Their mutual distance is 1, so $u\cdot v=(3/4+3/4-1)/2=1/4$. The internal angle between the two faces through the edge is the angle between these radial vectors, of cosine $1/3$. For $m=4$ or $5$, introduce $m$ other vertices $w_0,\ldots,w_{m-1}$ and take one tetrahedron with outer pair $(w_k,w_{k+1\pmod m})$ per sector. Their faces containing the edge are identified at the common $w_k$. Each sector contributes $\theta$. The deficits differ by exactly $\theta>0$. These are derivations in the two stated models. [Exact checks of the derivatives at the shared point and of the dihedral cosine](check_slices.py)

To take the curvature comparison into a physical model, the parties would need to supply a family of refinements, a calibrated transverse area $A_h>0$, and an independently specified curvature reading at the location. One precise next obligation for a chosen family is to bound the difference between the normalized deficits $\delta_h/A_h$ and that reading by an error tending to zero. The two finite neighborhoods establish the need for incidence information in this deficit formula. They leave the calibration and convergence argument open.

---

## Unified Running Example `(x, y)` Trajectory Summary (`<>` -> `ANA-004-WDP` Stop)

Every stage of the canonical path carries **one transported pair `(x, y)`** (`R(x) = R(y)`, `A(x) != A(y)`):

| Stage (Chapter) | `x` vs. `y` | Shared Old Report `R(x) = R(y)` | Divergent Answer `A(x) != A(y)` | Repair / `Terms` Added | Status |
| --- | --- | --- | --- | --- | --- |
| **Pre-Genesis (`00`)** | `("<>", Bool, id)` vs `("<>", Unit, const false)` | `receive [0x3C, 0x3E] = some .mark` | `beginningBill` holds (`true`) vs fails (`false`) | `receiptScope = reportScope`, `UniqueFibers`, coverage (`bound_license_iff_coverage`) | Conditional derived (`OWE-05` `OPEN`) |
| **`D`/`Z`, `U0` (`01`)** | Sheet A (`x`) vs Sheet B (`y`) (and `liveWired` vs `servoWired`) | `joint 7 privateReview = false` | Next `Liv keeps`: `true` vs `false` | `DecisionMemory.retain` (`nextId`, `current`) | Derived (`0 Classical.choice`) |
| **`S(n)` (`01`)** | `{x, y}` under 1-bit `q` (`ReportBoundary`) | `q(x) = q(y) = 0` | `A(x) != A(y)` | 1 fresh glyph in 1-glyph `{a}` class, or length in word `{a}` (`cost 0`) | Derived (`TFQ-0514` spelling bridge `OPEN`) |
| **`U1` (`02`)** | `liveWired q` vs `servoWired q` | Same `original` grip (`servo_same_grip`) | `Answered`: `true` vs `false` | `BypassContact.flag` + `Terms q h` (`minimum_at_live`, cost `2` values) | Derived (grip-to-occasion binding `OPEN`) |
| **Genesis (`02`)** | `hist_x` (with datum) vs `hist_y` (without) | `report = "forgotten"` | `HasDatum`: `true` vs `false` | `Decision::Collision` -> separating `Fact` report -> `Decision::Decoder` | Executable Rust (`genesis_report_runtime`) |
| **WDP Cochain & Gluing (`03`–`04`)** | `x = [0, 0, 0]` vs `y = [1, 1, 1]` | Unanchored `edges = [0, 0, 0]`, closure `0` | `Task::ValueAtZero`: `0` (`true`) vs `1` (`false`) | `C^0` `anchor = f(0)`, `DER-52` / `presheaf` overlap check, `DualWitnessCertificate` on `C^1`+ | Executable Rust (`question_preserving_encoding`, `presheaf`, `engine_cochains`) |
| **WDP Authority & Replay (`05`)** | Anchored `x = [0, 0, 0]` vs re-wrapped collision | Zero defect (`Phi_1=0, Gamma_2=0`) or regenerated wrapper IDs/hashes | `RouteClosedResidual` (no token) vs `Decision::Collision` / `Refusal` | `Layer8Fda` non-promotion firewall + 7-layer `AuthorityPacket` + `genesis_report_runtime::verify` | Executable Rust (`coda::layer8_fda`, `authority_gap`, `genesis_report_runtime`) |

## Preserved / Weakened / Refuted / Open Ledger (`<>` -> `ANA-004-WDP`)

- **Preserved:** `receive_exact`, `oneOcc_iso_d2`, `ObsDescent` exactness (`obsQuotient_mk_eq_iff`, `descend_exists_iff`), `KeepEndorsement`/`DecisionMemory` (`retain_advance`), `BypassContact` (`minimum_at_live`, `quiet_sound`, `reading_iff`), `Ch01`–`Ch04` constructive bounds (`0 Classical.choice`), `DER-52` 3-window frustration, `d1 * d0 = 0` (`DualWitnessCertificate`), `Layer8Fda` firewall, and source-bound replay (`genesis_report_runtime::verify`, `AuthorityPacket::validate_layers`).
- **Weakened / Scoped:** `Licensed -> oneOcc` conditional on caller `Terms`; `SubsetSchedule` (`2^S - S`) bounded strictly to subset-naming family (`D13`); `glyphCount` declared accounting only; `presheaf::solve_observer_descent` scoped to finite function sheaves; `rInfinity_coarsest_congruence` scoped to finite-state `(obs, update)`.
- **Refuted:** Inferring `Ends` or `beginningBill` from `<>` (`inscription_underdetermines_floor`); quotienting non-transitive 3-point relations (`nearCm_blocks_label_quotient`); Postnikov `S(n)` (`postnikov_preserves_pi0_refutes_sn_tower`); `MSS-2 = S(2)` (`mss2_ne_s2_base`); `eliminate` as erasure; Heron convergence at `x = 1/10`; pairwise-only edit selection; unanchored `C^1` recovery of `ValueAtZero`; and self-certified authorization (`self_pass_cannot_authorize_invalid_content`, `Layer8Fda`).
- **Open:** `OWE-05` (external semantic license from `<>` to occurrence/reciprocal grips), `TFQ-0514` (`(2, 1)` item-to-glyph spelling bridge), folding/erasure contract (`Q1`), external `Layer8Fda` grant verifier (`EXTERNAL_GRANT_VERIFIER_UNAVAILABLE`), `GEN-WDP-O01..O05`, and all downstream `ANA-005+` physical/continuum bridges.

The full path starts with [who is in scope](00_who_is_in_scope.md). The [catalog](../source_catalog.yaml) records where to find the older terms and unresolved obligations for each step.
