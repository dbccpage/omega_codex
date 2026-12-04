**Revision**: `a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4` (packet snapshot)  
**Exact source span**: `dag/derivations/owe_05_occurrence_license/warrant_to_quantum.md` lines 3–13 (canonical card for OWE-05)  
**Participants**: Liv and Tom (the two grip-holders in the packet’s framing); in the grip exercise, “you” (the grip-holder making the choice), “your partner” (who can pull the selected strand), “a motor” (attached to the same strand), and “the person at the other grip” (who can be asked “Which choice, if any, did you feel you were answering?”).  
**Permitted observations/operations** (from OWE-05 packet and grip exercise):
- Each grip’s local record: pressure / no-pressure on the selected strand, quiet / raised on the bypass
- Selective disconnection of the partner’s path only (motor left able to load the strand)
- Motor-only control: verify pressure reaches the grip when the motor actuates
- Choice reversal (repeat the trial with the opposite choice)
- Add a disjoint partner pair whose behavior is invisible at the first grip
- Pool the two separate accounts *after* each grip-holder has recorded their own account
- Ask the other grip-holder: “Which choice, if any, did you feel you were answering?” (they may correct the question or pass)
**Question**: For a selected stroke felt at a grip, which of three rival histories produced it?  
1. The partner answered *this* choice.  
2. A motor loaded the same strand.  
3. The partner answered the *previous* choice.  
Return the pair of accounts, the observation that distinguishes two rival histories, and the terms still needed to identify the responding party and the whole carrier.

---

### Worked positive case (partner answered *this* choice)

**Setup** (live encounter, from grip exercise):  
- You make choice *C* (e.g., “press tab A”).  
- Your partner, feeling the same encounter, pulls the selected strand in response to *C*.  
- The motor on that strand is present but idle.  
- Bypass contact stays quiet.  
- Your grip records: **pressure on selected strand, quiet bypass**.  
- Partner’s grip (other side) records: **pressure on selected strand, quiet bypass**.

**Selective disconnection** (partner path cut, motor left connected):  
- You repeat choice *C*.  
- Partner cannot pull (path cut).  
- Motor does not actuate (no command).  
- Your grip now records: **no pressure, quiet bypass**.  
- Motor-only control: you command the motor directly → **pressure returns, bypass quiet**.  
This shows the motor *can* load the strand, but did not do so in the live trial.

**Choice reversal** (repeat with opposite choice *¬C*):  
- Partner’s pull follows *¬C* (pressure on the newly selected strand).  
- Previous-choice hypothesis would predict pressure on the *old* strand; it does not occur.

**Disjoint partner pair** (added, invisible at first grip):  
- A second pair (Liv₂, Tom₂) performs the same protocol on a separate carrier.  
- First grip’s records unchanged—confirming the first carrier’s account is self-contained.

**Pooling accounts**:  
- Your account: “Pressure appeared exactly when I made choice *C*; it vanished when my partner was disconnected; the motor-only control worked; reversal tracked the new choice.”  
- Partner’s account (other grip): “I felt I was answering *your* choice *C*; when you reversed, I answered the new choice.”  
- **Distinguishing observation**: *Pressure vanishes on selective disconnection of the partner’s path, but the motor-only control confirms the strand is still loadable.* This rules out (2) motor-loaded-strand (motor would have kept pressure) and (3) previous-choice (reversal would not track).

**Terms still needed to identify the responding party and whole carrier** (from `partner_orbit_coverage.md` and packet):  
- A rule on the original presentation that *supplies the interpreted carrier, binding, and coverage* (OWE-05 remains open for this).  
- The semantic license to supply the occurrence (packet: “The semantic license to supply the occurrence remains open”).  
- The term `pg_r_gap_diamond_to_root_terms` (marked `OPEN_PROOF_OBLIGATION`; no discharging node exists).

---

### Closest case that breaks the inference (motor on the selected strand)

**Source**: `bypass_contact_verification.json` counterexample 2:  
> “A responsive motor on the selected strand leaves the real bypass quiet. Both people can move and the local record matches genuine.”

**Setup** (replay/history 2):  
- You make choice *C*.  
- Partner does *not* pull (or is absent/replay).  
- Motor on the selected strand actuates (e.g., triggered by a common cue or a recorded program).  
- Bypass stays quiet.  
- Your grip records: **pressure on selected strand, quiet bypass** — *identical to the live partner case*.

**Selective disconnection** (partner path cut, motor left connected):  
- You repeat choice *C*.  
- Motor actuates again (independent of partner).  
- Your grip records: **pressure, quiet bypass** — *pressure does not vanish*.  
- Motor-only control: pressure still present (motor is the source).

**Choice reversal**:  
- If the motor is cued by *your* choice, it tracks *C* → mimics partner-answered-this-choice.  
- If the motor runs a fixed program, it may not track reversal → but then the partner *also* would not track reversal if they were replaying a previous choice.

**Why this breaks the inference**:  
Without the *motor-only control* (which the grip exercise explicitly requires), the two histories—partner-pulled vs. motor-pulled—produce **exactly the same local grip record** (pressure + quiet bypass) in both the live and the selectively-disconnected conditions. The motor-only control is the *only* operation that separates them: it verifies whether the strand can still be loaded when the partner is disconnected. If that control is omitted or fails (“If this control fails, silence after disconnection can mean either source was cut off”), the distinction collapses.

**Participant’s own words** (grip exercise):  
> “In the first row the pressure goes away. In the second it stays. With the partner disconnected, run a motor-only control and check that pressure reaches the grip. If this control fails, silence after disconnection can mean either source was cut off. A switch label alone cannot distinguish the two cases.”

---

### Proof / replay / counterexample / unresolved term for a second reader to inspect

| Item | Location | What to inspect |
|------|----------|-----------------|
| **Packet OWE-05 (canonical card)** | `dag/derivations/owe_05_occurrence_license/warrant_to_quantum.md` lines 3–13 | Statement, holds-on terms, counterexamples, negative witnesses, missing-evidence warning |
| **Negative witness: countermodel** | Same file, line 11 | “Two equal acceptance laws remain equal after any common law-only encoding. The separately prepared plus and minus states can be distinguished perfectly by the plus effect.” |
| **Negative witness: obstructs** | Same file, line 12 | “A distinction discarded by the acceptance report cannot reappear in a fixed downstream readout without an additional preparation input.” |
| **U1 bypass replay & route terms** | `fm/lean/U1/README.md` lines 1–69; `fm/lean/U1/bypass_contact_verification.json` lines 1–90 | Registered counts (13,128 rows satisfy wiring, 16 accepted), eight queries, nine controls, counterexamples including motor-on-strand and replay-of-previous-correction |
| **Partner-orbit coverage (Grade 5, rank 19)** | `dag/derivations/owe_05_occurrence_license/partner_orbit_coverage.md` lines 1–19 | Statement, holds-on terms, discharges/extends, counterexamples (two-cycle control, four-occupant carrier missed occupant), Lean declarations with axioms (`propext`, `Quot.sound`) |
| **Grip exercise (level 6)** | `education/000_u0_eschaton/levels/06_whose_stroke_reached_me.md` lines 1–32 | Physical protocol, prediction task, selective disconnection, motor-only control, reversal, disjoint pair, pooling accounts, asking the other grip-holder |
| **Unresolved term** | Packet OWE-05, `included_term_definitions.pg_r_gap_diamond_to_root_terms` | `status_detail: "OPEN_PROOF_OBLIGATION"` — no formal proof or discharging node exists |

**Evidence still needed** (per packet’s `missing_evidence_warnings`):  
> “OWE-05 (PG-R-GAP-DIAMOND-TO-ROOT): remains OPEN_PROOF_OBLIGATION on terms ['pg_r_gap_diamond_to_root_terms']; no formal proof or discharging node exists.”

The *worked positive case* above is reproducible by any second reader who runs the grip protocol with a live partner, performs the selective disconnection + motor-only control, reverses the choice, adds a disjoint pair, pools separate accounts, and asks the other grip-holder. The *breaking case* is the motor-on-strand counterexample already recorded in `bypass_contact_verification.json`; it shows that without the motor-only control the local grip record is identical, so the inference “partner answered this choice” is not warranted from the grip record alone. The terms `pg_r_gap_diamond_to_root_terms` and the “rule on the original presentation that supplies the interpreted carrier, binding, and coverage” remain open — no further deduction can close them without new evidence.