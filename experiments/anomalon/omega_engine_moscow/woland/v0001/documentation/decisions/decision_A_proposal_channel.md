# Decision A — Proposal-channel as fifth layer, internal channels fenced

**AuthorityEffect:** None. **authorized_by:** None.
**Decided:** 2026-12-11, by Jeremy: "(a) with (c)'s fence built in."
**Status:** ADOPTED as architecture term; settling fixture extended and run
(see below).

## The decision

The Decision 1 stack gains a fifth layer:

5. **Channel is a provenance-only layer under persona.** A binding records
   (seat, persona, channel). Channels: `prompt`, `glyph`, `operad_tree`
   (executable now); `logit`, `attention` (internal channels, registered
   but **unexecuted**). Swapping channel moves the provenance digest, never
   the evidence digest. Host checking obligation is channel-independent
   (PFP paper 017, Theorem 1: channels change candidates, never host
   obligation).

## The fence (from option c)

- Internal channels (`logit`, `attention`) are marked `unexecuted` in the
  channel registry until a replayable trial exists. Historical trials
  C001–C020 are retained assertions, replay unavailable (PFP-032, losing
  as evidence); they do not discharge this.
- Binding a seat to an unexecuted channel **refuses in a checked bout**.
  It may be recorded in a proposal-only bout, labelled as such, with no
  checked receipt issued.

## Rejected readings

- Channel folded into persona profile — rejected; conflates stance with
  medium, and 017's invariance is stated per-channel.
- Channels excluded from the definition until executed — rejected as a
  whole, adopted as the fence above; the schema admits internal channels
  without claiming their evidence.

## Settling evidence — run 2026-12-11

`../bout_fixture/bout_fixture.py` extended: channel registry, per-seat
channel in binding/provenance, channel-swap variant (prompt → glyph on
Construct: evidence digest stable, provenance moved), unexecuted-channel
refusal (`CHANNEL_UNEXECUTED`) in a checked bout, unknown-channel refusal.
Exit 0, ALL CHECKS PASSED. Evidence digest unchanged from Decision 1 run
(`d4c54aee…`) — channel, like persona and wing, touches provenance only.

## Sources

- `atlas/papers/008_proposal_fidelity_protocol/pfp/017_pfp_proposal_channels_and_internal_interventions`
  (§1–2 Thm 1; §6–7 + ledger, replay unavailable)
- candidate register PFP-030, PFP-032
- `../pfp_atlas_mining/open_decisions_delta.md` decision A
- `decision_01_seat_topology.md` (layers 1–4)
