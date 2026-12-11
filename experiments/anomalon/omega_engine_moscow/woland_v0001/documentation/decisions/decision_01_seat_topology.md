# Decision 1 — Seat topology composition: layered ownership

**AuthorityEffect:** None. **authorized_by:** None.
**Decided:** 2026-12-11, by Jeremy, in the Woland Retinue swarm definition effort.
**Status:** ADOPTED as architecture term. Settling evidence RUN 2026-12-11:
`../bout_fixture/bout_fixture.py` (vendored unmodified `seats.py` +
roster binding + stage walk), exit 0, ALL CHECKS PASSED.
Evidence digest `d4c54aee…`, provenance digest `7428eb91…`.

## The decision

The four candidate topologies are four layers, each owning one property:

1. **Blindness is owned by the five-seat protocol.** Seats: Construct,
   Discriminate, Check, Critique, Integrate. Construct and Discriminate stay
   isolated until both outcomes are recorded and sealed; Integrate receives no
   proposal raw text before the seal. Host-enforced (roadmap v018). No roster
   entry or persona profile may weaken blindness.
2. **Ordering is owned by the 22-seat Teamwork roster as data.** The roster is
   the registry of who may be bound to a protocol seat, in declared order,
   with the v008 omission/substitution/reordering controls. It is not 22 live
   calls. A bout binds five protocol seats from the roster; unbound roster
   entries are inert. (v013 roster route already treats it this way.)
3. **Persona is a removable strategy profile bound to a seat for one bout.**
   Woland, Koroviev, Begemot, Azazello, Margarita, Master are interchangeable
   stances (SwarmSpecializationV1, ANOM-049), never principals. A persona
   shapes prompts/strategy, carries no authority, and swapping it changes only
   provenance fields of the receipt, never its evidentiary content.
4. **AgentSlice wings are deployment grouping only** — which process/host a
   bound seat runs in. No semantic force.

## Rejected readings

- 22 Teamwork seats as the executable topology (blindness as a constraint
  inside a larger scheduler) — rejected; would complicate RQ-WOL-04.
- Five seats only, roster/personae as documentation — rejected;
  SwarmSpecializationV1 keeps its home as the persona layer.

## Settling evidence — run 2026-12-11

`../bout_fixture/bout_fixture.py` composes the vendored unmodified
`seats.py` FiveSeatRun with roster binding and the seven-stage walk.
Exit 0, ALL CHECKS PASSED:

- One bout: Construct=koroviev, Discriminate=begemot, Check=margarita,
  Critique=azazello, Integrate=woland; 17 roster entries unbound and inert;
  stages walked Intake → Close in order; receipt sealed.
- Persona swap (koroviev → master): evidence digest unchanged
  (`d4c54aee…`), provenance digest moved.
- Wing change: evidence unchanged, provenance moved.
- Binding refusals: duplicate, inactive label (`berlioz`), unknown name,
  partial binding.
- Blindness refusals: post-seal seat before seal (`SEAT_BEFORE_SEAL`),
  seal before both outcomes (`SEAL_BEFORE_BOTH_OUTCOMES`).

Note: the 22 roster entries are themselves persona names (v008 contract),
so the roster layer is an ordered persona registry; binding selects five.
This fixture seeds WS-03 (stage names walked, not yet a Lean theorem) and
v018 (blind handoff). It does not run live model calls; proposal texts are
fixture strings.

## Sources

- `experiments/anomalon/omega_engine_moscow/woland_retinue_v01_outline.md`
  (Seats; "22-seat retinue … not 22 live calls: v008")
- docs/08 §2.3 (7-act retinue); docs/01 §6 (AgentSlice wings)
- phase2 RQ-WOL-01/03
- candidate register ANOM-049 (SwarmSpecializationV1)
- `open_decisions.md` decision 1 (this file settles it)
