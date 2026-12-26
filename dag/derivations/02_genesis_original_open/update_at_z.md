# Commuting update at the off-image state

AuthorityEffect: None.

- Status: **open**
- Derived: no
- Review: `experiments/0_u0_u1_genesis_results/0_jeremys_insanity/genesis_original/04_review_read_and_update.md`

The chain matches the section on the old image and the `none` retract off that image. Two transitions can agree on `S(u(a)) = u(T(a))` and send `z` to `z` or to `u(x)`.

Task: choose the withdrawal at `z`. Comparison class: transitions that commute on the old image. Cost measure: one supplied rule for `S(z)`, plus the permission to use it. The retraction does not provide that rule.

- **Boundary & Open Status Note:** Kept **OPEN** (`Status: **open**`, `Derived: no`). Relates to `Unpointed`-to-`U1` retract conservativity ([DER-16](../01_pregenesis/der_16_wdp_ch03_constitutional_initiality_and_retract.md), [DER-17](../01_pregenesis/der_17_wdp_ch04_no_outside_and_diagonal_tower.md)) and remains distinct from M1's conditional `OWE-05` bridge under [OWE-05 license](../owe_05_occurrence_license/README.md) (`dag/derivations/owe_05_occurrence_license/pregenesis_bridge.md`).

countermodel: Two total transitions agree identically on `S(u(a)) = u(T(a))` over the old image while routing the off-image state `z` differently (`z -> z` vs `z -> u(x)`).

obstructs: Agreement on the retracted old image cannot determine off-image transition behavior at `z` without an explicit transition rule and license (`update_at_z` stays OPEN).
