# specs/ — build specifications for the Alpha Engine

`AuthorityEffect: None.` Design specifications for capabilities not yet built.
Specs here are **plans**, not claims: nothing in `specs/` is asserted as proved
or implemented until it lands in the kernel/Lean/paper with its contracts met.

- [`SPEC_reasoning_upgrade.md`](SPEC_reasoning_upgrade.md) — **The Reasoning
  Upgrade: Branch Search and Dimensional Lift.** Extends v0.1 with two Layer-2
  drivers over the sealed checker: **Driver A** searches the *retained* tied
  minima (via the engine's existing authorization layer), and **Driver B** lifts
  a dimension by admitting a certified capping cell (`AdmitCell`, `∂c=ω`,
  `∂²=0` preserved). Bound throughout by the **Declared Choice, Never Forced**
  invariant — every branch a declared choice, every lift a declared construction,
  certified by Layer 1, never reported as forced. Respects `S-NOGEN` (explores
  responses, does not generate demand). **Built 2026-09-10**; ledger claims
  `AE-BRANCH`, `AE-LIFT`, `AE-DCNF`, `AE-REASONING-INJECT`, `AE-REASONING-NOGEN`;
  Rust mirror and notebook E7 outstanding.
