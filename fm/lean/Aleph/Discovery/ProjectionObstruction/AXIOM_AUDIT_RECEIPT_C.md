# Axiom audit receipt — PR #1531 repair (PO->Aleph staged canonical modules)

- lean: `Lean (version 4.33.0, x86_64-unknown-linux-gnu, commit d8b18978322de05a8f3dba51ef03cf5461676c17, Release)`
- source-root: `/home/hatch/workspace/po_aleph_repair/stage/fm/lean`; dep-lean-path: `['/home/hatch/workspace/po_aleph_repair/build']`
- scope: assembled closure of the 7 staged modules against supplied dependency oleans; NOT `lake build Aleph` on the exact tree (aggregate BLOCKED, 435/485 imports present locally).
- manifest theorems: 151; reported: 151; missing: []
- sorryAx / non-standard axioms: none (0)
- axiom-set counts: none: 91; Classical.choice: 1; Quot.sound: 4; propext: 23; propext+Classical.choice+Quot.sound: 16; propext+Quot.sound: 16
- compile log: compile 0.4.1.11.0.MaximalGaugeEndpoint.lean: exit 0; compile 0.4.1.12.1.PlanarRotationGauge.lean: exit 0; compile 0.4.1.12.2.CycleQuotient.lean: exit 0; compile 0.4.1.6.0.SignedCoordinateGauge.lean: exit 0; compile 0.2.3.1.8.FiberDescentClassifier.lean: exit 0; compile 0.4.1.13.11.CoveringHigherSynthesis.lean: exit 0; compile 0.4.2.11.0.ObserverDynamicsSeparation.lean: exit 0

Source sha256:
- `0.4.1.11.0.MaximalGaugeEndpoint.lean` da5523599f11aaac533f5eebb3406d9a6fb251b1b875c4ba3af6c0c700bd7ba1
- `0.4.1.12.1.PlanarRotationGauge.lean` c5697a63738c187f58221802b4157fc0794b6e1b8affb9e559697cf1364a8875
- `0.4.1.12.2.CycleQuotient.lean` 07d61edfd56256c5fcd960018830dd93b4e59926c57ce3772ab724de7b527b51
- `0.4.1.6.0.SignedCoordinateGauge.lean` 27854faa01453a7f91ea772e018929b6fb6d253e2e6829f97a8a5e014a9ade9c
- `0.2.3.1.8.FiberDescentClassifier.lean` 50464aac5c9d386f410f8d0e5ef51c9e0d2be7fa7d22efa8c7685b0b58fcb844
- `0.4.1.13.11.CoveringHigherSynthesis.lean` b6966aa36122da1f4994898f0e060f53ffd0e537d9504d94629bf251bb1e51f4
- `0.4.2.11.0.ObserverDynamicsSeparation.lean` 7ab8a30bbbcdde5f89db602bd0555f9937a7b409951fc343db17d525f01ebd4e

Raw output: `AXIOM_AUDIT_C_raw.txt` (same directory as generated receipt).
Reproduce: `python3 check_axiom_audit.py --source-root <fm/lean> --dep-lean-path <olean dir> --lean <lean 4.33.0> --out-dir <dir>`
