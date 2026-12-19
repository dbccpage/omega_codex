# Axiom audit receipt — Slice C (PO→Aleph staged canonical modules)

- lean: `Lean (version 4.33.0, x86_64-unknown-linux-gnu, commit d8b18978322de05a8f3dba51ef03cf5461676c17, Release)`
- source-root: `/home/hatch/workspace/po_aleph/stage/fm/lean`; dep-lean-path: `['/home/hatch/workspace/po_aleph/work_w01/build', '/home/hatch/workspace/po_aleph/work_w3/build/fm/lean/.olean']`
- scope: assembled closure of the 7 staged modules against supplied dependency oleans; NOT `lake build Aleph` on the exact tree (aggregate BLOCKED, no HEAD mirror in staging).
- manifest theorems: 93; reported: 93; missing: []
- sorryAx / non-standard axioms: none (0)
- axiom-set counts: none: 48; Classical.choice: 1; Quot.sound: 3; propext: 17; propext+Classical.choice+Quot.sound: 11; propext+Quot.sound: 13
- compile log: compile 0.4.1.11.0.MaximalGaugeEndpoint.lean: exit 0; compile 0.4.1.12.1.PlanarRotationGauge.lean: exit 0; compile 0.4.1.12.2.CycleQuotient.lean: exit 0; compile 0.4.1.6.0.SignedCoordinateGauge.lean: exit 0; compile 0.2.3.1.8.FiberDescentClassifier.lean: exit 0; compile 0.4.1.13.11.CoveringHigherSynthesis.lean: exit 0; compile 0.4.2.11.0.ObserverDynamicsSeparation.lean: exit 0

Source sha256:
- `0.4.1.11.0.MaximalGaugeEndpoint.lean` da5523599f11aaac533f5eebb3406d9a6fb251b1b875c4ba3af6c0c700bd7ba1
- `0.4.1.12.1.PlanarRotationGauge.lean` c5697a63738c187f58221802b4157fc0794b6e1b8affb9e559697cf1364a8875
- `0.4.1.12.2.CycleQuotient.lean` efba40716fc1f6722008f5b0b65f165b02b204d85eebd9dd7c83efa59e153b53
- `0.4.1.6.0.SignedCoordinateGauge.lean` 27854faa01453a7f91ea772e018929b6fb6d253e2e6829f97a8a5e014a9ade9c
- `0.2.3.1.8.FiberDescentClassifier.lean` c76e91276be03c2426c62a51eb6e63cb39cee91a1498331e117030f4f2a9a25e
- `0.4.1.13.11.CoveringHigherSynthesis.lean` 1f3bd3899d032a715abd741335e3084515ef2dbd493c9cd482c631f8d9fbcfdb
- `0.4.2.11.0.ObserverDynamicsSeparation.lean` 4768fba257c38e01650ce9dda322e2f607298b30e69deb08de09f2a1fb4574ae

Raw output: `AXIOM_AUDIT_C_raw.txt` (same directory as generated receipt).
Reproduce: `python3 check_axiom_audit.py --source-root <fm/lean> --dep-lean-path <olean dir> --lean <lean 4.33.0> --out-dir <dir>`
