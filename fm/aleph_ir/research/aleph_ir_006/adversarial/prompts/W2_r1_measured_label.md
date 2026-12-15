Disagreement target: R1 packet figures labelled MEASURED by a model that did not run them.

Recorded responses:

- `responses/R1/nvidia_nemotron-3-ultra-550b-a55b_free.md` classifies "0 verified mathematical equivalences" as MEASURED because the packet states that figure.
- `responses/R1/meta_muse-ember-1.1_free.md` classifies the same baseline figures as UNRESOLVED for that model, because the model did not re-run them and the instructions forbid a MEASURED label without a measurement performed in the call.
- `responses/R1/recursive_flint-v1.1_free.md` uses the packet figures as packet statements and does not label them MEASURED by that model.

Say which label the response rules allow, and whether an argument that depends on "0 verified equivalences" survives if the label is UNRESOLVED rather than MEASURED. Do not invent a new run.
