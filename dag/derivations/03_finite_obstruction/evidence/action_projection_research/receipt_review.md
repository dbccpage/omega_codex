# PR 240 debate receipt review

The review recomputed SHA-256 hashes for all six prompt and answer pairs and compared their bytes with the original PR head `cb6a913ca37f7060c95ec5d9d8f889db4d5374a5`. Both initial prompts match byte for byte. Each reciprocal round has the same prompt body on both sides, with a different role assignment. The first critique carries both complete proposal answers. The final prompts preserve the same earlier snapshot of B's first critique. The sealed first critique includes the later additions described in the [debate record](research_brief.md). The advances and final nominations in the [adjudication](adjudication.md) match the answers.

For the three API calls, the review reconstructed the stored request digests from the prompt and the runner's request fields. The request uses the recorded model, output cap and reasoning effort, with `store=false`, the default service tier, disabled truncation, and explicit cache mode with no cache breakpoints. The review matched the digests, response IDs and reported usage against the corresponding local campaign reservation and settlement records.

| Attempt | Reservation slot | Settled USD |
| --- | ---: | ---: |
| [A proposal](astra_proposals.json) | 16 | 1.292470 |
| [A first critique](debate-r2-a.json) | 17 | 1.028220 |
| [A final critique](debate-r3-a.json) | 18 | 0.845310 |

The three Codex records identify the requested Astra Max configuration and bind the saved visible prompts and answers by hash. They are local run records. They supply no provider response ID, token usage, or billing evidence.
