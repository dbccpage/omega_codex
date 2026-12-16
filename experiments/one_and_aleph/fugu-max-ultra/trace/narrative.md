# ONE AND ALEPH narrative trace

AuthorityEffect: None.

The controller schedules fugu-max-v1.0 and fugu-ultra-v2.0 through llm_call.py.
Round 1 is independent. Ultra's prompt does not contain Max's round-1 response.
Rounds 2-49: even rounds Max speaks first; odd rounds Ultra speaks first.
The second speaker receives the first speaker's same-round response, the standing brief, and the accumulated ledger.
Round 50 is independent. Neither final contains the other final.
max_tokens is 0, which llm_call.py maps to 32768 for Fugu.
Timeout per call is 3500 seconds.
A failure is kept. The other model is not substituted.


## r01 fugu-max-v1.0 2026-12-15T19:06:23Z

- prompt: `r01-fugu-max-v1.0.md`
- response: `r01-fugu-max-v1.0.md`
- finish: stop
- chars: 14934
- started: 2026-12-15T18:59:20Z
- ended: 2026-12-15T19:06:23Z

## r01 fugu-ultra-v2.0 2026-12-15T19:28:25Z

- prompt: `r01-fugu-ultra-v2.0.md`
- response: `r01-fugu-ultra-v2.0.md`
- finish: stop
- chars: 35249
- started: 2026-12-15T19:06:23Z
- ended: 2026-12-15T19:28:25Z

## r02 fugu-max-v1.0 2026-12-15T19:31:05Z

- prompt: `r02-fugu-max-v1.0.md`
- response: `r02-fugu-max-v1.0.md`
- finish: stop
- chars: 16282
- started: 2026-12-15T19:28:25Z
- ended: 2026-12-15T19:31:05Z

## r02 fugu-ultra-v2.0 FAILED 2026-12-15T19:45:52Z

Incomplete round. No model was substituted. See `r02-fugu-ultra-v2.0.FAILED.txt`.

## controller resume

Round 2 fugu-ultra-v2.0 attempt 1 is preserved. The failure is a truncated response body, not a model answer. The same model is called again. No model was substituted.

## controller token ceiling

The 32768 completion cap was stopped. Later calls use 128000, the published max_completion_tokens for both Fugu models. The interrupted Ultra round-2 attempt had no saved body. The same model is called again. No model was substituted.

## controller stop

Ultra run stopped. The user replaced the second participant with deepseek/deepseek-v4-flash-0731. This directory is unchanged and is not resumed.

