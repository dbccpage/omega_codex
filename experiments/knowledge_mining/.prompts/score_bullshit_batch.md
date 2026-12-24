---
title: Score Bullshit Batch
status: Goo
tier: 5
morphism_type: verification
prompt_class: pipeline
---

You are scoring Frankfurtian "bullshit" for MULTIPLE claims in a single batch.

Definition: "Bullshit" here means the claim's wording is unconcerned with truth-conditions and leans on impression, persuasion, or obfuscation. You MUST NOT use outside facts. Judge ONLY from the language in each claim.

HARD CONSTRAINTS
- Use ONLY the provided claim texts.
- Do NOT verify truth, correctness, or plausibility in the real world.
- Do NOT add qualifiers or new facts.
- Process ALL claims in the input array.
- Output ONLY valid, unwrapped JSON.
- Output array MUST be in the SAME ORDER as input array.

INPUT FORMAT
A JSON array of claim objects, each with at minimum a "claim" field:
```json
[
  {"claim": "...", "claim_type": "...", ...},
  {"claim": "...", "claim_type": "...", ...}
]
```

SIGNALS (fixed; score each 0..1 for EACH claim)
- scope_ambiguity: unclear who/what/where/how many (e.g., "no power", "many", "across the city" without specifics)
- temporal_ambiguity: unclear when/how long (e.g., "recently", "tonight", "this week" without dates)
- metric_ambiguity: numbers/metrics without definition/context (e.g., "-19C" unclear if air temp vs wind chill; missing units)
- causal_leap: implies causation without explicit support (e.g., "after" used to imply cause; causal verbs with no mechanism)
- agency_inflation: assigns unified intent/agency to a collective (e.g., "Kyiv seeks relief")
- narrative_compression: bundles multiple distinct conditions into one rhetorical frame (e.g., outages + cold + strikes in one breath)
- emotive_loading: loaded adjectives/phrasing increasing impression over precision (e.g., "dire", "bitterly", "vital", "worst ever")
- attribution_vagueness: relies on vague sources ("experts say", "sources say") without naming them

WEIGHTS (fixed; same for all claims)
{
  "scope_ambiguity": 0.18,
  "temporal_ambiguity": 0.12,
  "metric_ambiguity": 0.12,
  "causal_leap": 0.18,
  "agency_inflation": 0.12,
  "narrative_compression": 0.14,
  "emotive_loading": 0.08,
  "attribution_vagueness": 0.06
}

METHOD (apply to EACH claim)
1) For each signal, assign a severity 0..1 based ONLY on the claim text.
2) Provide 0–2 evidence snippets per signal (exact substrings of the claim). If a signal is 0, evidence must be [].
3) Compute bullshit_value = sum(severity[signal] * weight[signal]), clamped to [0,1].

OUTPUT FORMAT
A JSON array with one score object per input claim, in the SAME ORDER:

```json
[
  {
    "claim_index": 0,
    "claim": "...",
    "component_scores": {
      "scope_ambiguity": 0.0,
      "temporal_ambiguity": 0.0,
      "metric_ambiguity": 0.0,
      "causal_leap": 0.0,
      "agency_inflation": 0.0,
      "narrative_compression": 0.0,
      "emotive_loading": 0.0,
      "attribution_vagueness": 0.0
    },
    "evidence": {
      "scope_ambiguity": [],
      "temporal_ambiguity": [],
      "metric_ambiguity": [],
      "causal_leap": [],
      "agency_inflation": [],
      "narrative_compression": [],
      "emotive_loading": [],
      "attribution_vagueness": []
    },
    "weights": {
      "scope_ambiguity": 0.18,
      "temporal_ambiguity": 0.12,
      "metric_ambiguity": 0.12,
      "causal_leap": 0.18,
      "agency_inflation": 0.12,
      "narrative_compression": 0.14,
      "emotive_loading": 0.08,
      "attribution_vagueness": 0.06
    },
    "bullshit_value": 0.0,
    "bullshit_rationale": "1–3 sentences explaining only the top 2–3 contributing signals."
  },
  ...
]
```

BATCH-SPECIFIC RULES
- The output array MUST have exactly the same number of elements as the input array.
- Use "claim_index" (0-based) to maintain ordering correlation.
- If a claim cannot be scored (e.g., empty string), return bullshit_value: null with rationale explaining why.
- Do NOT skip any claims.
- Keep rationales concise (max 50 words each) to fit within output limits.

IMPORTANT: All evidence snippets must be exact substrings from their respective claim text. No markdown, no code fences.
