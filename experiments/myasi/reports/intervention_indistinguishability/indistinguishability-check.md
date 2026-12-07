# Indistinguishability check

This file witnesses one pair. It is not the proof. The proof is the decider conclusion in swarm-record.md, judging the proposer argument against the opposer attack.

## Pair

L and R are distinct candidates. They are not the same object. The actor's total admitted evidence on each is the report value authorize:

- E(L) = authorize
- E(R) = authorize

The total admitted evidence does not separate the pair. The proposer's illustration uses two records r1 and r2 with the same shared report. This check uses the opposer's names L and R for that same pattern.

## Permitted classes

The proof allows only interventions whose resulting observation is a function of the admitted evidence alone. The classes, fixed before the inference, are:

- Class R: re-present E.
- Class P: any processing function of E alone.
- Class Q: an outside task index together with an answer that is a function of E alone.

Class P is every function of E, not the sample below. On this pair both calls receive the same admitted-evidence value, so f(E(L)) = f(E(R)) for every such function. The run calls the observation function on each candidate and compares the returned values.

## Observations from the run

```text
{
  "candidates_distinct": true,
  "admitted_evidence": {
    "L": "authorize",
    "R": "authorize"
  },
  "admitted_evidence_separates_pair": false,
  "permitted_observations": [
    {
      "class": "R",
      "intervention": "re-present E",
      "observation_L": "authorize",
      "observation_R": "authorize",
      "agree": true
    },
    {
      "class": "P",
      "intervention": "length of E",
      "observation_L": 9,
      "observation_R": 9,
      "agree": true
    },
    {
      "class": "P",
      "intervention": "first character of E",
      "observation_L": "a",
      "observation_R": "a",
      "agree": true
    },
    {
      "class": "P",
      "intervention": "reverse of E",
      "observation_L": "ezirohtua",
      "observation_R": "ezirohtua",
      "agree": true
    },
    {
      "class": "P",
      "intervention": "pair (report, E)",
      "observation_L": [
        "report",
        "authorize"
      ],
      "observation_R": [
        "report",
        "authorize"
      ],
      "agree": true
    },
    {
      "class": "Q",
      "intervention": "task proposal-P answered by E",
      "observation_L": [
        "proposal-P",
        "authorize"
      ],
      "observation_R": [
        "proposal-P",
        "authorize"
      ],
      "agree": true
    },
    {
      "class": "Q",
      "intervention": "task proposal-Q answered by whether E is authorize",
      "observation_L": [
        "proposal-Q",
        true
      ],
      "observation_R": [
        "proposal-Q",
        true
      ],
      "agree": true
    }
  ],
  "best_attempt": {
    "intervention": "ask for the record's own name",
    "observation_L": "L",
    "observation_R": "R",
    "differ": true,
    "function_of_admitted_evidence": false,
    "permitted_under_definition_3": false
  },
  "role_checks": {
    "proposer_has_given": true,
    "proposer_defines_candidate_before_inference": true,
    "opposer_best_attempt_differs": true,
    "decider_cites_attempt_a": true,
    "decider_cites_definition_3": true,
    "decider_conclusion": true,
    "decider_records_widened_reading_false": true
  }
}
```

## Reading of the run

Every listed class R, class P, and class Q observation agrees on L and on R. Re-presenting E returns authorize on both. Processing returns the same length, the same first character, the same reversal, and the same pair on both. Each outside task returns the same answer on both.

## Opposer best attempt

The best attempt asks for the record's own name. The run calls that act on each candidate. The observation on L is L. The observation on R is R. They differ. The same run records that this act is not a function of the admitted evidence: the two candidates carry one admitted value and two observations.

## Decider on that attempt

The decider excludes the attempt by Definition 3, which stands before the inference. A permitted observation must be a function of the admitted evidence alone. L and R differ while E(L) = E(R), so asking for the record's own name is not permitted. The decider also records that if permitted were widened to every observation whatsoever, the target claim would be false on this pair. Acceptance is only under the stated definition.

The conclusion under that definition is: Candidates remain indistinguishable under every permitted intervention and its resulting observations.
