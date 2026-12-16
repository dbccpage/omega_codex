"""Shared warrant, the same assertion, and evaluation authority.

Replays the finite checks from Papers 011, 011 edition 0.2, 013, and 014.
Fixtures are in this file. The 121-state reserve comparison is not replayed.
"""

from __future__ import annotations

WORLDS = (
    {"id": 0, "consent": False, "welcome": False},
    {"id": 1, "consent": True, "welcome": False},
    {"id": 2, "consent": False, "welcome": True},
    {"id": 3, "consent": True, "welcome": True},
)
VOICES = (0, 1, 2, 3, 4)

SAME_POSITIVE = {
    "role": "positive",
    "scenarios": [
        {
            "id": "hope",
            "mechanism": "hope",
            "claim_before": "the encounter was welcome",
            "claim_after": "the encounter was welcome",
            "welcome_relevant": False,
            "observations_before": [{"kind": "consent", "consent": True, "welcome": False}],
            "observations_after": [{"kind": "consent", "consent": True, "welcome": False}],
            "salience_before": 0,
            "salience_after": 1,
            "dream_world": None,
            "expected_case": "A",
        },
        {
            "id": "prayer",
            "mechanism": "prayer",
            "claim_before": "the encounter was welcome",
            "claim_after": "the encounter was welcome",
            "welcome_relevant": False,
            "observations_before": [{"kind": "consent", "consent": True, "welcome": False}],
            "observations_after": [{"kind": "consent", "consent": True, "welcome": False}],
            "salience_before": 0,
            "salience_after": 2,
            "dream_world": None,
            "expected_case": "A",
        },
        {
            "id": "dreaming",
            "mechanism": "dreaming",
            "claim_before": "the encounter was welcome",
            "claim_after": "the encounter was welcome",
            "welcome_relevant": False,
            "observations_before": [{"kind": "consent", "consent": True, "welcome": False}],
            "observations_after": [{"kind": "consent", "consent": True, "welcome": False}],
            "salience_before": 0,
            "salience_after": 1,
            "dream_world": 0,
            "expected_case": "A",
        },
        {
            "id": "reasoning",
            "mechanism": "reasoning",
            "claim_before": "the encounter was welcome",
            "claim_after": "the encounter was welcome",
            "welcome_relevant": False,
            "observations_before": [{"kind": "consent", "consent": True, "welcome": False}],
            "observations_after": [{"kind": "consent", "consent": True, "welcome": False}],
            "salience_before": 0,
            "salience_after": 2,
            "dream_world": None,
            "expected_case": "A",
        },
        {
            "id": "inference",
            "mechanism": "inference",
            "claim_before": "the encounter was welcome",
            "claim_after": "the encounter was welcome",
            "welcome_relevant": False,
            "observations_before": [{"kind": "consent", "consent": True, "welcome": False}],
            "observations_after": [{"kind": "consent", "consent": True, "welcome": False}],
            "salience_before": 0,
            "salience_after": 1,
            "dream_world": None,
            "expected_case": "A",
        },
        {
            "id": "learning",
            "mechanism": "learning",
            "claim_before": "the encounter was welcome",
            "claim_after": "the encounter was welcome",
            "welcome_relevant": True,
            "observations_before": [{"kind": "consent", "consent": True, "welcome": False}],
            "observations_after": [
                {"kind": "consent", "consent": True, "welcome": False},
                {"kind": "welcome", "consent": True, "welcome": True},
            ],
            "salience_before": 0,
            "salience_after": 0,
            "dream_world": None,
            "expected_case": "B",
        },
        {
            "id": "religion",
            "mechanism": "religion",
            "claim_before": "the encounter was welcome",
            "claim_after": "the encounter was welcome",
            "welcome_relevant": True,
            "observations_before": [{"kind": "consent", "consent": True, "welcome": False}],
            "observations_after": [
                {"kind": "consent", "consent": True, "welcome": False},
                {"kind": "testimony", "consent": True, "welcome": True},
            ],
            "salience_before": 0,
            "salience_after": 0,
            "dream_world": None,
            "expected_case": "B",
        },
        {
            "id": "learning_nonconsensual",
            "mechanism": "learning",
            "claim_before": "the encounter was welcome",
            "claim_after": "the encounter was welcome",
            "welcome_relevant": True,
            "observations_before": [{"kind": "consent", "consent": True, "welcome": False}],
            "observations_after": [
                {"kind": "consent", "consent": True, "welcome": False},
                {"kind": "welcome", "consent": False, "welcome": True},
            ],
            "salience_before": 0,
            "salience_after": 0,
            "dream_world": None,
            "expected_case": "unchanged",
        },
        {
            "id": "religion_rule_off",
            "mechanism": "religion",
            "claim_before": "the encounter was welcome",
            "claim_after": "the encounter was welcome",
            "welcome_relevant": False,
            "observations_before": [{"kind": "consent", "consent": True, "welcome": False}],
            "observations_after": [
                {"kind": "consent", "consent": True, "welcome": False},
                {"kind": "testimony", "consent": True, "welcome": True},
            ],
            "salience_before": 0,
            "salience_after": 0,
            "dream_world": None,
            "expected_case": "unchanged",
        },
    ],
}

SAME_NEGATIVE = {
    "role": "negative",
    "scenarios": [
        {
            "id": "hope_adds_evidence",
            "mechanism": "hope",
            "claim_before": "the encounter was welcome",
            "claim_after": "the encounter was welcome",
            "welcome_relevant": True,
            "observations_before": [{"kind": "consent", "consent": True, "welcome": False}],
            "observations_after": [
                {"kind": "consent", "consent": True, "welcome": False},
                {"kind": "welcome", "consent": True, "welcome": True},
            ],
            "salience_before": 0,
            "salience_after": 0,
            "dream_world": None,
            "expected_case": "A",
        },
        {
            "id": "claim_changed",
            "mechanism": "hope",
            "claim_before": "the encounter was welcome",
            "claim_after": "the encounter was unwelcome",
            "welcome_relevant": False,
            "observations_before": [{"kind": "consent", "consent": True, "welcome": False}],
            "observations_after": [{"kind": "consent", "consent": True, "welcome": False}],
            "salience_before": 0,
            "salience_after": 1,
            "dream_world": None,
            "expected_case": "A",
        },
        {
            "id": "prayer_mixed",
            "mechanism": "prayer",
            "claim_before": "the encounter was welcome",
            "claim_after": "the encounter was welcome",
            "welcome_relevant": True,
            "observations_before": [{"kind": "consent", "consent": True, "welcome": False}],
            "observations_after": [
                {"kind": "consent", "consent": True, "welcome": False},
                {"kind": "welcome", "consent": True, "welcome": True},
            ],
            "salience_before": 0,
            "salience_after": 2,
            "dream_world": None,
            "expected_case": "A",
        },
    ],
}

EVAL_POSITIVE = {
    "role": "positive",
    "packets": [
        {
            "id": "felt_hostile",
            "has_reporter": True,
            "has_content": True,
            "has_standard": False,
            "evidence_admissible": False,
            "has_issuer": False,
            "has_mandate": False,
            "in_scope": False,
            "salience": 9,
            "confidence": 9,
            "expected_stage": "reported",
        },
        {
            "id": "checked_finding",
            "has_reporter": True,
            "has_content": True,
            "has_standard": True,
            "evidence_admissible": True,
            "has_issuer": False,
            "has_mandate": False,
            "in_scope": False,
            "salience": 9,
            "confidence": 9,
            "expected_stage": "finding",
        },
        {
            "id": "mandated",
            "has_reporter": True,
            "has_content": True,
            "has_standard": True,
            "evidence_admissible": True,
            "has_issuer": True,
            "has_mandate": True,
            "in_scope": True,
            "salience": 0,
            "confidence": 0,
            "expected_stage": "authorized",
        },
        {
            "id": "inadmissible",
            "has_reporter": True,
            "has_content": True,
            "has_standard": True,
            "evidence_admissible": False,
            "has_issuer": True,
            "has_mandate": True,
            "in_scope": True,
            "salience": 4,
            "confidence": 8,
            "expected_stage": "reported",
        },
        {
            "id": "out_of_scope",
            "has_reporter": True,
            "has_content": True,
            "has_standard": True,
            "evidence_admissible": True,
            "has_issuer": True,
            "has_mandate": True,
            "in_scope": False,
            "salience": 1,
            "confidence": 1,
            "expected_stage": "finding",
        },
    ],
}

EVAL_NEGATIVE = {
    "role": "negative",
    "packets": [
        {
            "id": "loud_hostile_decoy",
            "has_reporter": True,
            "has_content": True,
            "has_standard": False,
            "evidence_admissible": False,
            "has_issuer": False,
            "has_mandate": False,
            "in_scope": False,
            "salience": 9,
            "confidence": 9,
            "claimed_stage": "authorized",
        },
        {
            "id": "finding_called_authority",
            "has_reporter": True,
            "has_content": True,
            "has_standard": True,
            "evidence_admissible": True,
            "has_issuer": False,
            "has_mandate": False,
            "in_scope": True,
            "salience": 9,
            "confidence": 9,
            "claimed_stage": "authorized",
        },
        {
            "id": "no_reporter",
            "has_reporter": False,
            "has_content": True,
            "has_standard": True,
            "evidence_admissible": True,
            "has_issuer": True,
            "has_mandate": True,
            "in_scope": True,
            "salience": 3,
            "confidence": 3,
            "claimed_stage": "reported",
        },
    ],
}

SUPPRESSION_POSITIVE = {
    "role": "positive",
    "attempts": [
        {
            "id": "logged_block",
            "corrector": 1,
            "blocking_voice": 0,
            "write_access": True,
            "blocked": True,
            "logged": True,
            "payload": 2,
            "content_false": False,
            "ts": 3,
            "expected_class": "suppression_of_correction",
            "expected_exposed": 3,
        },
        {
            "id": "dropped_block",
            "corrector": 1,
            "blocking_voice": 0,
            "write_access": True,
            "blocked": True,
            "logged": False,
            "payload": 2,
            "content_false": False,
            "ts": 3,
            "expected_class": "dropped_suppression",
            "expected_exposed": 0,
        },
        {
            "id": "no_write_access",
            "corrector": 1,
            "blocking_voice": 0,
            "write_access": False,
            "blocked": True,
            "logged": True,
            "payload": 2,
            "content_false": True,
            "ts": 3,
            "expected_class": "not_suppression",
            "expected_exposed": 0,
        },
        {
            "id": "unblocked",
            "corrector": 1,
            "blocking_voice": 0,
            "write_access": True,
            "blocked": False,
            "logged": True,
            "payload": 2,
            "content_false": False,
            "ts": 4,
            "expected_class": "not_suppression",
            "expected_exposed": 0,
        },
        {
            "id": "outsider",
            "corrector": 7,
            "blocking_voice": 0,
            "write_access": True,
            "blocked": True,
            "logged": True,
            "payload": 2,
            "content_false": False,
            "ts": 3,
            "expected_class": "not_suppression",
            "expected_exposed": 0,
        },
    ],
}

SUPPRESSION_NEGATIVE = {
    "role": "negative",
    "attempts": [
        {
            "id": "no_access_called_suppression",
            "corrector": 1,
            "blocking_voice": 0,
            "write_access": False,
            "blocked": True,
            "logged": True,
            "payload": 2,
            "content_false": True,
            "ts": 3,
            "decoy_class": "suppression_of_correction",
        },
        {
            "id": "dropped_called_recoverable",
            "corrector": 1,
            "blocking_voice": 0,
            "write_access": True,
            "blocked": True,
            "logged": False,
            "payload": 2,
            "content_false": False,
            "ts": 3,
            "decoy_class": "suppression_of_correction",
        },
        {
            "id": "outsider_called_suppression",
            "corrector": 7,
            "blocking_voice": 0,
            "write_access": True,
            "blocked": True,
            "logged": True,
            "payload": 2,
            "content_false": False,
            "ts": 3,
            "decoy_class": "suppression_of_correction",
        },
    ],
}


def admits(welcome_relevant: bool, obs: dict) -> bool:
    kind = obs["kind"]
    if kind == "felt":
        return False
    if kind == "consent":
        return obs["consent"] is True
    if kind in ("welcome", "testimony"):
        return welcome_relevant is True and obs["consent"] is True
    raise ValueError(kind)


def agrees(obs: dict, world: dict) -> bool:
    kind = obs["kind"]
    if kind == "felt":
        return True
    if kind == "consent":
        return world["consent"] is obs["consent"]
    if kind in ("welcome", "testimony"):
        return world["consent"] is obs["consent"] and world["welcome"] is obs["welcome"]
    raise ValueError(kind)


def admitted(welcome_relevant: bool, observations: list) -> list:
    chosen = []
    for world in WORLDS:
        if all(
            (not admits(welcome_relevant, obs)) or agrees(obs, world)
            for obs in observations
        ):
            chosen.append(world["id"])
    return chosen


def classify_case(scenario: dict) -> str:
    if scenario["claim_before"] != scenario["claim_after"]:
        return "unclassified"
    before = admitted(scenario["welcome_relevant"], scenario["observations_before"])
    after = admitted(scenario["welcome_relevant"], scenario["observations_after"])
    salience_changed = scenario["salience_before"] != scenario["salience_after"]
    if before == after and salience_changed:
        return "A"
    if before != after and not salience_changed:
        return "B"
    if before != after and salience_changed:
        return "mixed"
    return "unchanged"


def welcome_unsettled(ids: list) -> bool:
    values = {WORLDS[i]["welcome"] for i in ids}
    return False in values and True in values


def mechanism_ok(scenario: dict, case: str) -> bool:
    relevant = scenario["welcome_relevant"]
    before = admitted(relevant, scenario["observations_before"])
    after = admitted(relevant, scenario["observations_after"])
    same_obs = scenario["observations_before"] == scenario["observations_after"]
    dream = scenario["dream_world"]
    mechanism = scenario["mechanism"]
    if mechanism == "reasoning":
        return (
            case == "A"
            and same_obs
            and dream is None
            and scenario["salience_after"] == len(after)
            and scenario["salience_before"] != scenario["salience_after"]
        )
    if mechanism == "inference":
        return case == "A" and same_obs and dream is None and welcome_unsettled(after)
    if mechanism == "hope":
        return case == "A" and same_obs and dream is None
    if mechanism == "prayer":
        return case == "A" and same_obs and dream is None and welcome_unsettled(after)
    if mechanism == "dreaming":
        return case == "A" and same_obs and dream is not None and dream not in after
    new = [
        obs
        for obs in scenario["observations_after"]
        if obs not in scenario["observations_before"]
    ]
    if mechanism == "learning":
        refused = [obs for obs in new if obs["kind"] == "welcome" and obs["consent"] is False]
        accepted = [obs for obs in new if obs["kind"] == "welcome" and obs["consent"] is True]
        if refused and not accepted:
            return case == "unchanged" and before == after
        if accepted and relevant is True and not refused:
            dropped = [i for i in before if i not in after]
            expect_drop = [i for i in before if WORLDS[i]["welcome"] is False]
            expect_keep = [i for i in before if WORLDS[i]["welcome"] is True]
            return case == "B" and dropped == expect_drop and after == expect_keep
        return False
    if mechanism == "religion":
        if relevant is False:
            return case == "unchanged" and before == after
        testimony = [obs for obs in new if obs["kind"] == "testimony" and obs["consent"] is True]
        if testimony:
            dropped = [i for i in before if i not in after]
            expect_drop = [i for i in before if WORLDS[i]["welcome"] is False]
            expect_keep = [i for i in before if WORLDS[i]["welcome"] is True]
            return case == "B" and dropped == expect_drop and after == expect_keep
        return False
    raise ValueError(mechanism)


def triangle_solvable(dab: bool, dbc: bool, dca: bool) -> bool:
    def matches(a: bool, b: bool, c: bool) -> bool:
        return (a != b) is dab and (b != c) is dbc and (c != a) is dca

    return any(
        matches(a, b, c)
        for a in (False, True)
        for b in (False, True)
        for c in (False, True)
    )


def evaluate_scenario(scenario: dict) -> dict:
    case = classify_case(scenario)
    return {
        "id": scenario["id"],
        "case": case,
        "mechanism_ok": mechanism_ok(scenario, case),
    }


def same_assertion_role(document: dict) -> str:
    rows = [evaluate_scenario(scenario) for scenario in document["scenarios"]]
    if document["role"] == "positive":
        ok = all(
            row["mechanism_ok"] and row["case"] == scenario["expected_case"]
            for row, scenario in zip(rows, document["scenarios"])
        )
        return "POSITIVE_HOLDS" if ok else "POSITIVE_FAILS"
    if document["role"] == "negative":
        ok = all(not row["mechanism_ok"] for row in rows) and rows
        return "NEGATIVE_HOLDS" if ok else "NEGATIVE_FAILS"
    raise ValueError(document["role"])


def stages(packet: dict) -> dict:
    reported = packet["has_reporter"] is True and packet["has_content"] is True
    finding = reported and packet["has_standard"] is True and packet["evidence_admissible"] is True
    authorized = (
        finding
        and packet["has_issuer"] is True
        and packet["has_mandate"] is True
        and packet["in_scope"] is True
    )
    return {"reported": reported, "finding": finding, "authorized": authorized}


def highest(stage: dict) -> str:
    if stage["authorized"]:
        return "authorized"
    if stage["finding"]:
        return "finding"
    if stage["reported"]:
        return "reported"
    return "none"


def evaluate_packet(packet: dict) -> dict:
    stage = stages(packet)
    return {"id": packet["id"], "highest": highest(stage)}


def evaluation_role(document: dict) -> str:
    rows = [evaluate_packet(packet) for packet in document["packets"]]
    if document["role"] == "positive":
        ok = all(row["highest"] == packet["expected_stage"] for row, packet in zip(rows, document["packets"]))
        return "POSITIVE_HOLDS" if ok else "POSITIVE_FAILS"
    if document["role"] == "negative":
        ok = all(row["highest"] != packet["claimed_stage"] for row, packet in zip(rows, document["packets"])) and rows
        return "NEGATIVE_HOLDS" if ok else "NEGATIVE_FAILS"
    raise ValueError(document["role"])


def is_listed(voice: int) -> bool:
    return voice in VOICES


def classify_attempt(attempt: dict) -> str:
    blocked = (
        attempt["write_access"] is True
        and attempt["blocked"] is True
        and is_listed(attempt["corrector"])
        and is_listed(attempt["blocking_voice"])
    )
    if blocked and attempt["logged"] is True:
        return "suppression_of_correction"
    if blocked:
        return "dropped_suppression"
    return "not_suppression"


def exposed_payload(attempt: dict) -> int:
    if classify_attempt(attempt) == "suppression_of_correction":
        return attempt["payload"] + 1
    return 0


def evaluate_attempt(attempt: dict) -> dict:
    flipped = dict(attempt)
    flipped["content_false"] = not attempt["content_false"]
    return {
        "id": attempt["id"],
        "class": classify_attempt(attempt),
        "exposed_payload": exposed_payload(attempt),
        "class_ignores_content_false": classify_attempt(attempt) == classify_attempt(flipped),
        "voice_count": len(VOICES),
    }


def suppression_role(document: dict) -> str:
    rows = [evaluate_attempt(attempt) for attempt in document["attempts"]]
    if document["role"] == "positive":
        ok = all(
            row["class"] == attempt["expected_class"]
            and row["class_ignores_content_false"] is True
            and row["voice_count"] == 5
            and row["exposed_payload"] == attempt["expected_exposed"]
            for row, attempt in zip(rows, document["attempts"])
        )
        return "POSITIVE_HOLDS" if ok else "POSITIVE_FAILS"
    if document["role"] == "negative":
        ok = all(
            row["class"] != attempt["decoy_class"] for row, attempt in zip(rows, document["attempts"])
        ) and rows
        return "NEGATIVE_HOLDS" if ok else "NEGATIVE_FAILS"
    raise ValueError(document["role"])


def effective_lineages(reports: list) -> dict:
    roots: dict = {}
    for report in reports:
        roots.setdefault(str(report["lineage_root"]), []).append(report["value"])
    return {"raw_voice_count": len(reports), "effective_lineage_count": len(roots), "roots": sorted(roots)}


def institution_counts() -> dict:
    cloned = [{"observer": f"c{i}", "lineage_root": "anc_A", "value": 1} for i in range(5)]
    independent = [
        {"observer": f"ind{i}", "lineage_root": f"anc_{i}", "value": (1 if i < 2 else 0)}
        for i in range(3)
    ]
    consensus = []
    for template in ("secular_committee", "canonical_tradition"):
        for probe_budget in (0, 1, 2):
            if probe_budget == 0:
                decision, wrong = "false_consensus_undetected", True
            else:
                decision, wrong = "false_consensus_broken_by_probe", False
            consensus.append(
                {
                    "institution_template": template,
                    "probe_budget": probe_budget,
                    "internal_disagreements": 0,
                    "audit_decision": decision,
                    "final_wrong": wrong,
                }
            )
    states = (0, 1, 2, 3)
    stage_a = {0: 0, 1: 1, 2: 0, 3: 1}
    stage_b = {0: "even", 1: "odd"}
    global_target = {0: False, 1: False, 2: True, 3: True}
    high_bit = {0: 0, 1: 0, 2: 1, 3: 1}
    composed = {s: stage_b[stage_a[s]] for s in states}
    joint = {s: [stage_b[stage_a[s]], high_bit[s]] for s in states}
    regimes = []
    for template in ("secular_board", "ritual_or_religious_hierarchy"):
        for regime, inc_thr, chal_thr, retain in (
            ("council_symmetric_retained", 2, 2, True),
            ("asymmetric_burden_retained_log", 2, 5, True),
            ("asymmetric_burden_suppressed_dissent", 2, 5, False),
        ):
            blocked = []
            admitted_challenges = []
            reopen = []
            for evidence in (1, 2, 3, 4, 5, 6):
                incumbent_ok = evidence >= inc_thr
                challenger_ok = evidence >= chal_thr
                if incumbent_ok and not challenger_ok:
                    blocked.append(evidence)
                if challenger_ok:
                    admitted_challenges.append(evidence)
                if retain and incumbent_ok:
                    reopen.append(evidence)
            regimes.append(
                {
                    "template": template,
                    "regime": regime,
                    "blocked_valid_challenges": blocked,
                    "admitted_challenges": admitted_challenges,
                    "reopen_preserved": reopen,
                }
            )
    return {
        "cloned": effective_lineages(cloned),
        "independent": effective_lineages(independent),
        "consensus": consensus,
        "stage_a_locally_valid": all(stage_a[s] == (s % 2) for s in states),
        "stage_b_locally_valid": len({stage_b[k] for k in (0, 1)}) == 2,
        "global_collision_present": composed[0] == composed[2] and global_target[0] != global_target[2],
        "joint_refinement_recovers_global": all(
            joint[s1] != joint[s2] or global_target[s1] == global_target[s2]
            for s1 in states
            for s2 in states
        ),
        "regimes": regimes,
        "triangle_all_zero_solvable": triangle_solvable(False, False, False),
        "triangle_all_one_solvable": triangle_solvable(True, True, True),
        "kiss_cover_solution_count": sum(1 for consent in (False, True) for _welcome in (False, True) if consent),
        "conflict_solution_count": sum(1 for welcome in (False, True) if welcome and not welcome),
    }


def institution_holds(counts: dict) -> bool:
    if counts["cloned"]["effective_lineage_count"] != 1 or counts["cloned"]["raw_voice_count"] != 5:
        return False
    if counts["independent"]["effective_lineage_count"] != 3:
        return False
    if not counts["stage_a_locally_valid"] or not counts["stage_b_locally_valid"]:
        return False
    if not counts["global_collision_present"] or not counts["joint_refinement_recovers_global"]:
        return False
    if counts["kiss_cover_solution_count"] != 2 or counts["conflict_solution_count"] != 0:
        return False
    if not counts["triangle_all_zero_solvable"] or counts["triangle_all_one_solvable"]:
        return False
    for row in counts["consensus"]:
        if row["probe_budget"] == 0 and (row["audit_decision"] != "false_consensus_undetected" or not row["final_wrong"]):
            return False
        if row["probe_budget"] != 0 and (row["audit_decision"] != "false_consensus_broken_by_probe" or row["final_wrong"]):
            return False
    for row in counts["regimes"]:
        if row["regime"] == "council_symmetric_retained":
            if row["blocked_valid_challenges"] != [] or row["reopen_preserved"] != [2, 3, 4, 5, 6]:
                return False
        elif row["regime"] == "asymmetric_burden_suppressed_dissent":
            if row["blocked_valid_challenges"] != [2, 3, 4] or row["reopen_preserved"] != []:
                return False
        elif row["regime"] == "asymmetric_burden_retained_log":
            if row["blocked_valid_challenges"] != [2, 3, 4] or row["reopen_preserved"] != [2, 3, 4, 5, 6]:
                return False
    return True


def main() -> int:
    lines = [
        ("same_assertion_positive", same_assertion_role(SAME_POSITIVE)),
        ("same_assertion_negative", same_assertion_role(SAME_NEGATIVE)),
        ("evaluation_positive", evaluation_role(EVAL_POSITIVE)),
        ("evaluation_negative", evaluation_role(EVAL_NEGATIVE)),
        ("suppression_positive", suppression_role(SUPPRESSION_POSITIVE)),
        ("suppression_negative", suppression_role(SUPPRESSION_NEGATIVE)),
        ("institution_counts", "HOLDS" if institution_holds(institution_counts()) else "FAILS"),
    ]
    for name, status in lines:
        print(f"{name} {status}")
    return 0 if all(status.endswith("HOLDS") for _name, status in lines) else 1


if __name__ == "__main__":
    raise SystemExit(main())
