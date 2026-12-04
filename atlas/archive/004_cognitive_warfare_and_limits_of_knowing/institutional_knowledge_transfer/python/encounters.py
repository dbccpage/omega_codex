"""Replay the finite encounter suite. The default verifies the stored receipt without writes."""

import argparse
import hashlib
import json
import sys
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path

sys.dont_write_bytecode = True
from encounter_learner import predict
from encounter_networks import COUNTS, TABLE, WORLDS, comparisons, observation_summary, require


ROOT = Path(__file__).resolve().parents[1]
PYTHON = ROOT / "python"
RECEIPT = ROOT / "receipts" / "encounters.json"


def box(table, address):
    """Perfect retrieval on the declared finite input, with no cap on table size."""
    if not 0 <= address < len(table):
        raise ValueError("query outside the declared domain")
    return table[address]


def audit_reports(reports, profiles, questions):
    """List questions answered in every case, and all obstructing case pairs by question."""
    require(len(reports) == len(profiles) and all(len(p) == len(questions) for p in profiles),
            "case and profile shape")
    pairs = list(combinations(range(len(reports)), 2))
    conflicts = {name: [[i, j] for i, j in pairs if reports[i] == reports[j]
                        and profiles[i][q] != profiles[j][q]] for q, name in enumerate(questions)}
    return {"cases": len(reports), "report_classes": len(set(reports)),
            "profile_classes": len(set(profiles)), "exact_questions": [k for k, v in conflicts.items() if not v],
            "unresolved_pairs_by_question": conflicts,
            "unresolved_profile_pairs": sum(reports[i] == reports[j] and profiles[i] != profiles[j]
                                            for i, j in pairs)}


def unopened():
    questions = ["a", "b", "a_xor_b", "constant"]
    profiles = [row + (1,) for row in TABLE]
    result = audit_reports([()] * 4, profiles, questions)
    require(result["exact_questions"] == ["constant"], "closed box")
    return {"case_profiles": profiles, "questions": questions, "passive_closed": result,
            "perfectly_indexed_closed": audit_reports([()] * 4, profiles, questions),
            "wire_bits": 0, "retained_new_bits": 0}


def indexed():
    tables = list(product(range(2), repeat=4))
    rows = []
    for q in range(4):
        replies = [box(t, q) for t in tables]
        require(all(reply == t[q] for reply, t in zip(replies, tables)), "lookup error")
        rows.append({"question": q, "request_bits": format(q, "02b"), "correct": 16,
                     "answers_in_case_order": replies, "tables_per_reply": [replies.count(b) for b in (0, 1)]})
    complete = audit_reports(tables, tables, list("abcd"))
    require(complete["unresolved_profile_pairs"] == 0, "full report")
    return {"tables_in_lexicographic_order": 16, "query_first": rows, "outbound_index_bits": 2,
            "answer_bits": 1, "literal_table_bits": 4, "reusable_report_bits": 4,
            "reusable_report": complete, "checked_instance_answers": 64}


def known_answer():
    before = [a for a, b in WORLDS]
    after = [(a, box((a, b), 0)) for a, b in WORLDS]
    fresh = [(a, box((a, b), 1)) for a, b in WORLDS]
    rows = {}
    for label, reports, wire, reads in [("prior", before, 0, 0), ("local_repetition", before, 0, 0),
                                        ("fresh_confirmation", after, 1, 1), ("new_acquisition", fresh, 1, 1)]:
        rows[label] = {"available": audit_reports(reports, TABLE, ["a", "b", "xor"]),
                       "new_wire_bits": wire, "new_source_reads": reads}
    require(len(set(before)) == len(set(after)) == 2 and len(set(fresh)) == 4, "prior refinement")
    return {"prior_storage_bits": 1, "rows": rows}


def affine_table():
    return [tuple(c ^ ((mask & q).bit_count() % 2) for q in range(8)) for c in range(2) for mask in range(8)]


def copy_and_teaching():
    table = affine_table()
    first, second = (0, 1, 2, 4), (3, 5, 6, 7)
    rows, train_transcripts, later_transcripts = [], set(), set()
    literal, memorized, abstained, applied, onward = 0, 0, 0, 0, 0
    for index, truth in enumerate(table):
        samples = {q: box(truth, q) for q in first}
        train = tuple(samples.values())
        train_transcripts.add(train)
        # A dictionary is a working lookup learner on every observed key.
        echo = tuple(samples[q] for q in first)
        literal += echo == train
        memorized += sum(samples[q] == truth[q] for q in first)
        abstained += sum(samples.get(q) is None for q in second)
        initial = [predict(table, {}, q) for q in range(8)]
        require(initial == [None] * 8, "target already known")
        taught = {q: predict(table, samples, q) for q in second}
        require(all(value is not None for value in taught.values()), "teacher has unresolved query")
        applied += sum(taught[q] == truth[q] for q in second)
        # The first learner has no oracle/source access here or in the onward exchange.
        peer_test = [predict(table, taught, q) for q in first]
        onward += sum(value == truth[q] for value, q in zip(peer_test, first))
        later_transcripts.add(tuple(taught.values()))
        rows.append({"rule_index": index, "original_training": train,
                     "new_examples_from_first_learner": tuple(taught.values()),
                     "newcomer_independent_test": peer_test})
    require((literal, memorized, abstained, applied, onward) == (16, 64, 64, 64, 64), "teaching counts")
    require(len(train_transcripts) == len(later_transcripts) == 16, "basis not separating")
    program = (PYTHON / "encounter_learner.py").read_bytes()
    setup = {"interpreter_payload_bits_per_copy": 8 * len(program),
             "interpreter_sha256": hashlib.sha256(program).hexdigest(), "family_table_bits": 16 * 8,
             "prompt_schedules_bits": 8 * 3,
             "one_time_install_bits_per_fresh_table_machine": 8 * len(program) + 128 + 24,
             "retained_example_label_bits_per_learner": 4}
    copy = {"tested_rules": 16, "transcript_bits": 4, "exact_transcripts_reproduced": literal,
            "seen_question_correct_of_64": memorized, "unseen_abstentions_of_64": abstained,
            "complete_profile_fibre_collisions": 16 - len(train_transcripts),
            "same_transcripts_with_rule_learner_heldout_correct_of_64": applied}
    teaching = {"question_order": list(range(8)), "training_basis": first, "onward_basis": second,
                "rule_rows": rows, "distinct_rules": len(set(table)), "arbitrary_eight_answer_profiles": 2 ** 8,
                "wire_bits_per_stage_after_setup": 4, "total_lesson_bits_through_two_stages": 8,
                "longest_bit_dependency_path_through_two_stages": 2,
                "initial_heldout_answers_decided_per_rule": 0, "first_learner_heldout_correct_of_64": applied,
                "newcomer_heldout_correct_of_64": onward, "certificate": "all surviving public rows agree",
                "one_time_setup": setup}
    return copy, teaching


def approximate():
    candidates = []
    for x, y in product(WORLDS, repeat=2):
        reconstructed = (x, y)
        distances = [sum(i != j for i, j in zip(w, reconstructed[w[0]])) for w in WORLDS]
        candidates.append((max(distances), sum(distances), reconstructed, distances))
    worst, total, decoder, distances = min(candidates)
    require((worst, total) == (1, 2), "Hamming loss")
    return {"comparison": "all 16 deterministic reconstructions of (a,b) from a",
            "min_worst_case_hamming": worst, "best_total_hamming_at_minimax": total,
            "witness_decoder": decoder, "per_case_distances": distances,
            "uniform_mean_per_coordinate": str(Fraction(total, len(WORLDS) * 2))}


def missing():
    prior = [a for a, b in WORLDS]
    collapsed = audit_reports(prior, TABLE, ["a", "b", "xor"])
    repaired = audit_reports(WORLDS, TABLE, ["a", "b", "xor"])
    require(collapsed["unresolved_profile_pairs"] == 2 and repaired["unresolved_profile_pairs"] == 0,
            "supplement")
    return {"case_order": WORLDS, "before": collapsed, "after_one_fixed_bit_b": repaired,
            "smallest_obstruction": {"cases": [[0, 0], [0, 1]], "same_available_a": 0, "required_b": [0, 1]},
            "number_of_assignments_for_zero_bit_supplement": 1, "fixed_supplement_bits": 1,
            "approximate_literal_reconstruction": approximate()}


def adaptive():
    def certified(observed, answer):
        possible = {a & b for a, b in WORLDS
                    if all((a, b)[q] == v for q, v in observed.items())}
        return possible == {answer}

    rows = []
    for a, b in WORLDS:
        observed = {0: box((a, b), 0)}
        transcript = str(observed[0])
        if observed[0]:
            observed[1] = box((a, b), 1)
            transcript += "1" + str(observed[1])  # paid evidence request followed by answer
        verdict = int(all(observed.values()))
        require(verdict == (a & b) and certified(observed, verdict), "invalid adaptive certificate")
        require(not certified(observed, 1 - verdict) and not certified({}, verdict), "checker too weak")
        rows.append({"case": [a, b], "transcript": transcript, "bit_cost": len(transcript),
                     "authenticated_operands": sorted(observed.items()), "answer": verdict})
    strings = {r["transcript"] for r in rows}
    require(all(not s.startswith(t) for s in strings for t in strings if s != t), "free termination symbol")
    return {"question": "a AND b", "rows": rows, "min_bits": 1, "worst_bits": 3,
            "uniform_four_case_mean_bits": str(Fraction(sum(r["bit_cost"] for r in rows), 4)),
            "direct_oracle_verdict_bits": 1, "direct_verdict_correct_of_4": sum(box((a & b,), 0) == (a & b) for a, b in WORLDS),
            "bare_verdicts_passing_operand_certificate_of_4": sum(certified({}, a & b) for a, b in WORLDS)}


def reflection():
    rows = []
    for food_value, effort in product((2, 5), (1, 4)):
        # The participant's chosen local policy includes a stay-in-bed tie break.
        quick = "get_up" if food_value > 0 else "stay"
        note = effort
        reconsidered = "get_up" if food_value - effort > 0 else "stay"
        later_with_note = "get_up" if food_value - note > 0 else "stay"
        require(later_with_note == reconsidered, "notebook retention")
        rows.append({"personal_food_value": food_value, "personal_effort": effort, "salient_action": quick,
                     "after_comparing": reconsidered, "delayed_with_note": later_with_note,
                     "delayed_after_cost_forgotten_no_note": quick})
    return {"cases": rows, "interpersonal_messages": 0, "notebook_bits_to_select_one_of_two_costs": 1,
            "actions_changed_of_4": sum(r["salient_action"] != r["after_comparing"] for r in rows)}


def silent():
    rows = []
    for truth in TABLE:
        quiet = [predict(TABLE, {0: truth[0], 1: truth[1]}, q) for q in range(3)]
        wrong = [1 - truth[q] for q in range(3)]
        rows.append({"profile": truth, "competent_transcript": "", "untrained_transcript": "",
                     "quiet_local_answers": quiet, "untrained_answers": [predict(TABLE, {}, q) for q in range(3)],
                     "fluent_received_labels": wrong})
    quiet_correct = sum(sum(x == y for x, y in zip(r["quiet_local_answers"], r["profile"])) for r in rows)
    wrong_correct = sum(sum(x == y for x, y in zip(r["fluent_received_labels"], r["profile"])) for r in rows)
    require((quiet_correct, wrong_correct) == (12, 0), "sharing or silence misclassified")
    return {"rows": rows, "prior_independent_bits_for_competent_actor": 2, "interpersonal_bits_for_quiet_actor": 0,
            "interpersonal_bits_for_fluent_actor": 3, "quiet_correct_of_12": quiet_correct,
            "fluent_correct_of_12": wrong_correct, "outside_observable_transcripts_in_silent_pair": 1}


def headline():
    worlds = [(1, 0, 0), (1, 0, 1), (1, 1, 1)]  # benchmark, documented transfer, external outcome
    headings = [("improved",)] * len(worlds)
    qualified = [("improved", bridge) for _, bridge, _ in worlds]
    questions = ["benchmark", "external_warrant_documented", "external_outcome"]
    bare = audit_reports(headings, worlds, questions)
    fixed = audit_reports(qualified, worlds, questions)
    require(fixed["exact_questions"] == questions[:2], "qualification incorrectly decides external outcome")
    return {"cases_in_id_order": worlds, "source_scope_tags": ["benchmark_only", "benchmark_only", "bridge_checked"],
            "same_headline": "improved", "headline_wire_bits_with_binary_benchmark_alphabet": 1,
            "qualification_supplement_bits": 1, "after_headline": bare, "after_scope_tag": fixed,
            "first_distinct_scope_witness": [0, 2], "residual_external_truth_witness": [0, 1]}


def correction():
    controls = {"open": (1, 1, 1), "desk_denied_access": (0, 1, 1),
                "desk_inverts_reference": (1, 0, 1), "desk_lacks_authority": (1, 1, 0)}
    rows = {}
    for label, (readable, aligned, mandate) in controls.items():
        outcomes = []
        for prior, truth in WORLDS:
            retained = box((truth,), 0)
            decoded = (retained if aligned else 1 - retained) if readable else None
            final = decoded if mandate and decoded is not None else prior
            outcomes.append({"prior": prior, "truth": truth, "retained_by_witness": retained, "desk_read": decoded,
                             "final_ledger": final, "corrected": prior != truth and final == truth,
                             "corrupted": prior == truth and final != truth})
        rows[label] = {"controls_read_align_authorize": [readable, aligned, mandate], "case_rows": outcomes,
                       "fixed_initial_errors_of_2": sum(o["corrected"] for o in outcomes),
                       "introduced_errors_on_initially_correct_of_2": sum(o["corrupted"] for o in outcomes),
                       "source_to_witness_bits": 1, "witness_to_desk_bits": readable,
                       "desk_correct_reads_of_4": sum(o["desk_read"] == o["truth"] for o in outcomes)}
    require([r["fixed_initial_errors_of_2"] for r in rows.values()] == [2, 0, 0, 0],
            "institution correction gate")
    return {"rows": rows, "individual_repairs": {fault: "open" for fault in controls if fault != "open"}}


def group_controls():
    rows = []
    for n in COUNTS:
        configurations = {
            "complementary_private": ([(0, 0), (n - 1, 1)], None),
            "complementary_legal_handoff": ([(0, 0), (n - 1, 1)], 1),
            "redundant_plus_complementary": ([(i, 0) for i in range(n)] + [(n - 1, 1)], 1),
            "common_blind_spot": ([(i, 0) for i in range(n)], 0)}
        for label, (grants, handoff) in configurations.items():
            pooled, desk = [], []
            for truth in TABLE:
                local = [{} for _ in range(n)]
                for recipient, q in grants:
                    local[recipient][q] = box(truth, q)
                if handoff is not None:
                    local[0][handoff] = local[-1][handoff]
                pooled.append(tuple(tuple(sorted(r.items())) for r in local))
                desk.append(tuple(sorted(local[0].items())))
            rows.append({"n": n, "scenario": label, "source_bits": len(grants), "handoff_bits": int(handoff is not None),
                         "retained_member_bits": [len(r) for r in pooled[0]],
                         "pooled": observation_summary(pooled), "actual_desk": observation_summary(desk)})
        for label in ("opposite_local_dictionary", "calibrated_last_dictionary", "one_mistaken_report",
                      "common_mistake"):
            outcomes = []
            for a, b in WORLDS:
                reads = [box((a, b), 0) for i in range(n)]
                sent = [bit ^ int(i == n - 1 or label == "common_mistake") for i, bit in enumerate(reads)]
                canonical = [bit ^ int(i == n - 1 and label == "calibrated_last_dictionary")
                             for i, bit in enumerate(sent)]
                ones = sum(canonical)
                vote = None if 2 * ones == n else int(2 * ones > n)
                outcomes.append({"case": [a, b], "oracle_replies": reads, "quoted_bits": sent,
                                 "interpreted_bits": canonical, "vote": vote,
                                 "agreed": len(set(canonical)) == 1, "vote_correct": vote == a})
            rows.append({"n": n, "scenario": label, "rows": outcomes, "source_bits": n, "to_chair_bits": n - 1,
                         "one_time_orientation_tag_bits": int(label == "calibrated_last_dictionary"),
                         "agreements_of_4": sum(r["agreed"] for r in outcomes),
                         "correct_votes_of_4": sum(r["vote_correct"] for r in outcomes)})
    return rows


def boundary():
    qnames = ["a", "b", "xor"]
    raw = [w[0] for w in WORLDS]
    recoded = ["red" if a else "blue" for a in raw]
    reworded = ["right" if a else "left" for a in raw]
    original = audit_reports(raw, TABLE, qnames)
    equivalent = audit_reports(recoded, TABLE, qnames)
    alternate = audit_reports(reworded, TABLE, qnames)
    require(original == equivalent == alternate, "supplied bijection failed")
    # A word addresses a side in each actor's local frame.
    frames = [(side, orientation, side ^ orientation) for side, orientation in WORLDS]
    words = [word for side, orientation, word in frames]
    uncalibrated = audit_reports(words, [(side,) for side, _, _ in frames], ["room_side"])
    calibrated = [word ^ orientation for side, orientation, word in frames]
    require(all(room_side == item[0] for room_side, item in zip(calibrated, frames)), "frame repair")
    duplicates = audit_reports(WORLDS, [(a, a, b, a ^ b) for a, b in WORLDS], ["a", "a_again", "b", "xor"])
    nonrecoverable = sum(any(f[raw[i]] != f[raw[j]] for i, j in [(0, 1), (2, 3)])
                         for f in product(range(2), repeat=2))
    require(nonrecoverable == 0, "postprocessing split equal inputs")
    return {"empty_case_carrier": audit_reports([], [], ["q"]), "singleton": audit_reports([0], [(1,)], ["q"]),
            "empty_question_family": audit_reports([0, 0], [(), ()], []), "duplicate_questions": duplicates,
            "constant_report_constant_task": audit_reports([0, 0], [(1,), (1,)], ["one"]),
            "full_scope": audit_reports(WORLDS, TABLE, qnames), "bijective_and_reworded": equivalent,
            "word_maps_zero_one": [[0, 1], ["blue", "red"], ["left", "right"]],
            "same_word_different_reference": {"rows_side_orientation_word": frames, "bare_word": uncalibrated,
                                              "orientation_supplied_correct_of_4": 4},
            "postprocess": {"binary_deterministic_functions": 4, "splitting_a_collapsed_pair": nonrecoverable},
            "incomparable_reports": {"a_report_loses_b": [0, 1], "b_report_loses_a": [0, 2],
                                     "join": observation_summary(WORLDS)},
            "scope_extension": {"old_question_a": original["exact_questions"],
                                "new_independent_bit_c": audit_reports([w[:2] for w in product(range(2), repeat=3)],
                                                                       [(w[2],) for w in product(range(2), repeat=3)], ["c"])}}


def distributed_action():
    rows = []
    for n in COUNTS:
        traces = []
        for a, b in WORLDS:
            # Private deposit ports; the authorized actuator has no oracle access.
            left = box((a, b), 0)
            right = box((a, b), 1)
            permit = left ^ right
            traces.append({"case": [a, b], "signed_ports_with_granted_origin": [[0, left], [n - 1, right]],
                           "actuated": permit, "correct": permit == (a ^ b)})
        member_summaries = [observation_summary([w[0] for w in WORLDS]),
                            observation_summary([w[1] for w in WORLDS])]
        require(all(summary["per_question"][2] == 0 for summary in member_summaries), "standalone parity")
        require(all(r["correct"] for r in traces), "distributed decision")
        rows.append({"n": n, "private_port_deposits": traces, "member_parity_case_answers": [0] * n,
                     "permitted_actuator_correct_of_4": 4, "total_wire_bits_including_source": 4,
                     "longest_dependency_bits": 2, "joint_reread_required_for_replay": True})
    return rows


def generate():
    copy, teaching = copy_and_teaching()
    return {"schema_version": 1, "base_revision": "245a3c538d1235f2f9640addec3c96afbcb653d3",
            "source_sha256": {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                              for p in [PYTHON / "encounters.py", PYTHON / "encounter_learner.py",
                                        PYTHON / "encounter_networks.py"]},
            "experiments": {"01_unopened_box": unopened(), "02_indexed_oracle": indexed(),
                            "03_known_answer": known_answer(), "04_copy_without_application": copy,
                            "05_structured_compression": teaching, "06_missing_distinction": missing(),
                            "07_internal_reflection": reflection(), "08_silent_competence_fluent_error": silent(),
                            "09_headline_transfer": headline(), "10_institutional_correction": correction()},
            "adaptive_evidence": adaptive(), "group_comparisons": comparisons(),
            "group_perturbations": group_controls(), "distributed_authorized_action": distributed_action(),
            "boundary_and_representation": boundary()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true", help="regenerate the source-bound receipt")
    mode.add_argument("--verify", action="store_true", help="replay and compare the receipt (default)")
    args = parser.parse_args()
    receipt = generate()
    data = (json.dumps(receipt, ensure_ascii=True, indent=1) + "\n").encode("ascii")
    if args.write:
        RECEIPT.parent.mkdir(parents=True, exist_ok=True)
        RECEIPT.write_bytes(data)
    else:
        def no_duplicate_keys(items):
            obj = dict(items)
            require(len(obj) == len(items), "duplicate receipt key")
            return obj
        stored = json.loads(RECEIPT.read_bytes(), object_pairs_hook=no_duplicate_keys)
        require(json.dumps(stored, sort_keys=True) == json.dumps(json.loads(data), sort_keys=True),
                "encounter receipt replay differs")
    print(f"{'Wrote' if args.write else 'Verified'} 10 experiments, "
          f"{len(receipt['group_comparisons']['rows'])} matched group protocols x 4 cases, "
          f"{len(receipt['group_perturbations'])} group controls, adaptive evidence and representation checks.")


if __name__ == "__main__":
    main()
