"""Verification suite for the combined `glm/` + `genesis_original/` + `cosmos/` artifacts."""

from __future__ import annotations

import json
import re
import unittest
from fractions import Fraction
from pathlib import Path

import combined

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent
COMBINED_LEAN = HERE / "Combined.lean"
SOLVER_RUN = HERE / "solver_run.json"
COMBINED_SPEC = HERE / "combined_spec.md"
README = HERE / "README.md"
BALLOT = HERE / "BALLOT_RESOLUTION.md"


def strip_lean_comments(text: str, *, preserve_strings: bool = False) -> str:
    """Strip nested `/- ... -/` block comments and `-- ...` line comments, respecting Lean string literals."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_string = False
    while i < n:
        if depth > 0:
            if text[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif text[i : i + 2] == "-/":
                depth -= 1
                if depth == 0:
                    out.append(" ")
                i += 2
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
            continue
        if in_string:
            if text[i] == "\\":
                if preserve_strings:
                    out.append(text[i : i + 2])
                i += 2 if i + 1 < n else 1
                continue
            if text[i] == '"':
                in_string = False
                out.append('"')
                i += 1
                continue
            if preserve_strings:
                out.append(text[i])
            i += 1
            continue
        if text[i : i + 3] == "'\"'":
            out.append(text[i : i + 3])
            i += 3
            continue
        if text[i : i + 4] == "'\\\"'":
            out.append(text[i : i + 4])
            i += 4
            continue
        if text[i] == '"':
            in_string = True
            out.append('"')
            i += 1
            continue
        if text[i : i + 2] == "/-":
            depth += 1
            i += 2
            continue
        if text[i : i + 2] == "--":
            nl = text.find("\n", i)
            if nl == -1:
                break
            i = nl
            continue
        out.append(text[i])
        i += 1
    return "".join(out)


def extract_namespace_declarations(lean_text: str) -> dict[str, set[str]]:
    """Extract top-level declarations scoped to each `Combined.*` namespace."""
    result: dict[str, set[str]] = {
        "Combined.GLM": set(),
        "Combined.GenesisOriginal": set(),
        "Combined.Cosmos": set(),
        "Combined.Bridge": set(),
    }
    current_ns = None
    decl_pat = re.compile(
        r"^(?:private\s+|@\[[^\]]+\]\s+)*(?:def|theorem|structure|abbrev|inductive)\s+([^\s(:{]+)"
    )
    code_only = strip_lean_comments(lean_text, preserve_strings=True)
    for line in code_only.splitlines():
        stripped = line.strip()
        if stripped.startswith("namespace Combined."):
            ns = stripped.split()[1]
            if ns in result:
                current_ns = ns
            continue
        if current_ns and stripped == f"end {current_ns}":
            current_ns = None
            continue
        if current_ns:
            m = decl_pat.match(stripped)
            if m:
                result[current_ns].add(m.group(1))
    return result


def extract_scoped_declarations(lean_text: str, root_namespace: str) -> list[str]:
    """Extract all declarations inside `root_namespace`, preserving nested namespace prefixes."""
    code_only = strip_lean_comments(lean_text, preserve_strings=True)
    decl_pat = re.compile(
        r"^(?:private\s+|protected\s+|noncomputable\s+|@\[[^\]]+\]\s+)*"
        r"(?:def|theorem|lemma|structure|abbrev|inductive|class|opaque|axiom)\s+([^\s(:{]+)"
    )
    ns_stack: list[str] = []
    decls: list[str] = []
    for line in code_only.splitlines():
        stripped = line.strip()
        if stripped.startswith("namespace "):
            parts = stripped.split()
            if len(parts) >= 2:
                ns_stack.append(parts[1])
            continue
        if stripped.startswith("end "):
            parts = stripped.split()
            if len(parts) == 2 and ns_stack and ns_stack[-1] == parts[1]:
                ns_stack.pop()
            continue
        if ns_stack and ns_stack[0] == root_namespace:
            m = decl_pat.match(stripped)
            if m:
                rel_ns = ns_stack[1:]
                decls.append(".".join(rel_ns + [m.group(1)]))
    return decls


def count_anonymous_declarations(lean_text: str, root_namespace: str) -> dict[str, int]:
    """Count `instance` and `example` declarations inside `root_namespace`."""
    code_only = strip_lean_comments(lean_text, preserve_strings=True)
    anon_pat = re.compile(
        r"^(?:private\s+|protected\s+|noncomputable\s+|@\[[^\]]+\]\s+)*(instance|example)\b"
    )
    ns_stack: list[str] = []
    counts = {"instance": 0, "example": 0}
    for line in code_only.splitlines():
        stripped = line.strip()
        if stripped.startswith("namespace "):
            parts = stripped.split()
            if len(parts) >= 2:
                ns_stack.append(parts[1])
            continue
        if stripped.startswith("end "):
            parts = stripped.split()
            if len(parts) == 2 and ns_stack and ns_stack[-1] == parts[1]:
                ns_stack.pop()
            continue
        if ns_stack and ns_stack[0] == root_namespace:
            m = anon_pat.match(stripped)
            if m:
                counts[m.group(1)] += 1
    return counts


def rehash_tape(tape: dict) -> dict:
    """Recompute prev_step_hash/step_hash after mutating a tape for targeted negative tests."""
    prev_hash = None
    for st in tape["steps"]:
        st["prev_step_hash"] = prev_hash
        st.pop("step_hash", None)
        st["step_hash"] = combined.compute_step_hash(st)
        prev_hash = st["step_hash"]
    return tape


class CombinedLeanDeclarationTests(unittest.TestCase):
    def test_all_declared_links_exist_in_scoped_namespaces(self):
        text = COMBINED_LEAN.read_text(encoding="utf-8")
        ns_decls = extract_namespace_declarations(text)
        for ns, names in combined.DECLARATION_LINKS:
            self.assertIn(ns, ns_decls)
            for name in names:
                with self.subTest(namespace=ns, declaration=name):
                    self.assertIn(name, ns_decls[ns])

    def test_no_sorry_or_custom_axioms_in_combined_lean(self):
        text = COMBINED_LEAN.read_text(encoding="utf-8")
        code_only = strip_lean_comments(text)
        self.assertNotRegex(code_only, r"\bsorry\b")
        self.assertNotRegex(code_only, r"(?m)^\s*axiom\s+")

    def test_zero_erasure_parity_all_source_declarations_in_combined(self):
        combined_text = COMBINED_LEAN.read_text(encoding="utf-8")
        mapping = (
            (PARENT / "glm" / "jeremys_insanity.lean", "JeremyInsanity", "Combined.GLM", 61, {"instance": 0, "example": 3}),
            (PARENT / "genesis_original" / "jeremys_insanity.lean", "JeremysInsanity", "Combined.GenesisOriginal", 325, {"instance": 1, "example": 0}),
            (PARENT / "cosmos" / "cosmos.lean", "CompressedCosmos", "Combined.Cosmos", 19, {"instance": 0, "example": 0}),
        )
        for src_path, src_ns, comb_ns, expected_count, expected_anon in mapping:
            src_text = src_path.read_text(encoding="utf-8")
            src_decls = extract_scoped_declarations(src_text, src_ns)
            comb_decls = extract_scoped_declarations(combined_text, comb_ns)
            src_anon = count_anonymous_declarations(src_text, src_ns)
            comb_anon = count_anonymous_declarations(combined_text, comb_ns)
            with self.subTest(source=str(src_path.name), target=comb_ns):
                self.assertEqual(len(src_decls), len(set(src_decls)))
                self.assertEqual(len(src_decls), expected_count)
                self.assertEqual(set(src_decls), set(comb_decls))
                self.assertEqual(src_anon, expected_anon)
                self.assertEqual(src_anon, comb_anon)

    def test_strip_lean_comments_handles_strings_with_comment_markers_and_sorry(self):
        # String literal containing "/-" must not hide a trailing real sorry
        src_with_block_in_str = 'def msg : String := "/- not a comment"\ntheorem bad : False := sorry\n'
        self.assertRegex(strip_lean_comments(src_with_block_in_str), r"\bsorry\b")

        # String literal containing "--" must not hide a trailing sorry on the same line
        src_with_line_in_str = 'def msg : String := "--" ; theorem bad : False := sorry\n'
        self.assertRegex(strip_lean_comments(src_with_line_in_str), r"\bsorry\b")

        # Escaped quote inside string literal before "/-" must not break string tracking
        src_with_escaped_quote = 'def msg : String := "a \\" /- b"\ntheorem bad : False := sorry\n'
        self.assertRegex(strip_lean_comments(src_with_escaped_quote), r"\bsorry\b")

        # String literal containing "sorry" must not produce a false-positive sorry match
        src_with_sorry_str = 'def msg : String := "sorry"\n/- real comment sorry -/\n-- line sorry\ntheorem ok : True := trivial\n'
        self.assertNotRegex(strip_lean_comments(src_with_sorry_str), r"\bsorry\b")

        # Unmatched quote inside a real comment must not eat code after the comment
        src_quote_in_comment = '/- comment with " quote -/\ntheorem bad : False := sorry\n'
        self.assertRegex(strip_lean_comments(src_quote_in_comment), r"\bsorry\b")

        # Block comment between tokens or across lines must not merge tokens or line starts
        src_token_boundary = "theorem bad : False := sorry/- c -/x\n"
        self.assertRegex(strip_lean_comments(src_token_boundary), r"\bsorry\b")
        src_multiline_axiom = "def ok : Nat := 1 /- multi\nline -/axiom bad : False\n"
        self.assertRegex(strip_lean_comments(src_multiline_axiom), r"(?m)^\s*axiom\s+")


class CombinedPythonWitnessTests(unittest.TestCase):
    def test_combined_report_integrates_all_three_folders(self):
        report = combined.combined_report()
        self.assertEqual(report["authority_effect"], "None")

        # 0. Exact cochain progression across X0..X4
        cochain = report["cochain"]
        self.assertEqual((cochain["X0"]["phi_1"], cochain["X0"]["gamma_2"], cochain["X0"]["branch"]), ("7/1", "6/1", "ActiveClosureFailure"))
        self.assertEqual((cochain["X1"]["phi_1"], cochain["X1"]["gamma_2"], cochain["X1"]["branch"]), ("5/1", "0/1", "ClosedResidual"))
        self.assertEqual((cochain["X2"]["phi_1"], cochain["X2"]["gamma_2"], cochain["X2"]["branch"]), ("3/1", "0/1", "ClosedResidual"))
        self.assertEqual((cochain["X3"]["phi_1"], cochain["X3"]["gamma_2"], cochain["X3"]["branch"]), ("1/1", "0/1", "ClosedResidual"))
        self.assertEqual((cochain["X4"]["phi_1"], cochain["X4"]["gamma_2"], cochain["X4"]["branch"]), ("0/1", "0/1", "Exact"))

        # 1. GLM checks
        frugal = report["glm"]["frugal_table"]
        self.assertEqual([r["U"] for r in frugal[:7]], [1, 1, 2, 5, 12, 27, 58])
        self.assertEqual(frugal[-1]["U"], 503)
        greedy = report["glm"]["greedy_table"]
        self.assertEqual([r["S"] for r in greedy], [0, 1, 2, 4, 16])
        self.assertEqual([r["U"] for r in greedy[:4]], [1, 1, 2, 12])
        self.assertTrue(report["glm"]["frugal_laws"]["valid_universe"])
        self.assertTrue(report["glm"]["frugal_laws"]["u_min_frugal_ok"])
        self.assertTrue(report["glm"]["greedy_laws"]["valid_universe"])
        self.assertTrue(report["glm"]["greedy_laws"]["u_min_frugal_ok"])
        self.assertTrue(report["glm"]["three_way_counterexample"]["violates_lift_cap"])
        self.assertTrue(report["glm"]["diagonal_s2"]["missed_by_all"])

        # 2. GenesisOriginal checks (16-link chain + OWE-05)
        steps = report["genesis_original"]["chain_steps"]
        self.assertEqual(len(steps), 16)
        by_id = {s["id"]: s["value"] for s in steps}
        self.assertTrue(by_id["quotient"]["blocked"])
        self.assertEqual(len(by_id["receipt_split"]["pairs"]), 36)
        owe = report["genesis_original"]["owe05"]
        self.assertEqual(owe["byte_only"]["status"], "blocked")
        self.assertEqual(owe["supplied"]["status"], "resolved")
        self.assertFalse(owe["derived_from_bytes"])

        # 3. Cosmos checks (fresh + preserved kills)
        cos = report["cosmos"]
        self.assertTrue(cos["g14_example"])
        self.assertEqual(cos["g21_chsh"], 4)
        self.assertTrue(cos["g22_holds"])
        self.assertFalse(cos["refused_ceiling_n100"])
        self.assertFalse(cos["g06_sheets_agree"])
        self.assertFalse(cos["g23_same_as_g22"])
        self.assertFalse(cos["g39_records_agree"])

        # 4. Cross-folder bridges
        self.assertTrue(report["bridge"]["unbounded_list_bypass"]["bypasses_cap_id"])
        self.assertTrue(report["bridge"]["off_image_retract_gap"]["glm_fabricates_old_glyph"])

    def test_cochain_complex_d1_d0_zero_and_primal_dual_negative_control(self):
        self.assertTrue(combined.verify_d1_d0_zero())
        omega_x0, alpha_x0, y_x0 = combined.LOOP_COCHAIN_STATES["X0"]
        # Violating dual circulation condition d0*y = 0 must raise ValueError
        bad_y = (Fraction(1, 1), Fraction(0, 1)) + y_x0[2:]
        with self.assertRaises(ValueError):
            combined.verify_cochain_state(omega_x0, alpha_x0, bad_y)
        # Suboptimal dual witness (primal != dual) must raise ValueError
        zero_y = tuple(Fraction(0, 1) for _ in range(7))
        with self.assertRaises(ValueError):
            combined.verify_cochain_state(omega_x0, alpha_x0, zero_y)

    def test_negative_controls_on_glm_and_capacity(self):
        bad_cap = combined.glm_verify_schedule_laws([0, 3])
        self.assertFalse(bad_cap["cap_ok"])
        self.assertFalse(bad_cap["valid_universe"])
        bad_floor = combined.glm_verify_schedule_laws([0, 1, 1])
        self.assertFalse(bad_floor["floor_ok"])
        with self.assertRaises(ValueError):
            combined.glm_diagonal_witness(0, [()])


class SolverTapeAndHygieneTests(unittest.TestCase):
    def test_solver_run_json_passes_exact_verifier(self):
        tape = json.loads(SOLVER_RUN.read_text(encoding="utf-8"))
        res = combined.verify_solver_tape(tape)
        self.assertTrue(res["ok"], msg=f"Solver tape errors: {res['errors']}")
        self.assertEqual(res["final_phi1"], "0/1")
        self.assertEqual(res["final_gamma2"], "0/1")
        self.assertEqual(res["terminal_status"], "Terminalized")

    def test_combined_spec_json_matches_solver_run_json(self):
        tape_obj = json.loads(SOLVER_RUN.read_text(encoding="utf-8"))
        spec_text = COMBINED_SPEC.read_text(encoding="utf-8")
        match = re.search(r"```json\s*(\{.*?\})\s*```", spec_text, flags=re.DOTALL)
        self.assertIsNotNone(match, msg="Missing JSON block in combined_spec.md")
        spec_obj = json.loads(match.group(1))
        self.assertEqual(spec_obj, tape_obj)
        for doc in (COMBINED_SPEC, README, SOLVER_RUN):
            self.assertNotRegex(doc.read_text(encoding="utf-8"), r"\btask-[0-9]+\b")

    def test_solver_verifier_rejects_hostile_mutations(self):
        base = json.loads(SOLVER_RUN.read_text(encoding="utf-8"))

        # 1. Float phi_1 rejected
        bad_float = json.loads(json.dumps(base))
        bad_float["steps"][0]["phi_1"] = 0.0
        self.assertFalse(combined.verify_solver_tape(bad_float)["ok"])

        # 2. T with gamma_2 > 0 rejected
        bad_curl_t = json.loads(json.dumps(base))
        bad_curl_t["steps"][-1]["gamma_2"] = "1/1"
        rehash_tape(bad_curl_t)
        self.assertFalse(combined.verify_solver_tape(bad_curl_t)["ok"])

        # 3. C lowering phi_1 (scope laundering) rejected
        bad_c_drop = json.loads(json.dumps(base))
        bad_c_drop["steps"][5]["phi_1"] = "1/1"
        rehash_tape(bad_c_drop)
        self.assertFalse(combined.verify_solver_tape(bad_c_drop)["ok"])

        # 4. I mutating state or phi_1 rejected
        bad_i_state = json.loads(json.dumps(base))
        bad_i_state["steps"][1]["after_state"] = "mutated_state"
        rehash_tape(bad_i_state)
        self.assertFalse(combined.verify_solver_tape(bad_i_state)["ok"])

        # 5. D with empty loss_ledger ({"dropped_items": 0, "items": []}) rejected
        bad_d_ledger = json.loads(json.dumps(base))
        bad_d_ledger["steps"][13]["loss_ledger"] = {"dropped_items": 0, "items": []}
        rehash_tape(bad_d_ledger)
        self.assertFalse(combined.verify_solver_tape(bad_d_ledger)["ok"])

        # 6. Lambda missing F_bullet or incomplete 9-bit gate rejected
        bad_lambda = json.loads(json.dumps(base))
        del bad_lambda["steps"][4]["witness"]["F_bullet"]
        rehash_tape(bad_lambda)
        self.assertFalse(combined.verify_solver_tape(bad_lambda)["ok"])

        # 7. Tampered n-grams or episodes rejected
        bad_ngrams = json.loads(json.dumps(base))
        bad_ngrams["motifs_ngrams_1_to_6"] = {"C I R": 4}
        self.assertFalse(combined.verify_solver_tape(bad_ngrams)["ok"])

        bad_ep = json.loads(json.dumps(base))
        bad_ep["episodes"][0]["terminal_phi1"] = "0/1"
        self.assertFalse(combined.verify_solver_tape(bad_ep)["ok"])

        # 8. Budget limits enforced
        self.assertFalse(combined.verify_solver_tape(base, max_steps=18)["ok"])
        self.assertFalse(combined.verify_solver_tape(base, max_lifts=1)["ok"])

        # 9. State continuity across consecutive steps enforced
        bad_continuity = json.loads(json.dumps(base))
        bad_continuity["steps"][5]["before_state"] = "discontinuous_state"
        rehash_tape(bad_continuity)
        self.assertFalse(combined.verify_solver_tape(bad_continuity)["ok"])

        # 10. Witness Dominance & episode resolution semantics enforced
        bad_ep_resolved_phi1 = json.loads(json.dumps(base))
        bad_ep_resolved_phi1["episodes"][0]["status"] = "Resolved"
        self.assertFalse(combined.verify_solver_tape(bad_ep_resolved_phi1)["ok"])

        bad_ep_terminalized_no_t = json.loads(json.dumps(base))
        bad_ep_terminalized_no_t["episodes"][0]["status"] = "Terminalized"
        self.assertFalse(combined.verify_solver_tape(bad_ep_terminalized_no_t)["ok"])

        # Terminalized episode with gamma_2 > 0 rejected
        bad_ep_term_gamma = json.loads(json.dumps(base))
        bad_ep_term_gamma["steps"][18]["gamma_2"] = "1/1"
        bad_ep_term_gamma["episodes"][3]["terminal_gamma2"] = "1/1"
        rehash_tape(bad_ep_term_gamma)
        self.assertFalse(combined.verify_solver_tape(bad_ep_term_gamma)["ok"])

        # 11. Non-empty witness required on I and R steps
        for seq_idx in (1, 2):
            for empty_w in ({}, "", None):
                bad_empty_w = json.loads(json.dumps(base))
                bad_empty_w["steps"][seq_idx]["witness"] = empty_w
                rehash_tape(bad_empty_w)
                self.assertFalse(combined.verify_solver_tape(bad_empty_w)["ok"])

        # 12. Cochain replay on witness with omega + dual_y enforced
        bad_cochain_dual = json.loads(json.dumps(base))
        bad_cochain_dual["steps"][0]["witness"]["dual_y"][0] = "0/1"
        rehash_tape(bad_cochain_dual)
        self.assertFalse(combined.verify_solver_tape(bad_cochain_dual)["ok"])

        bad_cochain_phi1 = json.loads(json.dumps(base))
        bad_cochain_phi1["steps"][5]["witness"]["omega"] = ["0/1"] * 7
        bad_cochain_phi1["steps"][5]["witness"]["dual_y"] = ["0/1"] * 7
        rehash_tape(bad_cochain_phi1)
        self.assertFalse(combined.verify_solver_tape(bad_cochain_phi1)["ok"])

        # 13. Partial cochain witness ("omega" without "dual_y" or "branch" without both) rejected
        bad_partial_cochain = json.loads(json.dumps(base))
        del bad_partial_cochain["steps"][0]["witness"]["dual_y"]
        rehash_tape(bad_partial_cochain)
        self.assertFalse(combined.verify_solver_tape(bad_partial_cochain)["ok"])

        bad_partial_branch = json.loads(json.dumps(base))
        bad_partial_branch["steps"][1]["witness"]["branch"] = "Exact"
        rehash_tape(bad_partial_branch)
        self.assertFalse(combined.verify_solver_tape(bad_partial_branch)["ok"])

        # 14. M-absorbing rule: M followed by E without C/Lambda/T restart rejected
        bad_m_absorb = json.loads(json.dumps(base))
        bad_m_absorb["steps"][16] = {
            **bad_m_absorb["steps"][16],
            "letter": "M",
            "after_state": bad_m_absorb["steps"][16]["before_state"],
            "refusal_reason": "REFUSED_OPEN_OBSTRUCTION",
            "witness": {"reason": "test"},
        }
        bad_m_absorb["steps"][17]["before_state"] = bad_m_absorb["steps"][16]["after_state"]
        bad_m_absorb["ddc_word"] = " ".join(st["letter"] for st in bad_m_absorb["steps"])
        bad_m_absorb["episodes"][3]["ddc_word"] = " ".join(st["letter"] for st in bad_m_absorb["steps"][14:])
        bad_m_absorb["motifs_ngrams_1_to_6"] = combined.compute_ngrams_1_to_6([st["letter"] for st in bad_m_absorb["steps"]])
        rehash_tape(bad_m_absorb)
        self.assertFalse(combined.verify_solver_tape(bad_m_absorb)["ok"])

        # 15. Non-null refusal_reason on non-M step, bad outcome/actor, bogus loss_ledger, empty E/T witness, Open on T
        bad_refusal = json.loads(json.dumps(base))
        bad_refusal["steps"][0]["refusal_reason"] = "REFUSED_INVALID_WITNESS"
        rehash_tape(bad_refusal)
        self.assertFalse(combined.verify_solver_tape(bad_refusal)["ok"])

        bad_outcome = json.loads(json.dumps(base))
        bad_outcome["steps"][17]["outcome"] = "RefusedToExecute"
        rehash_tape(bad_outcome)
        self.assertFalse(combined.verify_solver_tape(bad_outcome)["ok"])

        bad_actor = json.loads(json.dumps(base))
        bad_actor["steps"][0]["actor"] = "   "
        rehash_tape(bad_actor)
        self.assertFalse(combined.verify_solver_tape(bad_actor)["ok"])

        bad_ledger = json.loads(json.dumps(base))
        bad_ledger["steps"][17]["loss_ledger"] = {"dropped_items": 0, "items": []}
        rehash_tape(bad_ledger)
        self.assertFalse(combined.verify_solver_tape(bad_ledger)["ok"])

        for seq_idx in (17, 18):
            bad_et_w = json.loads(json.dumps(base))
            bad_et_w["steps"][seq_idx]["witness"] = {}
            rehash_tape(bad_et_w)
            self.assertFalse(combined.verify_solver_tape(bad_et_w)["ok"])

        bad_open_status = json.loads(json.dumps(base))
        bad_open_status["terminal_status"] = "Open"
        self.assertFalse(combined.verify_solver_tape(bad_open_status)["ok"])

    def test_source_inventory_completeness_across_three_folders(self):
        spec_text = COMBINED_SPEC.read_text(encoding="utf-8")
        for folder in ("glm", "genesis_original", "cosmos"):
            for path in (PARENT / folder).iterdir():
                if path.is_file():
                    with self.subTest(folder=folder, file=path.name):
                        self.assertIn(path.name, spec_text)

    def test_prose_claim_hygiene_and_terms_discipline(self):
        forbidden_hype = (
            "proves",
            "guarantees",
            "mathematically verifies",
            "fundamentally",
            "true intelligence",
            "impossible",
            "universal",
            "flawless",
            "perfectly",
            "clearly",
            "obviously",
            "simply",
            "merely",
            "weaponized",
        )
        banned_terms_substitutes = (
            "admission",
            "admissions",
            "presupposition",
            "presuppositions",
            "known condition",
            "known conditions",
            "first principles",
            "transcendental",
            "certainty",
            "knowledge",
        )
        for doc in (COMBINED_SPEC, README, SOLVER_RUN, BALLOT):
            text = doc.read_text(encoding="utf-8")
            lower = text.lower()
            self.assertIn("authority", lower)
            for word in forbidden_hype + banned_terms_substitutes:
                with self.subTest(doc=doc.name, forbidden_word=word):
                    self.assertNotRegex(lower, rf"\b{re.escape(word)}\b")
        for doc in (COMBINED_SPEC, README, BALLOT):
            self.assertIn("authorityeffect: none", doc.read_text(encoding="utf-8").lower())


if __name__ == "__main__":
    unittest.main()
