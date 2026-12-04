"""Unit, CLI determinism, negative-control, and monograph-gate tests for M4.

Strictly obeys zero-float, zero-true-division (/), zero-assert, zero-tempfile,
and Claim Hygiene / terms rules enforced by test_computation_road.py.
"""

from __future__ import annotations

from fractions import Fraction
import importlib.util
import os
import py_compile
from pathlib import Path
import subprocess
import sys
from typing import Any
import unittest

sys.dont_write_bytecode = True

TESTS_DIR = Path(__file__).resolve().parent
CODE_DIR = TESTS_DIR.parent
PACKAGE_DIR = CODE_DIR.parent
REPO_ROOT = TESTS_DIR.parents[5]

def load_code_module(module_name: str, directory: Path = CODE_DIR) -> Any:
    if module_name in sys.modules:
        return sys.modules[module_name]
    mod_path = directory.joinpath(f"{module_name}.py")
    spec = importlib.util.spec_from_file_location(module_name, str(mod_path))
    if spec is None or spec.loader is None:
        raise ImportError(f"Unable to load {mod_path}")
    module = importlib.util.module_from_spec(spec)
    sys.modules[module_name] = module
    try:
        spec.loader.exec_module(module)
    except Exception:
        sys.modules.pop(module_name, None)
        raise
    return module


def run_py_cli(
    script_path: Path, args: list[str], cwd: Path
) -> subprocess.CompletedProcess[bytes]:
    cmd = [sys.executable, "-B"]
    if sys.flags.optimize:
        cmd.append("-" + "O" * sys.flags.optimize)
    cmd.append(str(script_path))
    cmd.extend(args)
    env = dict(os.environ)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env["PYTHONUTF8"] = "1"
    env["PYTHONIOENCODING"] = "utf-8"
    return subprocess.run(cmd, cwd=str(cwd), env=env, capture_output=True, check=False)


def _all_binary_trees(leaves: list[int]) -> list[Any]:
    n = len(leaves)
    if n == 1:
        return [leaves[0]]
    fixed = leaves[0]
    rest = leaves[1:]
    out: list[Any] = []
    # Iterate all proper subsets of rest containing >= 0 elements so {fixed} U S != all leaves
    limit = (1 << len(rest)) - 1
    for mask in range(limit):
        left_leaves = [fixed] + [rest[idx] for idx in range(len(rest)) if (mask >> idx) & 1]
        right_leaves = [rest[idx] for idx in range(len(rest)) if not ((mask >> idx) & 1)]
        for lt in _all_binary_trees(left_leaves):
            for rt in _all_binary_trees(right_leaves):
                out.append((lt, rt))
    return out


_REPLAY_MOD = load_code_module("signed_tensor_reframing_replay")
_MONO_MOD = load_code_module("check_computation_monograph")
_ROAD_MOD = load_code_module("test_computation_road", TESTS_DIR)
_CACHED_RECEIPT: dict[str, Any] | None = None


def get_cached_receipt() -> dict[str, Any]:
    global _CACHED_RECEIPT
    if _CACHED_RECEIPT is None:
        _CACHED_RECEIPT = _REPLAY_MOD.build_receipt()
    return _CACHED_RECEIPT


class TestOctonionCrossingAndRanks(unittest.TestCase):
    def test_octonion_crossing_identity_and_sign_necessity(self) -> None:
        rec = get_cached_receipt()
        self.assertTrue(rec["all_checks_passed"])
        self.assertEqual(rec["authority_effect"], "None")
        self.assertTrue(rec["zero_float_mode"])
        self.assertEqual(rec["identity_checked_inputs"], 4096)
        self.assertEqual(
            rec["value_counts"],
            {
                "C": {"-1": 224, "0": 3584, "1": 288},
                "R": {"-1": 224, "0": 3584, "1": 288},
                "X": {"0": 4032, "1": 64},
            },
        )
        self.assertEqual(rec["abs_failure_count"], 448)
        self.assertEqual(
            rec["abs_failure_witness"],
            {
                "C": 1,
                "R": -1,
                "X": 0,
                "abs_sum": 2,
                "bits": ["000", "000", "001", "001"],
                "indices": [0, 0, 1, 1],
                "two_X": 0,
            },
        )
        self.assertEqual(_REPLAY_MOD.sigma3(4, 2), -1)
        self.assertEqual(_REPLAY_MOD.sigma3(2, 4), 1)
        sp = rec["single_piece_insufficiency"]
        self.assertTrue(sp["retains_pieces_coefficients_and_rule"])
        self.assertEqual(sp["r_alone_collision"]["shared_R"], 1)
        self.assertNotEqual(sp["r_alone_collision"]["X_a"], sp["r_alone_collision"]["X_b"])
        self.assertEqual(sp["c_alone_collision"]["shared_C"], 1)
        self.assertNotEqual(sp["c_alone_collision"]["X_a"], sp["c_alone_collision"]["X_b"])
        self.assertEqual(sp["wrong_combination_rule_subtraction"]["R_minus_C"], 0)
        self.assertEqual(sp["wrong_combination_rule_subtraction"]["two_X"], 2)

    def test_exact_q_rref_and_split_ranks(self) -> None:
        rec = get_cached_receipt()
        self.assertEqual(
            rec["ranks_over_q"],
            {
                "col": {"C": 8, "R": 64, "X": 64},
                "diag": {"C": 29, "R": 29, "X": 1},
                "row": {"C": 64, "R": 8, "X": 64},
            },
        )
        f2 = rec["f2_rank_collapse"]
        self.assertEqual(f2["X_f2_rank"], 64)
        self.assertEqual(f2["R_mod2_f2_rank"], 8)
        self.assertEqual(f2["C_mod2_f2_rank"], 8)
        self.assertEqual(f2["two_X_mod2_f2_rank"], 0)
        self.assertEqual(f2["R_plus_C_mod2_f2_rank"], 0)
        self.assertEqual(f2["parity_tensor_q_ranks"], {"col": 8, "diag": 8, "row": 8})

        self.assertEqual(rec["nonneg_rank_sum_lower_bound"], 64)
        self.assertEqual(rec["signed_rank_sum"], 16)
        nn = rec["nonneg_rank_obstruction"]
        self.assertEqual(nn["lower_bound"], 64)
        self.assertEqual(nn["signed_rank_sum"], 16)
        self.assertTrue(nn["task"])
        self.assertTrue(nn["comparison_class"])
        self.assertTrue(nn["cost_measure"])

        # Direct test on non-integer rational matrix RREF and frac_div
        mat = [
            [Fraction(1, 2), Fraction(1, 3), Fraction(5, 6)],
            [Fraction(2, 1), Fraction(4, 3), Fraction(10, 3)],
            [Fraction(0, 1), Fraction(1, 5), Fraction(2, 5)],
        ]
        rk, rref = _REPLAY_MOD.exact_q_rref(mat)
        self.assertEqual(rk, 2)
        self.assertEqual(
            rref,
            [
                [Fraction(1, 1), Fraction(0, 1), Fraction(1, 3)],
                [Fraction(0, 1), Fraction(1, 1), Fraction(2, 1)],
                [Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)],
            ],
        )
        self.assertEqual(
            _REPLAY_MOD.frac_div(Fraction(3, 4), Fraction(9, 8)), Fraction(2, 3)
        )
        with self.assertRaises(ZeroDivisionError):
            _REPLAY_MOD.frac_div(Fraction(1, 1), Fraction(0, 1))

    def test_grouped_pieces_lemma2_t1_and_t2(self) -> None:
        g2 = get_cached_receipt()["grouped_pieces_lemma2"]
        self.assertEqual(g2["row_ranks"], [64, 960, 4096])
        self.assertEqual(g2["col_ranks"], [4096, 960, 64])
        self.assertEqual(g2["max_abs_by_i"], [1, 2, 1])
        self.assertEqual(g2["c_row_bits"], [8, 11, 12])
        self.assertEqual(g2["c_col_bits"], [12, 11, 8])
        self.assertEqual(g2["c_sum_bound"], 22)
        self.assertEqual(g2["rho"], {"den": 12, "num": 11})
        self.assertEqual(g2["rho_num"], 11)
        self.assertEqual(g2["rho_den"], 12)
        self.assertTrue(g2["sum_identity_holds"])
        self.assertEqual(g2["t1_lambda3"]["row_ranks"], [8, 64])
        self.assertEqual(g2["t1_lambda3"]["col_ranks"], [64, 8])
        self.assertEqual(g2["t2_lambda6"]["active_parity_inputs_checked"], 262144)


class TestSurroundingNetworksSubsetDPAndCertificates(unittest.TestCase):
    def test_surrounding_network_contractions_and_plan_guards(self) -> None:
        sn = get_cached_receipt()["surrounding_network"]
        k1 = sn["k1_4corner"]
        self.assertEqual(k1["unsplit_scalar"], -64752)
        self.assertEqual(k1["scaled_unsplit_scalar"], -129504)
        self.assertEqual(k1["branch_scalars"], [-74424, -55080])
        self.assertEqual(k1["branch_sum"], -129504)
        self.assertTrue(k1["distinct_branch_trees"])
        self.assertTrue(k1["exact_match"])

        k2 = sn["k2_coupled"]
        self.assertEqual(k2["unsplit_scalar"], 95654408)
        self.assertEqual(k2["scaled_unsplit_scalar"], 382617632)
        self.assertEqual(
            k2["branch_scalars_by_mode"],
            {
                "CC": 195285008,
                "CR": -59323568,
                "RC": -1206272,
                "RR": 247862464,
            },
        )
        self.assertEqual(k2["branch_sum"], 382617632)
        self.assertTrue(k2["distinct_branch_trees"])
        self.assertTrue(k2["exact_match"])

        # Negative controls: incomplete plan and duplicate-summed wire must fail closed
        f0 = _REPLAY_MOD.TensorFactor((0,), {(0,): 1, (1,): 2})
        f1 = _REPLAY_MOD.TensorFactor((0, 1), {(0, 0): 3, (1, 1): 5})
        net = _REPLAY_MOD.TensorNet((2, 2), (f0, f1))
        bad_open_plan = _REPLAY_MOD.PlanSumWire(
            _REPLAY_MOD.PlanMul(_REPLAY_MOD.PlanLeaf(0), _REPLAY_MOD.PlanLeaf(1)), 0
        )
        self.assertFalse(_REPLAY_MOD.check_complete_contraction_plan(net, bad_open_plan))
        with self.assertRaises(ValueError):
            _REPLAY_MOD.eval_plan(net, bad_open_plan)

        bad_early_sum = _REPLAY_MOD.PlanSumWire(
            _REPLAY_MOD.PlanMul(
                _REPLAY_MOD.PlanSumWire(_REPLAY_MOD.PlanLeaf(0), 0),
                _REPLAY_MOD.PlanLeaf(1),
            ),
            1,
        )
        self.assertFalse(_REPLAY_MOD.check_complete_contraction_plan(net, bad_early_sum))

    def test_subset_dp_matches_exhaustive_tree_enumeration(self) -> None:
        # Non-power-of-two edge dimensions (3, 5, 6) on n=5 (105 unordered binary trees)
        edges_5 = [(0, 1, 3), (1, 2, 6), (2, 3, 5), (3, 4, 3), (0, 4, 2), (1, 3, 5)]
        dp_res = _REPLAY_MOD.subset_dp_min_ops_peak(5, edges_5)
        all_t5 = _all_binary_trees([0, 1, 2, 3, 4])
        self.assertEqual(len(all_t5), 105)
        self.assertEqual(dp_res["trees_checked"], 105)

        min_ops = None
        pk_at_min = None
        min_pk = None
        for t in all_t5:
            ok, _, ops, pk = _REPLAY_MOD.eval_tree_ops_and_peak(5, edges_5, t)
            self.assertTrue(ok)
            if min_ops is None or ops < min_ops or (ops == min_ops and pk < pk_at_min):
                min_ops = ops
                pk_at_min = pk
            if min_pk is None or pk < min_pk:
                min_pk = pk
        self.assertEqual(dp_res["min_ops_any_tree"], min_ops)
        self.assertEqual(dp_res["peak_at_min_ops"], pk_at_min)
        self.assertEqual(dp_res["min_peak_any_tree"], min_pk)

    def test_winning_and_losing_families_and_n14_global_dp_spotcheck(self) -> None:
        rec = get_cached_receipt()
        wf = rec["winning_family"]
        self.assertEqual(wf["family_name"], "FramedCrossing8")
        self.assertEqual(len(wf["instances"]), 4)
        by_name = {inst["name"]: inst for inst in wf["instances"]}

        f64 = by_name["FramedCrossing8(64,2,4)"]
        self.assertEqual(f64["verdict"], "SAVING_CERTIFIED")
        self.assertEqual(f64["ledger"]["total_arith_ops"], 2290091010)
        self.assertEqual(f64["ledger"]["peak_memory_entries"], 2097152)
        self.assertEqual(f64["unsplit"]["min_ops_any_tree"], 2751496192)
        self.assertEqual(f64["unsplit"]["min_peak_any_tree"], 4194304)
        self.assertEqual(f64["unsplit"]["trees_checked"], 135135)

        f32_mem = by_name["FramedCrossing8(32,2,2)"]
        self.assertEqual(f32_mem["cost_measure"], "memory")
        self.assertEqual(f32_mem["ledger"]["peak_memory_entries"], 131072)
        self.assertEqual(f32_mem["unsplit"]["min_peak_any_tree"], 524288)
        self.assertEqual(f32_mem["peak_reduction_ratio"], {"den": 1, "num": 4})

        lf = rec["losing_families"]
        self.assertEqual(len(lf["instances"]), 5)
        for inst in lf["instances"]:
            self.assertEqual(inst["verdict"], "SAVING_DISAPPEARS")
            self.assertEqual(inst["outcome"], "overheadDominates")
            if inst["family"] == "SeriesCells":
                self.assertGreaterEqual(inst["params"]["k"], 2)

        # Global subset-DP spot-check on n=14 Ladder2x4 [F, F, F] branch (7,905,853,580,625 trees)
        n14_dp = _REPLAY_MOD.subset_dp_min_ops_peak(
            14, _REPLAY_MOD.ladder_branch_edges(3, [False, False, False])
        )
        self.assertEqual(n14_dp["min_ops_any_tree"], 81952)
        self.assertEqual(n14_dp["min_peak_any_tree"], 2048)
        self.assertEqual(n14_dp["trees_checked"], 7905853580625)

    def test_party_pseudometrics_and_certificates(self) -> None:
        rec = get_cached_receipt()
        pm = rec["party_pseudometric_witnesses"]
        self.assertTrue(pm["zero_diagonal_verified"])
        self.assertTrue(pm["symmetry_verified"])
        self.assertTrue(pm["triangle_inequality_verified"])
        self.assertTrue(pm["bounded_zero_to_one_verified"])
        self.assertFalse(pm["metric_separated"])
        self.assertEqual(
            pm["non_separation_witness"],
            {"dist": {"den": 1, "num": 0}, "u": 0, "v": 1},
        )
        self.assertEqual(pm["distance_matrix"][0][1], {"den": 1, "num": 0})
        self.assertEqual(pm["distance_matrix"][0][2], {"den": 6, "num": 5})
        self.assertEqual(pm["distance_matrix"][0][3], {"den": 2, "num": 1})
        self.assertEqual(pm["distance_matrix"][2][3], {"den": 3, "num": 1})
        self.assertEqual(pm["quotient_classes"], [[0, 1], [2], [3]])
        self.assertEqual(pm["hub_wire_lower_bound"]["row_cut_bits"], 6)
        self.assertEqual(pm["hub_wire_lower_bound"]["diag_partner_cut_bits"], 0)
        self.assertFalse(pm["boundaries"]["lorentzian_or_backreaction_claimed"])
        self.assertFalse(pm["boundaries"]["nonconstructive_spectral_oracle_claimed"])

        certs = rec["certificates"]
        self.assertTrue(certs["all_verified"])
        self.assertTrue(certs["saving_cert"]["verified"])
        self.assertTrue(certs["obstruction_cert"]["verified"])
        self.assertTrue(certs["single_tree_obstruction_cert"]["verified"])
        self.assertTrue(certs["disappearing_saving_cert"]["verified"])
        dyn_nc = certs["terms_scoped_receipts"]["dynamics_separate_negative_control"]
        self.assertFalse(dyn_nc["supplies_terms"])
        self.assertFalse(dyn_nc["verified"])


class TestDer193CompilerCodecAndHadamardCCZ(unittest.TestCase):
    def test_der193_fixtures_compiler_and_bit_codec(self) -> None:
        d = get_cached_receipt()["der193_bridge"]
        x = d["x012"]
        self.assertEqual(
            (x["num_vars"], x["clauses"], x["models"], x["signed_sum"], x["bit_length"]),
            (5, 7, 7, 6, 100),
        )
        self.assertEqual(
            (
                x["cmp029_width3"]["num_vars"],
                x["cmp029_width3"]["clauses"],
                x["cmp029_width3"]["models"],
                x["cmp029_width3"]["bit_length"],
                x["cmp029_width3"]["bit_length_upper_bound"],
            ),
            (6, 10, 7, 136, 181),
        )
        m = d["mixed_counts"]
        self.assertEqual(
            (m["num_vars"], m["clauses"], m["models"], m["signed_sum"], m["bit_length"]),
            (9, 20, 3, -2, 354),
        )
        self.assertEqual(
            (
                m["cmp029_width3"]["num_vars"],
                m["cmp029_width3"]["clauses"],
                m["cmp029_width3"]["models"],
                m["cmp029_width3"]["bit_length"],
                m["cmp029_width3"]["bit_length_upper_bound"],
            ),
            (10, 23, 3, 396, 474),
        )

        # Right-recursive dedup_mono order parity and bit-decoder negative controls
        self.assertEqual(_REPLAY_MOD.dedup_mono([0, 1, 0]), [1, 0])
        valid_bits = _REPLAY_MOD.encode_cnf_bits(3, 4, [[(0, True), (1, False)]])
        self.assertEqual(
            _REPLAY_MOD.decode_cnf_bits(valid_bits), (3, 4, [[(0, True), (1, False)]])
        )
        self.assertIsNone(_REPLAY_MOD.decode_cnf_bits(valid_bits + [False]))
        self.assertIsNone(_REPLAY_MOD.decode_cnf_bits(valid_bits[:-1]))
        self.assertIsNone(_REPLAY_MOD.decode_cnf_bits([True, True]))

    def test_guarded_signed_sum_and_hostile_promise_solver(self) -> None:
        test_polys = [
            (0, []),
            (2, []),
            (1, [[]]),
            (2, [[0, 0]]),
            (4, [[0, 0, 0, 0]]),
            (5, [[0, 1, 2]]),
            (4, [[0, 1, 2], [0, 1, 2]]),
            (4, [[0, 1, 2], [1, 2, 3], [0, 3]]),
        ]
        for n, poly in test_polys:
            with self.subTest(n=n, poly=poly):
                _, expected_s = _REPLAY_MOD.count_poly_zeros_and_signed_sum(n, poly)
                got_s, steps, _ = _REPLAY_MOD.guarded_signed_sum_with_3(
                    _REPLAY_MOD.hostile_promise_solver3, n, poly
                )
                self.assertEqual(got_s, expected_s)
                self.assertGreaterEqual(steps, 1)

        # Verify hostile_promise_solver3 rejects every broken precondition
        phi_ok = [[(0, True), (1, True)], [(2, False), (3, True)]]
        bits_ok = _REPLAY_MOD.encode_cnf_bits(3, 4, phi_ok)
        self.assertEqual(_REPLAY_MOD.hostile_promise_solver3(4, phi_ok, bits_ok)[0], 9)
        with self.assertRaises(ValueError):
            _REPLAY_MOD.hostile_promise_solver3(3, [[(0, True), (1, True)], [(2, True)]], [])
        with self.assertRaises(ValueError):
            _REPLAY_MOD.hostile_promise_solver3(4, [[(0, True), (1, True), (2, True), (3, True)]], [])
        with self.assertRaises(ValueError):
            _REPLAY_MOD.hostile_promise_solver3(4, [phi_ok[0], phi_ok[0]], [])
        with self.assertRaises(ValueError):
            _REPLAY_MOD.hostile_promise_solver3(5, phi_ok, [])
        with self.assertRaises(ValueError):
            _REPLAY_MOD.hostile_promise_solver3(4, phi_ok, bits_ok + [True])

    def test_hadamard_ccz_bridge_and_deg2_dichotomy(self) -> None:
        h = get_cached_receipt()["hadamard_ccz_bridge"]
        self.assertEqual(h["x012"]["amplitude_000"], [6, 0])
        self.assertTrue(h["x012"]["scaled_unitary"])
        self.assertTrue(h["x012"]["equals_signed_sum"])
        self.assertEqual(h["mixed_counts"]["amplitude_000"], [-2, 0])
        self.assertTrue(h["mixed_counts"]["scaled_unitary"])
        self.assertTrue(h["mixed_counts"]["equals_signed_sum"])
        dich = h["degree_le_2_dichotomy"]
        self.assertEqual(dich["polynomials_checked"], 128)
        self.assertEqual(dich["agree_with_ccz_count"], 0)
        self.assertTrue(dich["all_divisible_by_4"])
        self.assertTrue(dich["all_third_diff_zero"])
        self.assertTrue(dich["ccz_third_diff_nonzero"])
        self.assertEqual(
            dich["spectrum_histogram"],
            {"-4": 28, "-8": 1, "0": 70, "4": 28, "8": 1},
        )
        self.assertEqual(h["ccz_booking_split"]["x0_false_signed_sum"], 4)
        self.assertEqual(h["ccz_booking_split"]["x0_true_signed_sum"], 2)
        self.assertEqual(h["ccz_booking_split"]["total_signed_sum"], 6)


class TestCLIReceiptDeterminismAndMonographGate(unittest.TestCase):
    def test_replay_cli_double_run_and_tamper_refusals(self) -> None:
        replay_script = CODE_DIR.joinpath("signed_tensor_reframing_replay.py")
        r1 = run_py_cli(replay_script, ["--json"], PACKAGE_DIR)
        r2 = run_py_cli(replay_script, ["--stdout"], PACKAGE_DIR)
        self.assertEqual(r1.returncode, 0, r1.stderr.decode("utf-8", errors="replace"))
        self.assertEqual(r2.returncode, 0, r2.stderr.decode("utf-8", errors="replace"))
        self.assertEqual(r1.stdout, r2.stdout)
        self.assertNotIn(b"\r", r1.stdout)
        self.assertTrue(r1.stdout.endswith(b"\n"))
        parsed = _REPLAY_MOD.parse_json_strict_no_floats(r1.stdout)
        self.assertTrue(parsed["all_checks_passed"])

        chk_live = run_py_cli(replay_script, ["--check"], PACKAGE_DIR)
        self.assertEqual(
            chk_live.returncode, 0, chk_live.stderr.decode("utf-8", errors="replace")
        )

        captured_dir: Path | None = None
        with _MONO_MOD.managed_scratch_dir("m4_cli_tamper") as sdir:
            captured_dir = sdir
            out_rec = sdir.joinpath("receipt.json")
            missing_rec = sdir.joinpath("missing.json")
            self.assertEqual(_REPLAY_MOD.main(["--check", "--receipt", str(missing_rec)]), 1)
            self.assertEqual(_REPLAY_MOD.main(["--write-receipt", str(out_rec)]), 0)
            self.assertTrue(out_rec.is_file())
            self.assertEqual(_REPLAY_MOD.main(["--check", "--receipt", str(out_rec)]), 0)

            good_bytes = out_rec.read_bytes()
            # Byte mismatch tamper
            out_rec.write_bytes(good_bytes.replace(b"4096", b"4095", 1))
            self.assertEqual(_REPLAY_MOD.main(["--check", "--receipt", str(out_rec)]), 1)

            # Float literal tamper
            float_json = ('{"bad": ' + "1" + "." + "25" + "}\n").encode("utf-8")
            out_rec.write_bytes(float_json)
            self.assertEqual(_REPLAY_MOD.main(["--check", "--receipt", str(out_rec)]), 1)

            # CRLF tamper
            out_rec.write_bytes(good_bytes.replace(b"\n", b"\r\n"))
            self.assertEqual(_REPLAY_MOD.main(["--check", "--receipt", str(out_rec)]), 1)

            # Unknown CLI flag -> exit 2
            bad_flag = run_py_cli(replay_script, ["--unknown-flag"], PACKAGE_DIR)
            self.assertEqual(bad_flag.returncode, 2)

        self.assertIsNotNone(captured_dir)
        if captured_dir is not None:
            self.assertFalse(captured_dir.exists())

    def test_monograph_gate_live_selftest_and_post_m5_stage(self) -> None:
        live_res = _MONO_MOD.check_monograph_tree(REPO_ROOT)
        self.assertTrue(live_res["ok"], f"Live monograph violations: {live_res['violations']}")

        with _MONO_MOD.managed_scratch_dir("m4_mono_selftest") as sdir:
            st_res = _MONO_MOD.run_self_test(scratch_dir=sdir)
            self.assertTrue(st_res["all_passed"])
            self.assertGreaterEqual(st_res["tamper_cases_checked"], 19)
            self.assertEqual(list(sdir.iterdir()), [])

            # Stage post-M5 U0C-41 + der_signed_tensor_crossing_note.md forward-compat check
            m5_stage = sdir.joinpath("post_m5_stage")
            _MONO_MOD.build_minimal_valid_stage(m5_stage)
            pkg = m5_stage.joinpath(
                "atlas", "archive", "007_computation_and_information", "000_from_u0_to_computation", "papers"
            )
            p_path = pkg.joinpath("from_u0_to_computation_paper.md")
            l_path = pkg.joinpath("from_u0_to_computation_paper_claim_ledger.md")
            p_path.write_text(
                p_path.read_text(encoding="utf-8")
                + "\n## 3. Signed Tensor Reframing\n\nClaim `U0C-03` adds dual certificates.\n",
                encoding="utf-8",
                newline="\n",
            )
            l_path.write_text(
                l_path.read_text(encoding="utf-8")
                + "| `U0C-03` | §3 | Dual reframing certificates | `DERIVED` | `DER-193` | `code/clean_helper.py` | `[propext, Quot.sound]` |\n",
                encoding="utf-8",
                newline="\n",
            )
            m5_res = _MONO_MOD.check_monograph_tree(m5_stage, fixture=True)
            self.assertTrue(m5_res["ok"], f"Post-M5 stage failed: {m5_res['violations']}")

        mono_script = CODE_DIR.joinpath("check_computation_monograph.py")
        cli_ok = run_py_cli(mono_script, ["--json"], PACKAGE_DIR)
        self.assertEqual(cli_ok.returncode, 0, cli_ok.stderr.decode("utf-8", errors="replace"))
        cli_parsed = _REPLAY_MOD.parse_json_strict_no_floats(cli_ok.stdout)
        self.assertTrue(cli_parsed["ok"])

        cli_bad = run_py_cli(mono_script, ["--unknown-flag"], PACKAGE_DIR)
        self.assertEqual(cli_bad.returncode, 2)

    def test_all_code_py_files_ast_hygiene_and_terms_clean(self) -> None:
        py_files = _ROAD_MOD.discover_code_py_files()
        names = {p.name for p in py_files}
        self.assertIn("signed_tensor_reframing_replay.py", names)
        self.assertIn("check_computation_monograph.py", names)
        self.assertIn("test_signed_tensor_reframing.py", names)
        for py_p in py_files:
            with self.subTest(file=py_p.name):
                self.assertEqual(_ROAD_MOD.scan_file_ast_exactness(py_p), [])
                txt = py_p.read_text(encoding="utf-8")
                self.assertEqual(_ROAD_MOD.scan_text_claim_hygiene(txt), [])
                self.assertEqual(_ROAD_MOD.scan_text_legacy_terms(txt), [])


class TestChallengerHardeningContracts(unittest.TestCase):
    def test_c1_1_decode_cnf_bits_strict_canonical_validation(self) -> None:
        m = _REPLAY_MOD
        self.assertEqual(m.encode_cnf_bits(0, 0, []), [False, False])
        self.assertEqual(m.decode_cnf_bits([False, False]), (0, 0, []))

        oob_var = (
            m.encode_unary_nat(3)
            + m.encode_fixed_bits(3, 3)
            + m.encode_fixed_bits(3, 4)
            + [True, True, True]
            + m.encode_fixed_bits(3, 7)
            + [False, False]
        )
        wide_cl = (
            m.encode_unary_nat(3)
            + m.encode_fixed_bits(3, 3)
            + m.encode_fixed_bits(3, 4)
            + [True]
            + sum(([True, True] + m.encode_fixed_bits(3, v) for v in range(4)), [])
            + [False, False]
        )
        noncanon_w = (
            m.encode_unary_nat(5)
            + m.encode_fixed_bits(5, 3)
            + m.encode_fixed_bits(5, 4)
            + [False]
        )
        self.assertIsNone(m.decode_cnf_bits(oob_var))
        self.assertIsNone(m.decode_cnf_bits(wide_cl))
        self.assertIsNone(m.decode_cnf_bits(noncanon_w))
        self.assertIsNone(m.decode_cnf_bits([1, 0]))  # type: ignore[list-item]

    def test_c1_2_certificate_terms_receipt_and_pseudometric_verifiers(self) -> None:
        m = _REPLAY_MOD
        terms = m.Terms(("S0_lean_core_host", "finite_tensor_contraction_cost"), "Int", "Ops")
        self.assertTrue(m.supplies_terms(terms, ["S0_lean_core_host"]))
        self.assertFalse(m.supplies_terms(terms, ["S0_lean_core_host", "missing_term"]))
        self.assertFalse(m.supplies_terms({"term_ids": [123]}, ["S0_lean_core_host"]))

        unsplit_k1, net_r, plan_r, net_c, plan_c = m.build_concrete_k1_networks()
        sem_good = m.SemanticCert(
            unsplit_net=unsplit_k1,
            denom_scale=2,
            branches=((1, net_r, plan_r), (1, net_c, plan_c)),
            retains_pieces_and_rule=True,
        )
        self.assertTrue(m.verify_semantic_cert(sem_good))
        self.assertFalse(m.verify_semantic_cert({"verified": True}))
        self.assertFalse(
            m.verify_semantic_cert(
                m.SemanticCert(unsplit_k1, 0, ((1, net_r, plan_r), (1, net_c, plan_c)))
            )
        )
        self.assertFalse(
            m.verify_semantic_cert(
                m.SemanticCert(unsplit_k1, True, ((1, net_r, plan_r), (1, net_c, plan_c)))
            )
        )
        self.assertFalse(m.verify_semantic_cert(m.SemanticCert(unsplit_k1, 2, ())))
        self.assertFalse(
            m.verify_semantic_cert(
                m.SemanticCert(
                    unsplit_k1,
                    2,
                    ((1, net_r, plan_r), (1, net_c, plan_c)),
                    retains_pieces_and_rule=False,
                )
            )
        )
        self.assertFalse(
            m.verify_semantic_cert(
                m.SemanticCert(unsplit_k1, 2, ((2, net_r, plan_r), (1, net_c, plan_c)))
            )
        )
        self.assertFalse(
            m.verify_semantic_cert(
                m.SemanticCert(unsplit_k1, 2, ((1, net_r, m.PlanLeaf(0)), (1, net_c, plan_c)))
            )
        )

        # UpperResourceCert positive + forged negative controls
        l1_u_edges = tuple(m.ladder_unsplit_edges(1))
        l1_r_edges = tuple(m.ladder_branch_edges(1, [False]))
        l1_c_edges = tuple(m.ladder_branch_edges(1, [True]))
        l1_u_tree = ((1, 2), (0, 3))
        l1_r_tree = (((0, 2), 4), ((1, 3), 5))
        l1_c_tree = (((0, 1), 4), ((2, 3), 5))
        l1_led = m.make_cost_ledger(2, 1, 10304, 256, 2)
        up_lose = m.UpperResourceCert(
            family_name="Ladder2x2(2,8)",
            n_base_nodes=4,
            base_edges=l1_u_edges,
            base_tree=l1_u_tree,
            branch_specs=((6, l1_r_edges, l1_r_tree), (6, l1_c_edges, l1_c_tree)),
            ledger=l1_led,
            outcome="overheadDominates",
            verdict="SAVING_DISAPPEARS",
            baseline_min_ops=272,
            baseline_min_peak=16,
        )
        self.assertTrue(m.verify_upper_resource_cert(up_lose))
        # Forged outcome claiming netSaving when 10306 > 272
        self.assertFalse(
            m.verify_upper_resource_cert(
                m.UpperResourceCert(
                    family_name="Ladder2x2(2,8)",
                    n_base_nodes=4,
                    base_edges=l1_u_edges,
                    base_tree=l1_u_tree,
                    branch_specs=((6, l1_r_edges, l1_r_tree), (6, l1_c_edges, l1_c_tree)),
                    ledger=l1_led,
                    outcome="netSaving",
                    verdict="SAVING_CERTIFIED",
                )
            )
        )
        # Forged ledger ops mismatch
        bad_led = dict(l1_led)
        bad_led["branch_arith_ops"] = 100
        bad_led["total_arith_ops"] = 102
        self.assertFalse(
            m.verify_upper_resource_cert(
                m.UpperResourceCert(
                    family_name="Ladder2x2(2,8)",
                    n_base_nodes=4,
                    base_edges=l1_u_edges,
                    base_tree=l1_u_tree,
                    branch_specs=((6, l1_r_edges, l1_r_tree), (6, l1_c_edges, l1_c_tree)),
                    ledger=bad_led,
                    outcome="netSaving",
                )
            )
        )

        # ObstructionResourceCert positive + forged exceeding lower_bound negative controls
        obs_good = m.ObstructionResourceCert(
            task="Contract 4-node Ladder2x2",
            comparison_class="All 15 binary contraction trees",
            cost_measure="Pairwise contraction ops",
            lower_bound=272,
            n_nodes=4,
            edges=l1_u_edges,
            min_peak_lower_bound=16,
        )
        self.assertTrue(m.verify_obstruction_resource_cert(obs_good))
        # Claimed lower bound 273 > true subset-DP min 272
        obs_exceed = m.ObstructionResourceCert(
            task="Contract 4-node Ladder2x2",
            comparison_class="All 15 binary contraction trees",
            cost_measure="Pairwise contraction ops",
            lower_bound=273,
            n_nodes=4,
            edges=l1_u_edges,
            min_peak_lower_bound=16,
        )
        self.assertFalse(m.verify_obstruction_resource_cert(obs_exceed))
        # Missing task string
        self.assertFalse(
            m.verify_obstruction_resource_cert(
                m.ObstructionResourceCert(
                    task="",
                    comparison_class="All 15 binary contraction trees",
                    cost_measure="Pairwise contraction ops",
                    lower_bound=272,
                    n_nodes=4,
                    edges=l1_u_edges,
                )
            )
        )
        # Matrix rank obstruction exceeding true rank 64
        mat64 = m.build_crossing_3bit_row_matrix()
        self.assertTrue(
            m.verify_obstruction_resource_cert(
                m.ObstructionResourceCert(
                    task="Decompose 3-bit crossing",
                    comparison_class="Nonnegative Q-tensor pairs",
                    cost_measure="Directional rank sum",
                    lower_bound=64,
                    target_matrix=mat64,
                    proposed_value=16,
                    obstructed=True,
                )
            )
        )
        self.assertFalse(
            m.verify_obstruction_resource_cert(
                m.ObstructionResourceCert(
                    task="Decompose 3-bit crossing",
                    comparison_class="Nonnegative Q-tensor pairs",
                    cost_measure="Directional rank sum",
                    lower_bound=65,
                    target_matrix=mat64,
                    proposed_value=16,
                    obstructed=True,
                )
            )
        )

        # DualReframingCert & Receipt
        dual_good = m.DualReframingCert(semantic=sem_good, upper=up_lose, obstruction=obs_good)
        self.assertTrue(m.verify_dual_reframing_cert(dual_good))
        bad_pair_obs = m.ObstructionResourceCert(
            task="Other graph",
            comparison_class="Trees",
            cost_measure="Ops",
            lower_bound=0,
            n_nodes=3,
            edges=((0, 1, 2), (1, 2, 2)),
        )
        self.assertFalse(
            m.verify_dual_reframing_cert(
                m.DualReframingCert(semantic=sem_good, upper=up_lose, obstruction=bad_pair_obs)
            )
        )
        rec_good = m.Receipt(
            holds_on=("S0_lean_core_host", "finite_tensor_contraction_cost"),
            semantic=sem_good,
            resource=up_lose,
        )
        self.assertTrue(m.verify_receipt(terms, rec_good))
        self.assertFalse(
            m.verify_receipt(
                m.Terms(("S0_lean_core_host",)),
                rec_good,
            )
        )

        # verify_party_pseudometric positive + law-violating negative controls
        pm_sep = m.verify_party_pseudometric(
            [0, 1], [[Fraction(0, 1), Fraction(1, 2)], [Fraction(1, 2), Fraction(0, 1)]]
        )
        self.assertTrue(pm_sep["valid"])
        self.assertTrue(pm_sep["metric_separated"])
        self.assertIsNone(pm_sep["non_separation_witness"])

        # Negative entry, >1 entry, nonzero diagonal, asymmetric, triangle violation, bool/dup
        self.assertFalse(
            m.verify_party_pseudometric(
                [0, 1], [[Fraction(0, 1), Fraction(-1, 3)], [Fraction(-1, 3), Fraction(0, 1)]]
            )["valid"]
        )
        self.assertFalse(
            m.verify_party_pseudometric(
                [0, 1], [[Fraction(0, 1), Fraction(7, 6)], [Fraction(7, 6), Fraction(0, 1)]]
            )["valid"]
        )
        self.assertFalse(
            m.verify_party_pseudometric(
                [0, 1], [[Fraction(1, 4), Fraction(1, 2)], [Fraction(1, 2), Fraction(0, 1)]]
            )["valid"]
        )
        self.assertFalse(
            m.verify_party_pseudometric(
                [0, 1], [[Fraction(0, 1), Fraction(1, 3)], [Fraction(1, 2), Fraction(0, 1)]]
            )["valid"]
        )
        self.assertFalse(
            m.verify_party_pseudometric(
                [0, 1, 2],
                [
                    [Fraction(0, 1), Fraction(1, 4), Fraction(3, 4)],
                    [Fraction(1, 4), Fraction(0, 1), Fraction(1, 4)],
                    [Fraction(3, 4), Fraction(1, 4), Fraction(0, 1)],
                ],
            )["valid"]
        )
        self.assertFalse(
            m.verify_party_pseudometric([0, 0], [[0, 0], [0, 0]])["valid"]
        )
        self.assertFalse(
            m.verify_party_pseudometric([0, 1], [[False, True], [True, False]])["valid"]
        )

    def test_c1_3_and_c1_4_graph_linalg_poly_and_json_contracts(self) -> None:
        m = _REPLAY_MOD
        # Self-loop parity between subset_dp_min_ops_peak and eval_tree_ops_and_peak
        loop_edges = [(0, 0, 3), (0, 1, 5), (1, 2, 7)]
        dp_loop = m.subset_dp_min_ops_peak(3, loop_edges)
        self.assertEqual(dp_loop["min_ops_any_tree"], 40)
        self.assertEqual(dp_loop["min_peak_any_tree"], 5)
        self.assertEqual(dp_loop["trees_checked"], 3)

        for bad_call in (
            lambda: m.subset_dp_min_ops_peak(0, []),
            lambda: m.subset_dp_min_ops_peak(True, []),
            lambda: m.subset_dp_min_ops_peak(3, [(0, 5, 4)]),
            lambda: m.subset_dp_min_ops_peak(3, [(-1, 1, 4)]),
            lambda: m.subset_dp_min_ops_peak(3, [(0, 1, 0)]),
            lambda: m.subset_dp_min_ops_peak(3, [(0, True, 4)]),
            lambda: m.eval_tree_ops_and_peak(3, [(0, 5, 4)], ((0, 1), 2)),
            lambda: m.eval_tree_ops_and_peak(3, [(0, 1, 0)], ((0, 1), 2)),
        ):
            with self.assertRaises((TypeError, ValueError)):
                bad_call()
        self.assertFalse(m.eval_tree_ops_and_peak(2, [(0, 1, 2)], (False, True))[0])

        # _normalize_primitive_int_row & exact_q_rref & block_sparse_q_rank
        self.assertEqual(m._normalize_primitive_int_row([0, -5], 0), [0, 1])
        self.assertEqual(
            m.exact_q_rref([[Fraction(0, 1), Fraction(-5, 1)]]),
            (1, [[Fraction(0, 1), Fraction(1, 1)]]),
        )
        with self.assertRaises(ValueError):
            m.exact_q_rref([[Fraction(0, 1)], [Fraction(1, 1), Fraction(2, 1)]])
        with self.assertRaises(TypeError):
            m.exact_q_rref([[True, False]])  # type: ignore[list-item]

        self.assertEqual(
            m.block_sparse_q_rank([[(0, Fraction(1, 1)), (0, Fraction(-1, 1))]], 2), 0
        )
        self.assertEqual(
            m.block_sparse_q_rank([[(0, Fraction(2, 1)), (0, Fraction(3, 1))]], 2), 1
        )
        with self.assertRaises(ValueError):
            m.block_sparse_q_rank([[(-1, Fraction(1, 1))]], 4)
        with self.assertRaises(ValueError):
            m.block_sparse_q_rank([[(4, Fraction(1, 1))]], 4)
        with self.assertRaises(TypeError):
            m.block_sparse_q_rank([[(0, True)]], 4)  # type: ignore[list-item]

        # Polynomial negative / OOB / bool variable indices
        for poly_call in (
            lambda: m.eval_poly_f2([False, True], [[-1]]),
            lambda: m.eval_poly_f2([False, True], [[2]]),
            lambda: m.eval_poly_f2([False, True], [[True]]),  # type: ignore[list-item]
            lambda: m.der193_cnf(2, [[-1]]),
            lambda: m.der193_cnf(2, [[2]]),
            lambda: m.occurring_vars(2, [[-1]]),
            lambda: m.compact_poly([0, 2], [[1]]),
            lambda: m.guarded_signed_sum_with_3(m.hostile_promise_solver3, 2, [[-1]]),
            lambda: m.guarded_signed_sum_with_3(m.hostile_promise_solver3, 2, [[2]]),
        ):
            with self.assertRaises((TypeError, ValueError)):
                poly_call()

        # Duplicate JSON keys rejected in both replay and monograph verifier
        with self.assertRaises(ValueError):
            m.parse_json_strict_no_floats(b'{"a": 1, "a": 2}\n')
        with self.assertRaises(ValueError):
            _MONO_MOD.parse_json_strict_no_floats(b'{"x": 1, "x": 1}\n')

    def test_c2_challenger2_link_pseudometric_and_ast_probes(self) -> None:
        g = _MONO_MOD
        # C2-3 Markdown link extraction: images, multi-backtick labels, <...> & balanced parens, multiline ref
        sample_md = [
            "Inline [angle](<evidence/doc_(1).md>) and [parens](evidence/doc_(1).md).",
            "Image ![diagram](../derivations/other.md) and [``a`b``](broken.md).",
            "[ref1]:",
            "  <../computation_dag.json>",
        ]
        links = g.extract_markdown_links(sample_md)
        self.assertEqual(
            links,
            [
                (1, "evidence/doc_(1).md"),
                (1, "evidence/doc_(1).md"),
                (2, "../derivations/other.md"),
                (2, "broken.md"),
                (4, "../computation_dag.json"),
            ],
        )

        # C2-2 Pseudometric / Lorentzian / spectral cost-oracle probes
        with _MONO_MOD.managed_scratch_dir("m4_c2_pm_ast") as sdir:
            pm_md = sdir.joinpath("pm_probe.md")
            for bad_line in (
                "Because `d(u, v) = 0` implies `u = v`, the parties merge.\n",
                "Because d(i, j) = 0 implies i = j, the parties merge.\n",
                "Because $d(u, v) = 0 \\Rightarrow u = v$, the parties merge.\n",
                "Party distances satisfy d(u, v) = 0 iff u = v.\n",
                "Party pseudometrics induce Lorentzian spacetime.\n",
                "The spectral points become an executable cost oracle.\n",
            ):
                pm_md.write_text(bad_line, encoding="utf-8", newline="\n")
                v_list: list[Any] = []
                g.check_pseudometric_and_boundary_fences(pm_md, sdir, v_list)
                self.assertGreaterEqual(len(v_list), 1, f"Missed overclaim: {bad_line!r}")

            # C2-8 Python AST negative exponent, truediv, and dynamic imports
            for bad_src in (
                "x = 2 ** -1\n",
                "x = pow(2, -1)\n",
                "import operator\nx = operator.truediv(1, 2)\n",
                "from operator import truediv\nx = truediv(1, 2)\n",
                "t = __import__('tempfile')\n",
                "import importlib\nm = importlib.import_module('math')\n",
            ):
                py_f = sdir.joinpath(f"probe_{abs(hash(bad_src))}.py")
                py_f.write_text(bad_src, encoding="utf-8", newline="\n")
                ast_v: list[Any] = []
                g.scan_python_file_ast(py_f, sdir, ast_v)
                self.assertGreaterEqual(len(ast_v), 1, f"Missed AST bypass: {bad_src!r}")


class TestIndependentReviewControls(unittest.TestCase):
    def test_shared_wire_diagonal_contraction(self) -> None:
        m = _REPLAY_MOD
        factor = m.TensorFactor((0, 0), {(0, 0): 2, (1, 1): 3, (0, 1): 99})
        net = m.TensorNet((2,), (factor,))
        plan = m.PlanSumWire(m.PlanLeaf(0), 0)
        self.assertTrue(m.check_complete_contraction_plan(net, plan))
        self.assertEqual(m.eval_plan(net, plan), 5)
        self.assertEqual(m.eval_plan(net, plan), m.eval_tensor_net(net))
        self.assertTrue(m.verify_semantic_cert(m.SemanticCert(net, 1, ((1, net, plan),))))

    def test_invalid_plan_indices_do_not_alias_integers(self) -> None:
        m = _REPLAY_MOD
        net = m.TensorNet((1,), (m.TensorFactor((0,), {(0,): 1}),))
        for plan in (
            m.PlanSumWire(m.PlanLeaf(False), 0), m.PlanSumWire(m.PlanLeaf("0"), 0),
            m.PlanSumWire(m.PlanLeaf(0), False), m.PlanSumWire(m.PlanLeaf(0), "0"),
        ):
            with self.subTest(plan=plan):
                self.assertFalse(m.check_complete_contraction_plan(net, plan))
                self.assertFalse(m.verify_semantic_cert(m.SemanticCert(net, 1, ((1, net, plan),))))

    def test_suboptimal_baseline_cannot_claim_global_minima(self) -> None:
        m = _REPLAY_MOD
        edges = ((0, 1, 5), (1, 2, 7))
        tree = ((0, 2), 1)
        _, _, ops, peak = m.eval_tree_ops_and_peak(3, edges, tree)
        self.assertGreater(ops, m.subset_dp_min_ops_peak(3, edges)["min_ops_any_tree"])
        self.assertGreater(peak, m.subset_dp_min_ops_peak(3, edges)["min_peak_any_tree"])
        cost = dict(family_name="chain", n_base_nodes=3, base_edges=edges, base_tree=tree,
                    branch_specs=((1, (), 0),), ledger=m.make_cost_ledger(1, 1, 0, 0, 1),
                    outcome="netSaving")
        self.assertTrue(m.verify_upper_resource_cert(cost))
        self.assertFalse(m.verify_upper_resource_cert(dict(cost, baseline_min_ops=ops)))
        self.assertFalse(m.verify_upper_resource_cert(dict(cost, baseline_min_peak=peak)))

    def test_dual_cost_and_receipt_bind_semantic_coefficients(self) -> None:
        m = _REPLAY_MOD
        scalar = m.TensorNet((), (m.TensorFactor((), {(): 3}),))
        sem = m.SemanticCert(scalar, 2, ((2, scalar, m.PlanLeaf(0)),))
        cost = dict(family_name="scalar", n_base_nodes=1, base_tree=0, base_edges=(),
                    branch_specs=((1, (), 0),), ledger=m.make_cost_ledger(1, 2, 0, 0, 1),
                    outcome="overheadDominates")
        terms = m.Terms(("scalar",))
        receipt = {"holds_on": ["scalar"], "semantic": sem, "resource": cost}
        self.assertTrue(m.verify_receipt(terms, receipt))
        self.assertTrue(m.verify_receipt(terms, dict(receipt, resource={"semantic": sem, "upper": cost})))
        false_obstruction = dict(task="rank", comparison_class="rational matrices",
                                 cost_measure="rank", lower_bound=17, target_matrix=((0,),))
        self.assertFalse(m.verify_obstruction_resource_cert(false_obstruction))
        self.assertFalse(m.verify_receipt(terms, dict(receipt, resource=dict(cost, **false_obstruction))))
        self.assertFalse(m.verify_receipt(terms, dict(receipt, resource=dict(cost, semantic=sem, upper=cost))))
        for other_cost in (
            dict(cost, ledger=m.make_cost_ledger(1, 1, 0, 0, 1)),
            dict(cost, branch_specs=cost["branch_specs"] * 2, ledger=m.make_cost_ledger(2, 2, 0, 0, 2)),
        ):
            self.assertTrue(m.verify_upper_resource_cert(other_cost))
            self.assertFalse(m.verify_dual_reframing_cert({"semantic": sem, "upper": other_cost}))
            self.assertFalse(m.verify_receipt(terms, dict(receipt, resource=other_cost)))

    def test_obstruction_keeps_graph_and_matrix_witnesses_distinct(self) -> None:
        m = _REPLAY_MOD
        fields = dict(task="finite contraction", comparison_class="trees", cost_measure="ops", lower_bound=1)
        graph = dict(fields, n_nodes=2, edges=((0, 1, 3),))
        matrix = dict(fields, target_matrix=((1,),))
        for make in (dict, m.ObstructionResourceCert):
            self.assertTrue(m.verify_obstruction_resource_cert(make(**graph)))
            self.assertTrue(m.verify_obstruction_resource_cert(make(**matrix)))
            self.assertFalse(m.verify_obstruction_resource_cert(make(**dict(graph, target_matrix=((0,),)))))
            self.assertFalse(m.verify_obstruction_resource_cert(make(**dict(matrix, n_nodes=-99))))

    def test_solver_result_uses_exact_counts_and_steps(self) -> None:
        m = _REPLAY_MOD
        for response in ((True, 1), (-1, 1), (9, 1), (0, False), (0, -1)):
            with self.subTest(response=response), self.assertRaises(ValueError):
                m.guarded_signed_sum_with_3(lambda *_: response, 3, [[0, 1, 2]])

    def test_manifest_fixture_cannot_replace_production(self) -> None:
        with _MONO_MOD.managed_scratch_dir() as stage:
            _MONO_MOD.build_minimal_valid_stage(stage)
            result = _MONO_MOD.check_monograph_tree(stage)
            self.assertFalse(result["ok"])
            self.assertIn("manifest_sha256", {v["category"] for v in result["violations"]})

    def test_reframing_milestone_deletion_fails_production_check(self) -> None:
        with _MONO_MOD.managed_scratch_dir() as stage:
            _MONO_MOD.build_minimal_valid_stage(stage)
            card = stage.joinpath("dag", "derivations", "29_computation", "der_signed_tensor_crossing_note.md")
            card.unlink()
            result = _MONO_MOD.check_monograph_tree(stage)
            messages = {v["detail"] for v in result["violations"]}
            self.assertIn("Missing U0C-41 in section 4.9", messages)
            self.assertIn("Missing U0C-41 ledger row for section 4.9", messages)
            self.assertIn("Missing DER-193 signed tensor companion card", messages)

    def test_replay_hash_uses_exact_source_bytes_with_stale_bytecode(self) -> None:
        with _MONO_MOD.managed_scratch_dir() as stage:
            worker = stage.joinpath("worker.py")
            source = 'def build_receipt(): return 1\ndef render_json(value): return str(value)\n'
            worker.write_bytes(source.encode("utf-8"))
            modified = worker.stat().st_mtime_ns
            py_compile.compile(str(worker), doraise=True, invalidation_mode=py_compile.PycInvalidationMode.TIMESTAMP)
            worker.write_bytes(source.replace("return 1", "return 2").encode("utf-8"))
            os.utime(worker, ns=(modified, modified))
            self.assertEqual(_MONO_MOD._compute_expected_replay_bytes(worker), b"2")


if __name__ == "__main__":
    unittest.main()
