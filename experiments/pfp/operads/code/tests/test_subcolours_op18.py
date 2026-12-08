"""OP-18 Day-2 tests: subcolour refinement, erasure, 5-axis lifecycle facets, parity vectors.

Exact strings, enums, and ints only; zero floats. AuthorityEffect: None.
"""

from __future__ import annotations

import json
import pathlib
import sys
import unittest

_CODE_ROOT = pathlib.Path(__file__).resolve().parents[1]
_VECTORS_PATH = pathlib.Path(__file__).resolve().parent / "parity_vectors.json"

if str(_CODE_ROOT) not in sys.path:
    sys.path.insert(0, str(_CODE_ROOT))

from pfp_operads import (
    AUTHORITY_EFFECT_NONE,
    CANONICAL_COLOURS,
    FACET_NAMES,
    SETTLED_SUBCOLOURS,
    Colour,
    DeclarationFacet,
    ExecutorBindingFacet,
    LifecycleFacets,
    Ok,
    PortColour,
    Refusal,
    RefusalCode,
    SchemaBindingFacet,
    TermsFacet,
    ValidationFacet,
    check_exact_subcolour,
    check_facet_names,
    check_port_refines_base,
    check_tree_refines_coarse,
    erase,
    parse_port,
    parse_subcolour,
    refines,
)


class TestSubcolourParsingAndErasure(unittest.TestCase):
    def test_settled_list_is_exact_eight(self) -> None:
        self.assertEqual(len(SETTLED_SUBCOLOURS), 8)
        self.assertEqual(SETTLED_SUBCOLOURS[0], "Audit.hype_hits")
        self.assertEqual(SETTLED_SUBCOLOURS[-1], "Ledger.source_hashes")
        self.assertEqual(len(CANONICAL_COLOURS), 10)

    def test_parse_port_accepts_base_and_settled_subcolour(self) -> None:
        base_ok = parse_port("Audit")
        self.assertEqual(base_ok, Ok(PortColour(base=Colour.AUDIT, subcolour=None)))
        sub_ok = parse_port("Audit.verdict")
        self.assertEqual(sub_ok, Ok(PortColour(base=Colour.AUDIT, subcolour="Audit.verdict")))
        self.assertEqual(sub_ok.value.erase(), Colour.AUDIT)

    def test_parse_subcolour_rejects_base_only_and_malformed_with_oi2_port(self) -> None:
        for bad_raw in ("Audit", "Audit.verdict.extra", "Audit.unknown", 42, "Nope.x", True):
            res = parse_subcolour(bad_raw)
            self.assertIsInstance(res, Refusal, msg=f"Expected refusal for {bad_raw!r}")
            self.assertEqual(res.code, RefusalCode.OI2_PORT)
            self.assertEqual(res.authority_effect, AUTHORITY_EFFECT_NONE)

    def test_parse_port_rejects_undeclared_subcolour_with_oi2_port(self) -> None:
        res = parse_port("Audit.unknown")
        self.assertIsInstance(res, Refusal)
        self.assertEqual(res.code, RefusalCode.OI2_PORT)

    def test_erase_and_refines(self) -> None:
        self.assertEqual(erase("Audit.hype_hits"), Ok(Colour.AUDIT))
        self.assertEqual(erase("Code.purged"), Ok(Colour.CODE))
        self.assertEqual(erase("Ledger.source_hashes"), Ok(Colour.LEDGER))
        self.assertTrue(refines("Audit.verdict", Colour.AUDIT))
        self.assertFalse(refines("Audit.verdict", Colour.LEDGER))
        self.assertFalse(refines("Audit.unknown", Colour.AUDIT))
        self.assertFalse(refines("Audit", Colour.AUDIT))

    def test_check_port_wrong_base(self) -> None:
        bad = check_port_refines_base(Colour.LEDGER, "Audit.verdict")
        self.assertIsInstance(bad, Refusal)
        self.assertEqual(bad.code, RefusalCode.COLOUR_MISMATCH)
        self.assertIn("OI5_REFINES", bad.message)

    def test_swap_falsifier(self) -> None:
        # Both erase to Colour.AUDIT, yet exact subcolour check must refuse swap.
        self.assertEqual(erase("Audit.hype_hits"), erase("Audit.verdict"))
        bad = check_exact_subcolour("Audit.verdict", "Audit.hype_hits")
        self.assertIsInstance(bad, Refusal)
        self.assertEqual(bad.code, RefusalCode.COLOUR_MISMATCH)
        self.assertEqual(bad.detail["rule"], "OI5_REFINES")
        self.assertEqual(
            check_exact_subcolour("Audit.verdict", "Audit.verdict"),
            Ok(PortColour(base=Colour.AUDIT, subcolour="Audit.verdict")),
        )

    def test_coarse_to_fine_leaf_order_and_swap_refusal(self) -> None:
        ok = check_tree_refines_coarse(
            fine_leaves=("Audit.verdict", "Code.purged"),
            fine_root="Ledger.source_hashes",
            coarse_inputs=("Audit", "Code"),
            coarse_output="Ledger",
        )
        self.assertIsInstance(ok, Ok)
        self.assertEqual(ok.value["erased_leaves"], ["Audit", "Code"])

        swapped = check_tree_refines_coarse(
            fine_leaves=("Code.purged", "Audit.verdict"),
            fine_root="Ledger.source_hashes",
            coarse_inputs=("Audit", "Code"),
            coarse_output="Ledger",
        )
        self.assertIsInstance(swapped, Refusal)
        self.assertEqual(swapped.code, RefusalCode.OI5_REFINES)


class TestLifecycleFacets(unittest.TestCase):
    def test_five_facet_names_and_errors(self) -> None:
        self.assertEqual(len(FACET_NAMES), 5)
        self.assertEqual(check_facet_names(FACET_NAMES), Ok(FACET_NAMES))
        self.assertEqual(check_facet_names(("Declaration", "Terms")).code, RefusalCode.FACET_MISSING)
        self.assertEqual(
            check_facet_names(
                ("Declaration", "Declaration", "Terms", "Validation", "SchemaBinding", "ExecutorBinding")
            ).code,
            RefusalCode.FACET_DUPLICATE,
        )
        self.assertEqual(
            check_facet_names(
                ("Declaration", "SchemaBinding", "ExecutorBinding", "Validation", "LegacyAdmission")
            ).code,
            RefusalCode.FACET_UNKNOWN,
        )

    def test_lifecycle_facets_parse_and_executability(self) -> None:
        exec_res = LifecycleFacets.parse(
            {
                "Declaration": "Declared",
                "SchemaBinding": "Bound",
                "ExecutorBinding": "Bound",
                "Validation": "Validated",
                "Terms": "Held",
            }
        )
        self.assertIsInstance(exec_res, Ok)
        self.assertTrue(exec_res.value.is_executable)
        self.assertEqual(exec_res.value.authority_effect, AUTHORITY_EFFECT_NONE)

        unheld = LifecycleFacets(
            declaration=DeclarationFacet.DECLARED,
            schema_binding=SchemaBindingFacet.BOUND,
            executor_binding=ExecutorBindingFacet.BOUND,
            validation=ValidationFacet.VALIDATED,
            terms=TermsFacet.UNHELD,
        )
        self.assertFalse(unheld.is_executable)

        retired = LifecycleFacets(
            declaration=DeclarationFacet.DECLARED,
            schema_binding=SchemaBindingFacet.BOUND,
            executor_binding=ExecutorBindingFacet.BOUND,
            validation=ValidationFacet.VALIDATED,
            terms=TermsFacet.RETIRED,
        )
        self.assertFalse(retired.is_executable)

    def test_terms_facet_parse_accepts_closed_values_and_refuses_legacy_or_non_str(self) -> None:
        self.assertEqual(TermsFacet.parse("Unheld"), Ok(TermsFacet.UNHELD))
        self.assertEqual(TermsFacet.parse("Held"), Ok(TermsFacet.HELD))
        self.assertEqual(TermsFacet.parse("Retired"), Ok(TermsFacet.RETIRED))
        for bad in ("Admitted", "held", 1, True):
            res = TermsFacet.parse(bad)
            self.assertIsInstance(res, Refusal, msg=f"Expected refusal for {bad!r}")
            self.assertEqual(res.code, RefusalCode.FACET_INVALID)
            self.assertEqual(res.authority_effect, AUTHORITY_EFFECT_NONE)


class TestParityVectorsOp18(unittest.TestCase):
    def test_parity_vectors_subcolours_op18(self) -> None:
        root = json.loads(_VECTORS_PATH.read_text(encoding="utf-8"))
        sec = root["subcolours_op18"]
        self.assertEqual(sec["authority_effect"], AUTHORITY_EFFECT_NONE)
        self.assertEqual(tuple(sec["settled_subcolours"]), SETTLED_SUBCOLOURS)
        self.assertEqual(tuple(sec["facet_names"]), FACET_NAMES)

        for case in sec["cases"]:
            kind = case["kind"]
            if kind == "port_base":
                res = check_port_refines_base(case["expected_base"], case["actual"])
            elif kind == "strict_sub":
                res = parse_subcolour(case["actual"])
            elif kind == "exact_sub":
                res = check_exact_subcolour(case["expected_sub"], case["actual"])
            elif kind == "tree_refines":
                res = check_tree_refines_coarse(
                    case["fine_leaves"], case["fine_root"], case["coarse_inputs"], case["coarse_output"]
                )
            elif kind == "facet_names":
                res = check_facet_names(case["facets"])
            elif kind == "lifecycle":
                res = LifecycleFacets.parse(case["mapping"])
            else:
                self.fail(f"Unknown case kind {kind!r}")

            if case["expected_outcome"] == "OK":
                self.assertIsInstance(res, Ok, msg=case["case_id"])
            else:
                self.assertIsInstance(res, Refusal, msg=case["case_id"])
                self.assertEqual(res.code.value, case["expected_refusal"], msg=case["case_id"])


if __name__ == "__main__":
    unittest.main()
