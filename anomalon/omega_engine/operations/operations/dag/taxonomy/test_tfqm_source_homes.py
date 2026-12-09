"""Edition, custody and namespace controls for the imported source ownership join."""
import csv
import io
import unittest

from anomalon.omega_engine.operations.operations.dag.taxonomy.contract_bindings import ContractBindings, LEAN_CUSTODY, LEAN_RECEIPTS
from anomalon.omega_engine.operations.operations.dag.taxonomy.test_contract_bindings import Tree, digest, encoded, envelope, oid
from anomalon.omega_engine.operations.operations.dag.taxonomy.tfqm_source_homes import registered_homes


RECORD = "TFQ-1014"
NODE = "FQ-GLEASON-D2-RATIONAL-PLANE-OBSTRUCTION"
OLD = "lean4/Tfqm/Gleason.lean"
HOME = "fm/lean/Sciences/Physics/Quantum/Gleason.lean"
BODY = b"theorem finite_control : True := trivial\n"


def row(**fields):
    return {"source": OLD, "source_blob": oid(BODY), "source_sha256": digest(BODY),
            "tfqm_source_ids": NODE + "," + RECORD, "current_home": HOME, "current_blob": oid(BODY),
            "proposed_home": HOME, "role": "shared implementation", "placement": "placed", **fields}


def trace(rows, files):
    table = io.StringIO(newline="")
    writer = csv.DictWriter(table, fieldnames=row().keys(), delimiter="\t")
    writer.writeheader()
    writer.writerows(rows)
    tree = Tree({LEAN_CUSTODY: table.getvalue().encode(), **files})
    return registered_homes(tree, ContractBindings(tree), RECORD, [NODE])


class RegisteredHomeTests(unittest.TestCase):
    def test_exact_record_and_linked_node_memberships_verify_the_current_bytes(self):
        other = "lean4/Other/Gleason.lean"
        source_record = "governance/lean4/Tfqm/Gleason.contract.score.yaml"
        excluded = row(source=other, tfqm_source_ids=RECORD + "0", current_home=other, placement="at_original")
        isolated = row(source="lean4/Local.lean", current_home="lean4/Local.lean",
                       tfqm_source_ids=NODE, placement="at_original")
        original = row(source="lean4/Record.lean", current_home="lean4/Record.lean",
                       tfqm_source_ids=RECORD, placement="at_original")
        result = trace([row(), excluded, isolated, original],
                       {HOME: BODY, other: BODY, isolated["source"]: BODY, original["source"]: BODY,
                        source_record: encoded(envelope(OLD, contract_sha=digest(BODY), score_sha=digest(BODY)))})
        self.assertEqual(result["status"], "available")
        joined, node_only, record_only = result["sources"]
        self.assertEqual(joined["matched_tfqm_source_ids"], [NODE, RECORD])
        self.assertEqual((node_only["matched_tfqm_source_ids"], record_only["matched_tfqm_source_ids"]), ([NODE], [RECORD]))
        self.assertEqual((joined["original_path"], joined["current_path"], joined["role"]), (OLD, HOME, "shared implementation"))
        self.assertEqual((joined["status"], joined["observed_sha256"], joined["observed_blob"]),
                         ("exact", joined["source_sha256"], joined["source_blob"]))
        self.assertEqual(joined["governance"]["status"], "relocated")
        self.assertNotIn("dag_id", joined)

    def test_a_proposed_exact_copy_never_replaces_the_registered_original(self):
        original = row(current_home=OLD, placement="at_original_edited_since_slice2")
        present = trace([original], {OLD: BODY, HOME: BODY})["sources"][0]
        self.assertEqual((present["status"], present["current_path"], present["proposed_home"]), ("exact", OLD, HOME))
        missing = trace([original], {HOME: BODY})["sources"][0]
        self.assertEqual((missing["status"], missing["current_path"], missing["observed_blob"]), ("missing", None, None))

    def test_changed_current_edition_is_distinct_from_stale_placement_or_digest(self):
        edited = BODY + b"-- changed\n"
        newer = row(current_home=OLD, current_blob=oid(edited), placement="at_original_current_edition_changed")
        result = trace([newer], {OLD: edited})["sources"][0]
        self.assertEqual((result["status"], result["current_path"]), ("changed_edition", OLD))
        self.assertEqual((result["source_sha256"], result["observed_sha256"]), (digest(BODY), digest(edited)))
        for changed in (row(source_blob=oid(edited)), row(source_sha256=digest(edited)),
                        row(current_blob=oid(edited)), row(placement="at_original")):
            with self.subTest(changed=changed):
                failed = trace([changed], {HOME: BODY})["sources"][0]
                self.assertEqual((failed["status"], failed["current_path"]), ("stale_placement", None))

    def test_conflicting_and_duplicate_ownership_cannot_verify_a_placement(self):
        alternate = "fm/lean/Archive/Gleason.lean"
        extra = row(current_home=alternate, tfqm_source_ids="OTHER")
        for rows, files in (([row(), extra], {HOME: BODY, alternate: BODY}),
                            ([row()], {HOME: BODY, alternate: BODY, LEAN_RECEIPTS: encoded({OLD: alternate})}),
                            ([row()], {HOME: BODY, OLD: BODY})):
            with self.subTest(rows=rows):
                result = trace(rows, files)["sources"][0]
                self.assertEqual((result["status"], result["current_path"]), ("ambiguous_placement", None))

    def test_absent_register_is_distinct_from_a_present_register_without_the_selected_id(self):
        tree = Tree({})
        unavailable = registered_homes(tree, ContractBindings(tree), RECORD, [NODE])
        self.assertEqual(unavailable, {"register": LEAN_CUSTODY, "status": "register_unavailable", "sources": []})
        self.assertEqual(trace([row(tfqm_source_ids="")], {}),
                         {"register": LEAN_CUSTODY, "status": "available", "sources": []})

    def test_duplicate_columns_and_missing_cells_cannot_be_an_empty_match(self):
        header = "\t".join(row())
        for text in (header + "\tsource\n", header + "\n" + OLD + "\n"):
            with self.subTest(text=text):
                tree = Tree({LEAN_CUSTODY: text.encode()})
                with self.assertRaisesRegex(ValueError, "ownership"):
                    registered_homes(tree, None, RECORD, [NODE])


if __name__ == "__main__":
    unittest.main()
