"""Controls for distinct Git paths and for the meaning of a registered source pair."""

import hashlib
import unittest
from collections import Counter

try:
    from anomalon.omega_engine.operations.operations.dag.taxonomy.source_coverage import coverage
except ImportError:
    from source_coverage import coverage


class Tree:
    def __init__(self, contents):
        self.contents = contents
        self.paths = {path: hashlib.sha1(raw).hexdigest() for path, raw in contents.items()}
        self.reads = Counter()

    def sha256(self, path):
        self.reads[path] += 1
        return hashlib.sha256(self.contents[path]).hexdigest()


class Bindings:
    def __init__(self, statuses, moves=None):
        self.statuses = statuses
        self.moves = moves or {}
        self.lookups = Counter()

    def current_path(self, path):
        return self.moves.get(path, path)

    def matches_edition(self, recorded, current):
        return self.current_path(recorded) == current

    def lookup(self, path):
        self.lookups[path] += 1
        return {"status": self.statuses[path]}


LEAN = "fm/lean/Math/Finite.lean"
RUST = "code/rust/math/finite.rs"
CHECK = "code/rust/tests/check.rs"
PIN = hashlib.sha256(b"source").hexdigest()


def proof(path=LEAN, digest=PIN):
    return {"kind": "lean_decl", "role": "primary_lean_proof", "file": path, "source_sha256": digest}


def implementation(path=RUST):
    return {"kind": "local_disk", "role": "rust_implementation", "path": path, "content_sha256": PIN}


class CoverageTests(unittest.TestCase):
    def test_physical_homes_and_relocated_contracts_count_once(self):
        old = "lean4/OldFinite.lean"
        tree = Tree({LEAN: b"source", RUST: b"source", "lean4/StillHere.lean": b"legacy",
                     "atlas/papers/Recovery.rs": b"archive", "atlas/Bib.lean": b"atlas",
                     "experiments/paper/Proof.lean": b"experiment", "examples/probe.rs": b"other",
                     "fm/lean/Archive/Evidence.lean": b"frozen", "code/rust/math/README.md": b"docs"})
        bindings = Bindings({LEAN: "relocated", RUST: "current"}, {old: LEAN})
        nodes = [{"artifacts": [proof(old), proof(), implementation()]},
                 {"artifacts": [proof(old), implementation()]}]
        result = coverage(tree, iter(nodes), bindings)
        self.assertEqual(result["source_files_by_estate"], {
            "fm/lean": {"lean": 2, "rust": 0}, "code/rust": {"lean": 0, "rust": 1},
            "lean4": {"lean": 1, "rust": 0}, "atlas/papers": {"lean": 0, "rust": 1},
            "atlas": {"lean": 1, "rust": 0}, "experiments": {"lean": 1, "rust": 0},
            "other": {"lean": 0, "rust": 1}})
        lean = result["artifact_roles"]["primary_lean_proof"]
        self.assertEqual((lean["locators"], lean["recorded_source_paths"],
                          lean["recorded_paths_missing_at_recorded_location"],
                          lean["distinct_present_sources_after_relocation"], lean["recorded_paths_unresolved"]),
                         (3, 2, 1, 1, 0))
        self.assertEqual(lean["source_digest_by_locator"], {"match": 3})
        self.assertEqual(result["direct_source_contracts"], {"lean": {"relocated": 1}, "rust": {"current": 1}})
        self.assertEqual(result["native_nodes"]["with_at_least_one_digest_and_contract_bound_source_on_each_side"], 2)
        self.assertEqual(bindings.lookups, {LEAN: 1, RUST: 1})
        self.assertEqual(sum(tree.reads.values()), 1)

    def test_checks_upstream_and_documents_do_not_supply_native_implementation(self):
        tree = Tree({LEAN: b"source", CHECK: b"check", RUST: b"implementation"})
        bindings = Bindings({LEAN: "current", CHECK: "stale", RUST: "current"})
        check = {"kind": "rust_check", "role": "rust_check", "file": CHECK,
                 "receipt_path": "dag/receipts/check.json", "bound_sha256": PIN}
        upstream = dict(implementation(), role="tfq_primary_rust_module")
        paper = {"kind": "local_disk", "role": "document_reference", "path": RUST}
        # A separate claim cites the Rust implementation. Sharing a source cannot connect the claims.
        nodes = [{"artifacts": [proof(), check, upstream, paper]}, {"artifacts": [implementation()]}]
        result = coverage(tree, nodes, bindings)
        counts = result["native_nodes"]
        self.assertEqual(counts["with_primary_lean_and_rust_check_without_implementation"], 1)
        self.assertEqual(counts["with_primary_lean_and_rust_implementation"], 0)
        self.assertEqual(result["artifact_roles"]["rust_check"]["source_digest_by_locator"], {"receipt_target": 1})
        self.assertEqual(tree.reads[CHECK], 0)
        self.assertEqual(result["artifact_roles"]["tfq_primary_rust_module"]["source_digest_by_locator"],
                         {"mismatch": 1})

    def test_current_contract_cannot_replace_a_conflicting_relocation_pin(self):
        old = "lean4/OldFinite.lean"
        tree = Tree({LEAN: b"source", RUST: b"source"})
        bindings = Bindings({LEAN: "current", RUST: "current"}, {old: LEAN})
        bindings.matches_edition = lambda recorded, current: False
        result = coverage(tree, [{"artifacts": [proof(old), implementation()]}], bindings)
        self.assertEqual(result["native_nodes"]["with_at_least_one_digest_and_contract_bound_source_on_each_side"], 0)
        self.assertEqual(result["artifact_roles"]["primary_lean_proof"]["source_digest_by_locator"],
                         {"relocation_edition_mismatch": 1})

    def test_current_contract_cannot_replace_a_stale_dag_source_digest(self):
        tree = Tree({LEAN: b"source", RUST: b"edited"})
        bindings = Bindings({LEAN: "current", RUST: "current"})
        result = coverage(tree, [{"artifacts": [proof(), implementation()]}], bindings)
        self.assertEqual(result["native_nodes"]["with_primary_lean_and_rust_implementation"], 1)
        self.assertEqual(result["native_nodes"]["with_at_least_one_digest_and_contract_bound_source_on_each_side"], 0)
        rust = result["artifact_roles"]["rust_implementation"]
        self.assertEqual(rust["source_digest_by_locator"], {"mismatch": 1})
        self.assertEqual(rust["contracts_by_distinct_source"], {"current": 1})

    def test_stale_digest_contract_missing_and_wrong_kind_remain_visible(self):
        missing = "lean4/Missing.lean"
        tree = Tree({LEAN: b"source", RUST: b"source"})
        bindings = Bindings({LEAN: "current", RUST: "stale", missing: "source_missing"})
        fake = dict(proof(), kind="external_uri")
        nodes = [{"artifacts": [proof(), implementation()]},
                 {"artifacts": [proof(digest="0" * 64), proof(missing), proof(digest=None), fake]}]
        result = coverage(tree, nodes, bindings)
        self.assertEqual(result["native_nodes"]["with_primary_lean_and_rust_implementation"], 1)
        self.assertEqual(result["native_nodes"]["with_at_least_one_digest_and_contract_bound_source_on_each_side"], 0)
        lean = result["artifact_roles"]["primary_lean_proof"]
        self.assertEqual(lean["source_digest_by_locator"],
                         {"match": 1, "mismatch": 1, "source_missing": 1, "unrecorded": 1})
        self.assertEqual(lean["without_typed_source_path"], 1)
        self.assertEqual(lean["recorded_paths_unresolved"], 1)
        self.assertEqual(result["direct_source_contracts"],
                         {"lean": {"current": 1, "source_missing": 1}, "rust": {"stale": 1}})


if __name__ == "__main__":
    unittest.main()
