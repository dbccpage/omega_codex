import copy
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import unittest

_MODULE_PATH = Path(__file__).resolve().with_name("render_derivations_dag.py")
_SPEC = importlib.util.spec_from_file_location("render_derivations_dag", _MODULE_PATH)
assert _SPEC is not None and _SPEC.loader is not None
rdd = importlib.util.module_from_spec(_SPEC)
sys.modules["render_derivations_dag"] = rdd
_SPEC.loader.exec_module(rdd)


class DerivationsDagIntegrityTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.dag = json.loads(rdd.DAG.read_text(encoding="utf-8"), object_pairs_hook=rdd.unique_object)
        cls.sources = set(
            subprocess.check_output(["git", "ls-tree", "-r", "--name-only", "HEAD"], cwd=rdd.ROOT, text=True).splitlines()
        )

    @staticmethod
    def _read_source(path):
        source = rdd.ROOT / path
        if source.is_file():
            return source.read_text(encoding="utf-8")
        return subprocess.check_output(["git", "cat-file", "blob", f"HEAD:{path}"], cwd=rdd.ROOT, text=True)

    def test_live_dag_passes_verify_and_matches_markdown(self):
        rdd.verify(self.dag, source_files=self.sources, read=self._read_source)
        self.assertEqual(rdd.PAPER.read_text(encoding="utf-8"), rdd.render(self.dag))

    def test_imported_ancestor_in_zero_import_cone_is_refused(self):
        mutated = copy.deepcopy(self.dag)
        exh = next(n for n in mutated["nodes"] if n["id"] == "GOAL-EXH")
        exh["depends_on"].append("GOAL-GLOBAL-GAP")
        with self.assertRaisesRegex(ValueError, "imported node"):
            rdd.verify(mutated, source_files=self.sources, read=self._read_source)

    def test_isolated_node_is_refused(self):
        mutated = copy.deepcopy(self.dag)
        mutated["nodes"].append(
            {
                "id": "ORPHAN-NODE",
                "kind": "record",
                "status": "OPEN",
                "title": "Synthetic disconnected node",
                "holds_on": ["Synthetic isolation check"],
                "depends_on": [],
                "evidence_paths": [],
            }
        )
        with self.assertRaisesRegex(ValueError, "isolated DAG nodes"):
            rdd.verify(mutated, source_files=self.sources, read=self._read_source)

    def test_cycle_is_refused(self):
        mutated = copy.deepcopy(self.dag)
        q6_red = next(n for n in mutated["nodes"] if n["id"] == "Q6-REDUCE")
        q6_red["depends_on"].append("GOAL-N6-EQ-3")
        with self.assertRaises(ValueError):
            rdd.verify(mutated, source_files=self.sources, read=self._read_source)
