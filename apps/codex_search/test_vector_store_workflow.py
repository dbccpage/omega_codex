"""Tests for numbered overflow store discovery, rollover naming, and dynamic catalog headers."""

from __future__ import annotations

import json
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import MagicMock, patch

from apps.codex_search import vector_store_workflow as vsw


class VectorStoreDiscoveryAndCatalogTests(unittest.TestCase):
    def test_discover_account_stores_ignores_named_sibling_and_admits_numbered_overflow(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_dir:
            tmp_path = Path(tmp_dir)
            cfg_path = tmp_path / "stores_config.json"
            cfg = {
                "primary_store_id": "vs_001",
                "stores": [
                    {"id": "vs_001", "name": "anomalon_vec_store_001", "role": "primary"},
                    {"id": "vs_002", "name": "anomalon_vec_store_002", "role": "overflow"},
                ],
                "max_files_per_store": 9950,
            }
            cfg_path.write_text(json.dumps(cfg), encoding="utf-8")

            client = MagicMock()
            client.vector_stores.list.return_value = [
                SimpleNamespace(id="vs_001", name="anomalon_vec_store_001", created_at=1),
                SimpleNamespace(id="vs_002", name="anomalon_vec_store_002", created_at=2),
                SimpleNamespace(id="vs_gen", name="anomalon_vec_store_genesis", created_at=3),
                SimpleNamespace(id="vs_other", name="unrelated_store", created_at=4),
                SimpleNamespace(id="vs_003", name="anomalon_vec_store_003", created_at=5),
            ]

            with patch.object(vsw, "STORES_CONFIG_PATH", cfg_path):
                updated = vsw._discover_account_stores(client, cfg)

            names = [s["name"] for s in updated["stores"]]
            self.assertEqual(
                names,
                ["anomalon_vec_store_001", "anomalon_vec_store_002", "anomalon_vec_store_003"],
            )
            self.assertNotIn("vs_gen", [s["id"] for s in updated["stores"]])

    def test_create_next_store_uses_highest_numbered_index_even_with_named_entries(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_dir:
            cfg_path = Path(tmp_dir) / "stores_config.json"
            cfg = {
                "primary_store_id": "vs_001",
                "stores": [
                    {"id": "vs_001", "name": "anomalon_vec_store_001", "role": "primary"},
                    {"id": "vs_002", "name": "anomalon_vec_store_002", "role": "overflow"},
                    {"id": "vs_custom", "name": "anomalon_vec_store_custom", "role": "overflow"},
                ],
                "max_files_per_store": 9950,
            }
            cfg_path.write_text(json.dumps(cfg), encoding="utf-8")

            client = MagicMock()
            client.vector_stores.create.side_effect = lambda name: SimpleNamespace(id="vs_003", name=name)

            with patch.object(vsw, "STORES_CONFIG_PATH", cfg_path):
                new_id = vsw._create_next_store(client, cfg)

            self.assertEqual(new_id, "vs_003")
            client.vector_stores.create.assert_called_once_with(name="anomalon_vec_store_003")
            saved = json.loads(cfg_path.read_text(encoding="utf-8"))
            self.assertEqual(saved["stores"][-1]["name"], "anomalon_vec_store_003")

    def test_cmd_catalog_lists_dynamic_store_names_in_heading(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_dir:
            tmp_path = Path(tmp_dir)
            inv_path = tmp_path / "remote_inventory.json"
            tsv_path = tmp_path / "vector_store_documents.tsv"
            md_path = tmp_path / "VECTOR_STORE_DOCUMENT_INDEX.md"
            inv_payload = {
                "generated_at": "2026-11-25T00:00:00+00:00",
                "stores": [
                    {"id": "vs_001", "name": "anomalon_vec_store_001", "files": []},
                    {"id": "vs_002", "name": "anomalon_vec_store_002", "files": []},
                    {
                        "id": "vs_003",
                        "name": "anomalon_vec_store_003",
                        "files": [
                            {
                                "id": "file-123",
                                "filename": "paper.md",
                                "bytes": 42,
                                "status": "completed",
                                "attributes": {
                                    "corpus": "literature",
                                    "section": "ana_markdown",
                                    "orig_ext": ".md",
                                    "source_name": "paper.md",
                                    "sha256": "abc",
                                },
                            }
                        ],
                    },
                ],
            }
            inv_path.write_text(json.dumps(inv_payload), encoding="utf-8")

            with (
                patch.object(vsw, "REMOTE_INVENTORY_PATH", inv_path),
                patch.object(vsw, "DOCUMENTS_TSV_PATH", tsv_path),
                patch.object(vsw, "DOCUMENT_INDEX_MD_PATH", md_path),
            ):
                rc = vsw.cmd_catalog(SimpleNamespace())

            self.assertEqual(rc, 0)
            heading = md_path.read_text(encoding="utf-8").splitlines()[0]
            self.assertIn("`anomalon_vec_store_001`", heading)
            self.assertIn("`anomalon_vec_store_002`", heading)
            self.assertIn("`anomalon_vec_store_003`", heading)


if __name__ == "__main__":
    unittest.main()
