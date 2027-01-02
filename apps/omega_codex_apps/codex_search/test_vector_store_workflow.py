"""Tests for numbered overflow store discovery, rollover naming, and dynamic catalog headers."""

from __future__ import annotations

import json
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import MagicMock, patch

from omega_engine_applications.omega_codex_apps.codex_search import vector_store_workflow as vsw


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

    def test_omega_atlas_papers_discovery_and_section_partitioning(self) -> None:
        expected_dir = (vsw.REPO_ROOT / "atlas" / "papers").resolve()
        self.assertEqual(vsw.OMEGA_ATLAS_ARCHIVE, expected_dir)
        self.assertTrue(vsw.OMEGA_ATLAS_ARCHIVE.is_dir())
        md_files = list(vsw.OMEGA_ATLAS_ARCHIVE.rglob("*.md"))
        self.assertGreater(len(md_files), 0)
        self.assertTrue((vsw.OMEGA_ATLAS_ARCHIVE / "GENESIS.md").is_file())

        specs = {(c, s): sr for c, _, s, sr, _, _, _ in vsw.REPO_SECTION_SPECS}
        self.assertEqual(specs[("omega_codex", "atlas_archive")], vsw.REPO_ROOT / "atlas" / "papers")
        self.assertEqual(specs[("tfqm", "atlas_archive")], vsw.TFQM_REPO_ROOT / "atlas" / "archive")

        self.assertTrue(
            vsw._belongs_to_other_section("omega_codex", "atlas", vsw.REPO_ROOT / "atlas" / "papers" / "GENESIS.md")
        )
        self.assertFalse(
            vsw._belongs_to_other_section("omega_codex", "atlas", vsw.REPO_ROOT / "atlas" / "README.md")
        )

    def test_cmd_catalog_preserves_atlas_papers_vs_tfqm_archive_subtrees(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_dir:
            tmp_path = Path(tmp_dir)
            inv_path = tmp_path / "remote_inventory.json"
            tsv_path = tmp_path / "vector_store_documents.tsv"
            md_path = tmp_path / "VECTOR_STORE_DOCUMENT_INDEX.md"
            inv_payload = {
                "generated_at": "2026-12-06T00:00:00+00:00",
                "stores": [
                    {
                        "id": "vs_001",
                        "name": "anomalon_vec_store_001",
                        "files": [
                            {
                                "id": "file-omega",
                                "filename": "omega.md",
                                "bytes": 10,
                                "status": "completed",
                                "attributes": {
                                    "corpus": "omega_codex",
                                    "section": "atlas_archive",
                                    "orig_ext": ".md",
                                    "repo_path": "atlas/papers/000_genesis/README.md",
                                    "sha256": "abc",
                                },
                            },
                            {
                                "id": "file-tfqm",
                                "filename": "tfqm.md",
                                "bytes": 10,
                                "status": "completed",
                                "attributes": {
                                    "corpus": "tfqm",
                                    "section": "atlas_archive",
                                    "orig_ext": ".md",
                                    "repo_path": "atlas/archive/001_legacy/README.md",
                                    "sha256": "def",
                                },
                            },
                        ],
                    }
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
            index_md = md_path.read_text(encoding="utf-8")
            self.assertIn("omega_codex/atlas/papers/000_genesis", index_md)
            self.assertIn("tfqm/atlas/archive/001_legacy", index_md)

    def test_build_omega_markdown_discovers_atlas_papers_and_excludes_from_atlas(self) -> None:
        with tempfile.TemporaryDirectory() as tmp_dir:
            tmp_path = Path(tmp_dir)
            repo_root = tmp_path / "repo"
            papers_file = repo_root / "atlas" / "papers" / "000_genesis" / "sample.md"
            atlas_file = repo_root / "atlas" / "README.md"
            papers_file.parent.mkdir(parents=True, exist_ok=True)
            papers_file.write_text("# Sample paper\n", encoding="utf-8")
            atlas_file.write_text("# Atlas root\n", encoding="utf-8")

            state_dir = tmp_path / "state"
            gen_dir = tmp_path / "generated_md"
            specs = (
                ("omega_codex", repo_root, "atlas_archive", repo_root / "atlas" / "papers", frozenset({".md"}), "omega_codex", "omega_atlas_archive"),
                ("omega_codex", repo_root, "atlas", repo_root / "atlas", frozenset({".md"}), "omega_codex", "omega_atlas"),
            )
            with (
                patch.object(vsw, "REPO_ROOT", repo_root),
                patch.object(vsw, "OMEGA_ATLAS_ARCHIVE", (repo_root / "atlas" / "papers").resolve()),
                patch.object(vsw, "STATE_DIR", state_dir),
                patch.object(vsw, "GENERATED_MD_DIR", gen_dir),
                patch.object(vsw, "LOCAL_MANIFEST_PATH", state_dir / "local_corpus_manifest.json"),
                patch.object(vsw, "ANA_LIBRARY_DIR", tmp_path / "no_ana"),
                patch.object(vsw, "REPO_SECTION_SPECS", specs),
                patch.object(vsw, "_get_git_head_sha_for", return_value="deadbeef"),
            ):
                ana_items, repo_items, summary = vsw.build_omega_markdown()

            self.assertEqual(ana_items, [])
            self.assertEqual(summary["repo_sections"]["omega_codex:atlas_archive"]["total"], 1)
            self.assertEqual(summary["repo_sections"]["omega_codex:atlas"]["total"], 1)
            by_sec = {it.attributes["section"]: it.attributes["repo_path"] for it in repo_items}
            self.assertEqual(by_sec["atlas_archive"], "atlas/papers/000_genesis/sample.md")
            self.assertEqual(by_sec["atlas"], "atlas/README.md")


if __name__ == "__main__":
    unittest.main()
