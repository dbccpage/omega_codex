"""Unit tests for Omega Engine Prompt Intake Pipeline & Quantum Density Matrix Characterization."""

from __future__ import annotations

import unittest

from omega_pipelines.omega_engine_prompt_intake_pipeline import (
    OmegaEnginePromptIntakePipeline,
    PromptVerdict,
    UnifiedTraceEntry,
    DDAEmissionCollision,
    emit_dda_module,
)


class TestOmegaEnginePromptIntakePipeline(unittest.TestCase):
    def test_density_matrix_dimensions_28_to_364(self):
        """Test prompt density matrix characterization across 28-dim to 364-dim bounds."""
        prompt = "How many rabbits will exist a time t=10 if we evaluate a simple rabbit growth differential equation..."

        # 1. 28-dim density matrix
        p28 = OmegaEnginePromptIntakePipeline(target_dim=28)
        dm28, sum28 = p28.characterize_prompt_density_matrix(prompt)
        self.assertEqual(sum28.dim, 28)
        self.assertGreater(sum28.purity, 0.0)
        self.assertLessEqual(sum28.purity, 1.0)
        self.assertGreaterEqual(sum28.entropy_bits, 0.0)
        self.assertGreaterEqual(sum28.l1_coherence, 0.0)
        self.assertTrue(sum28.matrix_hash.startswith("sha256:"))

        # 2. 364-dim density matrix
        p364 = OmegaEnginePromptIntakePipeline(target_dim=364)
        dm364, sum364 = p364.characterize_prompt_density_matrix(prompt)
        self.assertEqual(sum364.dim, 364)
        self.assertGreater(sum364.purity, 0.0)
        self.assertLessEqual(sum364.purity, 1.0)

        # 3. Invalid dimension rejected
        with self.assertRaises(ValueError):
            OmegaEnginePromptIntakePipeline(target_dim=14)

    def test_process_prompt_generates_unified_trace_entry(self):
        """Test process_prompt generates valid Unified Global Trace record."""
        pipeline = OmegaEnginePromptIntakePipeline(target_dim=28)
        raw_prompt = "Calculate the energy levels of a perturbed harmonic oscillator."

        entry = pipeline.process_prompt(raw_prompt)
        self.assertIsInstance(entry, UnifiedTraceEntry)
        self.assertTrue(entry.trace_id)
        self.assertTrue(entry.prompt_hash.startswith("sha256:"))
        self.assertEqual(entry.raw_prompt, raw_prompt)

        # Perception analysis fields
        self.assertIn("entropy", entry.perception)
        self.assertIn("coherence", entry.perception)
        self.assertIn("decidability", entry.perception)

        # Forge SBE metrics
        self.assertEqual(entry.forge_sbe.dim, 28)

        # Verdict
        self.assertIn(entry.verdict, list(PromptVerdict))

        # Dict conversion
        d = entry.to_dict()
        self.assertEqual(d["verdict"]["verdict"], entry.verdict.value)
        self.assertEqual(d["verdict"]["authority_effect"], "None")

    def test_backward_compatible_dda_emission(self):
        """Test legacy emit_dda_module adapter behavior."""
        import tempfile
        import os

        with tempfile.TemporaryDirectory() as tmpdir:
            path = os.path.join(tmpdir, "module.py")
            emit_dda_module(path, "print('dda')\n")
            self.assertTrue(os.path.exists(path))

            # Collision raises DDAEmissionCollision
            with self.assertRaises(DDAEmissionCollision):
                emit_dda_module(path, "print('collision')\n", overwrite=False)

            # Overwrite succeeds
            emit_dda_module(path, "print('overwritten')\n", overwrite=True)


if __name__ == "__main__":
    unittest.main()
