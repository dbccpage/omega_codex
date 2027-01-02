import json
import subprocess
import sys
import unittest
from pathlib import Path

HISTORICAL = Path(__file__).resolve().parents[5] / "regge_walk_qm_gr"

class ReplayTests(unittest.TestCase):
    def test_all_historical_receipts(self):
        for folder in ('screen', 'next_screen'):
            for path in (HISTORICAL / folder).glob('*.json'):
                with self.subTest(path=path):
                    receipt = json.loads(path.read_text(encoding='utf-8'))
                    run = subprocess.run([sys.executable, '-m', 'omega_engine_nano.code.imported.regge_walk_qm_gr.replay', str(path)],
                                         capture_output=True, text=True)
                    self.assertEqual(json.loads(run.stdout), receipt['checks'])
                    self.assertIn(run.returncode, (0, 1))

    def test_import_has_no_calls(self):
        run = subprocess.run([sys.executable, '-c',
                              'from omega_engine_nano.code.imported.regge_walk_qm_gr import next_prompts, next_screen'],
                             capture_output=True, text=True)
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertEqual(run.stdout, '')

if __name__ == '__main__':
    unittest.main()
