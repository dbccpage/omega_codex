import json
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch
from omega_engine_nano.code.imported.regge_walk_qm_gr import screen

HISTORICAL = Path(__file__).resolve().parents[5] / "regge_walk_qm_gr"

class GateTests(unittest.TestCase):
    def test_replay_and_request_tampering(self):
        source = HISTORICAL / 'screen'
        with tempfile.TemporaryDirectory() as folder, patch.object(screen, 'ROOT', Path(folder)):
            for i in range(1,4):
                path = screen.ROOT / f'short-2-{i}.json'
                path.write_bytes((source / path.name).read_bytes())
            self.assertTrue(screen.passed('short'))
            path = screen.ROOT / 'short-2-1.json'
            r = json.loads(path.read_text())
            r['raw_response'] = '[]'
            path.write_text(json.dumps(r))
            self.assertFalse(screen.passed('short'))
            r = json.loads((source / path.name).read_text())
            r['request']['messages'][0]['content'] += ' hint'
            path.write_text(json.dumps(r))
            self.assertFalse(screen.passed('short'))

if __name__ == '__main__': unittest.main()
