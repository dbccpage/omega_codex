import json
import unittest

from omega_engine_nano.code.imported.regge_walk_qm_gr.walk2 import prompt, reference, score

GOLD = '[["1/5","-1/10","-3/70","4/35","2/35"],["1/125","3/1000","-27/68600","-64/6125","72/42875"],"9/4900","9/4900"]'


class WalkTests(unittest.TestCase):
    def test_fixed(self):
        self.assertEqual(score(GOLD, 2), "pass")
        self.assertEqual(score(GOLD.replace("1/5", "2/10"), 2), "pass")
        self.assertEqual(score(GOLD, 3), "wrong W")
        self.assertEqual(score(json.dumps(reference(3), default=str), 3), "pass")

    def test_failures(self):
        for bad in [GOLD[:-1], GOLD.replace('"1/5"', '0.2'), GOLD.replace("1/5", "1/0"), "{}"]:
            self.assertEqual(score(bad, 2), "format")
        for old, field in [("-3/70", "W"), ("-64/6125", "T"), ("9/4900", "left")]:
            self.assertEqual(score(GOLD.replace(old, "0"), 2), "wrong " + field)
        self.assertEqual(score(GOLD[:-9] + '"0"]', 2), "wrong right")

    def test_sizes(self):
        messages = [prompt(level, 2) for level in ("full", "compact", "glyph")]
        self.assertEqual(list(map(len, messages)), [344, 196, 154])
        for msg in messages:
            self.assertNotIn("9/4900", msg)
