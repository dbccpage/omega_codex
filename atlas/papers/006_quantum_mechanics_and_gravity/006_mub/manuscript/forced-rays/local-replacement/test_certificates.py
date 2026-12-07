"""Negative controls for cuts, coverage, colors and clique decisions."""
import gzip
from itertools import combinations
import json
import shutil
import struct
import tempfile
import unittest
from pathlib import Path

from graphs import find_six, validate
from verify import HERE, Label, SCALE, audit, inside, nonorthogonal, read_labels, read_seed


class Controls(unittest.TestCase):
    def test_closed_and_wrapped_bins(self):
        # Half-widths include half a bin. Midpoint 29 is at the upper
        # admissible boundary in coordinate two; midpoint 31 straddles it.
        self.assertTrue(inside((129,29,191,127,115)))
        self.assertFalse(inside((129,31,191,127,115)))
        self.assertTrue(inside((129,15,165,127,115)))
        self.assertFalse(inside((129,15,163,127,115)))

    def test_malformed_and_missing_cover(self):
        for bins,owners,colors in [
            (bytes([2,1,1,1,1]),b"\0\0",b"\0"),
            (bytes([1]*5),b"",b"\0"),
            (bytes([1]*5),b"\1\0",b"\0"),
            (bytes([1]*5),b"\0\0",b"\5"),
            (bytes([1]*10),b"\0"*4,b"\0"),
            (bytes([1]*5),b"\0\0",b"\0\0"),
        ]:
            with self.subTest(bins=bins,owners=owners,colors=colors), self.assertRaises(ValueError):
                read_labels(bins,owners,colors)

    def test_orthogonal_pair_not_separated(self):
        # Three phase differences 0 and three 96 make the sum exactly zero.
        points = bytes([1]*5+[1,1,97,97,97])
        with self.assertRaisesRegex(ValueError,"same-color"):
            audit(points,struct.pack("<HH",0,1),b"\0\0")
        self.assertEqual(audit(points,struct.pack("<HH",0,1),b"\0\1")["monochromatic_pairs"],2)

    def test_self_pair_and_witness_changes(self):
        broad = Label((1,)*5,1000*SCALE,0)
        self.assertFalse(nonorthogonal(broad,broad))
        data=HERE/"data"
        with tempfile.TemporaryDirectory() as tmp:
            folder=Path(tmp)
            for n in ["results.json","2312.bins.gz","2312.owners.gz","2312.colors"]:
                shutil.copyfile(data/n,folder/n)
            colors=folder/"2312.colors"
            colors.write_bytes(bytes(len(colors.read_bytes())))
            with self.assertRaisesRegex(ValueError,"digest"):
                read_seed(folder,2312)
            with self.assertRaisesRegex(ValueError,"same-color"):
                audit(gzip.decompress((folder/"2312.bins.gz").read_bytes()),
                      gzip.decompress((folder/"2312.owners.gz").read_bytes()), colors.read_bytes())

    def test_graph_countermodels(self):
        for rows in ([1],[2,0],[4,0]):
            with self.assertRaises(ValueError):
                validate(rows)
        for n,exists in [(5,False),(6,True),(7,True)]:
            rows=[((1<<n)-1)^(1<<i) for i in range(n)]
            validate(rows)
            ans=find_six(rows)
            self.assertEqual(ans is not None,exists)
            if ans is not None:
                self.assertEqual(len(set(ans)),6)
                self.assertTrue(all(rows[i] >> j & 1 for i,j in combinations(ans,2)))

if __name__=="__main__":
    unittest.main()
