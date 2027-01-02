"""Line windows for omega_library. No database."""

import unittest

from omega_engine_applications.omega_codex_apps.codex_search.pg_library.library_v2 import _text, spans_for_text


class SpanWindowTests(unittest.TestCase):
    def test_windows_keep_line_numbers_and_overlap(self) -> None:
        lines = [f"line{i} alpha beta" for i in range(1, 11)]
        windows = spans_for_text("\n".join(lines), chunk_words=6, overlap_words=2)
        self.assertGreaterEqual(len(windows), 2)
        self.assertEqual(windows[0]["line_start"], 1)
        self.assertLessEqual(windows[0]["line_end"], 10)
        self.assertGreater(windows[1]["line_start"], 1)
        self.assertIn("alpha", windows[0]["body"])

    def test_empty_text_has_no_spans(self) -> None:
        self.assertEqual(spans_for_text("   \n  "), [])

    def test_catalog_text_strips_nul_before_postgres(self) -> None:
        self.assertEqual(_text("title\x00tail"), "titletail")
        self.assertEqual(_text(None), "")


if __name__ == "__main__":
    unittest.main()
