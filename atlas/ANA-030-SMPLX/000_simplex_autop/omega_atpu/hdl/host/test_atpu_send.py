"""Host preflight and receipt regressions; no serial device is used."""

import hashlib
import io
import json
import struct
import tempfile
import unittest
import zlib
from contextlib import redirect_stdout
from pathlib import Path
from unittest.mock import MagicMock, patch

import atpu_send as sender


class HostTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.directory = Path(self.tmp.name)
        self.bitstream = self.directory / "board.bin"
        self.bitstream.write_bytes(b"test bitstream, not physical board evidence")
        self.receipt = self.directory / "receipt.json"
        self.write_vectors()

    def write_vectors(self, frames="1a7b00001\n", expected="0100000000\n", count=1, words=1):
        files = {"frames.hex": frames.encode(), "expected.hex": expected.encode()}
        for name, data in files.items():
            (self.directory / name).write_bytes(data)
        self.hashes = {name: hashlib.sha256(data).hexdigest() for name, data in files.items()}
        self.manifest = {
            "schema": "omega_atpu.hdl_vectors.v1",
            "frames": count,
            "words": words,
            "sha256": self.hashes,
        }
        self.save_manifest()

    def save_manifest(self):
        (self.directory / "manifest.json").write_text(json.dumps(self.manifest), encoding="utf-8")

    def invoke(self, serial, *extra):
        args = [
            "--port",
            "TEST",
            "--bitstream",
            str(self.bitstream),
            "--receipt",
            str(self.receipt),
            "--tag-base",
            "7",
            *extra,
        ]
        with patch.object(sender, "VEC", self.directory):
            return sender.main(args, open_serial=serial.Serial)

    def test_empty_vectors_are_refused_before_opening_the_port(self):
        self.write_vectors("", "", count=0, words=0)
        serial = MagicMock()
        self.assertEqual(self.invoke(serial), 2)
        serial.Serial.assert_not_called()
        self.assertFalse(self.receipt.exists())

    def test_tampered_vectors_are_refused_before_opening_the_port(self):
        for filename in ["frames.hex", "expected.hex"]:
            with self.subTest(filename=filename):
                self.write_vectors()
                (self.directory / filename).write_text("0000000000\n", encoding="ascii")
                serial = MagicMock()
                self.assertEqual(self.invoke(serial), 2)
                serial.Serial.assert_not_called()

    def test_missing_bitstream_cannot_produce_an_unbound_receipt(self):
        self.bitstream.unlink()
        serial = MagicMock()
        self.assertEqual(self.invoke(serial), 2)
        serial.Serial.assert_not_called()
        self.assertFalse(self.receipt.exists())

    def test_word_encoding_and_last_marker_are_checked_without_truncation(self):
        for text in [
            "3a7b00001\n",
            "-00000001\n",
            "1\n",
            "0a7b00001\n",
            "2000000000\n",
        ]:
            with self.subTest(text=text), self.assertRaises(ValueError):
                sender.load_frames(text)

    def test_manifest_counts_and_verdict_width_are_checked(self):
        for frames, words, expected in [
            (2, 1, "0100000000\n"),
            (1, 2, "0100000000\n"),
            (1, 1, "0100\n"),
            (1, 1, ""),
        ]:
            with self.subTest(frames=frames, words=words, expected=expected):
                self.write_vectors(expected=expected, count=frames, words=words)
                with self.assertRaises(ValueError):
                    sender.load_vectors(self.directory)

    def test_success_hashes_the_bytes_loaded_before_serial_io(self):
        serial = MagicMock()
        port = serial.Serial.return_value.__enter__.return_value
        bitstream_sha = hashlib.sha256(self.bitstream.read_bytes()).hexdigest()

        request = struct.pack("<III", 1, 7, 0xA7B00001)

        def reply(_):
            self.bitstream.write_bytes(b"changed after preflight")
            (self.directory / "frames.hex").write_text("changed", encoding="ascii")
            return self.reply_for(request)

        port.read.side_effect = reply
        with redirect_stdout(io.StringIO()) as report:
            self.assertEqual(self.invoke(serial), 0)
        self.assertIn("kind=injected_transport", report.getvalue())
        port.write.assert_called_once_with(request)
        receipt = json.loads(self.receipt.read_text(encoding="utf-8"))
        self.assertEqual(receipt["frames_sent"], 1)
        self.assertEqual(receipt["frames_hex_sha256"], self.hashes["frames.hex"])
        self.assertEqual(receipt["expected_hex_sha256"], self.hashes["expected.hex"])
        self.assertEqual(receipt["input_bitstream_sha256"], bitstream_sha)
        self.assertTrue(receipt["rows"][0]["ok"])

    def test_injected_transport_cannot_issue_board_evidence(self):
        request = struct.pack("<III", 1, 7, 0xA7B00001)
        for code, status in [(1, 0), (2, 1)]:
            with self.subTest(code=code):
                serial = MagicMock()
                port = serial.Serial.return_value.__enter__.return_value
                port.read.return_value = self.reply_for(request, code=code)
                with redirect_stdout(io.StringIO()) as report:
                    self.assertEqual(self.invoke(serial), status)
                receipt = json.loads(self.receipt.read_text(encoding="utf-8"))
                self.assertEqual(receipt["kind"], "injected_transport")
                self.assertEqual(receipt["schema"], "omega_atpu.hdl_injected_transport_run.v1")
                self.assertEqual((receipt["requested_port"], receipt["requested_baud"]), ("TEST", 115200))
                self.assertFalse({"port", "baud", "bitstream_sha256"}.intersection(receipt))
                self.assertEqual(receipt["rows"][0]["ok"], status == 0)
                self.assertIn("kind=injected_transport", report.getvalue())
                if status:
                    self.assertIn("injected transport 0200000000", report.getvalue())

    @staticmethod
    def reply_for(request, code=1, a=0, b=0, tag=7, crc=None):
        crc = zlib.crc32(request) if crc is None else crc
        return b"V" + struct.pack("<BHHII", code, a, b, tag, crc)

    def test_reply_not_bound_to_the_request_is_refused(self):
        request = struct.pack("<III", 1, 7, 0xA7B00001)
        for name, reply in [
            ("wrong tag", self.reply_for(request, tag=8)),
            ("wrong crc", self.reply_for(request, crc=zlib.crc32(request) ^ 1)),
            ("short", self.reply_for(request)[:13]),
            ("bad lead byte", b"W" + self.reply_for(request)[1:]),
        ]:
            with self.subTest(name=name):
                serial = MagicMock()
                port = serial.Serial.return_value.__enter__.return_value
                port.read.return_value = reply
                self.assertEqual(self.invoke(serial), 1)
                receipt = json.loads(self.receipt.read_text(encoding="utf-8"))
                self.assertEqual((receipt["frames_sent"], receipt["timeouts"]), (1, 1))
                self.assertFalse(receipt["rows"][0]["ok"])

    def test_simulation_crc_log_is_checked_against_zlib(self):
        request = struct.pack("<III", 1, 7, 0xA7B00001)
        log = self.directory / "uart_crc.log"
        with patch.object(sender, "VEC", self.directory):
            log.write_text(f"0 7 {zlib.crc32(request):08x}\n", encoding="ascii")
            self.assertEqual(sender.check_sim_log(log), 0)
            log.write_text(f"0 7 {zlib.crc32(request) ^ 1:08x}\n", encoding="ascii")
            self.assertEqual(sender.check_sim_log(log), 1)
            log.write_text("", encoding="ascii")
            self.assertEqual(sender.check_sim_log(log), 1)

    def test_timeout_stops_before_a_delayed_reply_can_be_misattributed(self):
        self.write_vectors("1a7b00001\n1a7b00001\n", "0100000000\n0100000000\n", 2, 2)
        serial = MagicMock()
        port = serial.Serial.return_value.__enter__.return_value
        port.read.return_value = b""
        self.assertEqual(self.invoke(serial), 1)
        port.write.assert_called_once()
        receipt = json.loads(self.receipt.read_text(encoding="utf-8"))
        self.assertEqual((receipt["frames_sent"], receipt["timeouts"]), (1, 1))

    def test_bad_numeric_options_are_refused(self):
        for option, value in [
            ("--limit", "-1"),
            ("--baud", "0"),
            ("--timeout-ms", "0"),
            ("--tag-base", str(1 << 32)),
        ]:
            serial = MagicMock()
            with self.subTest(option=option), self.assertRaises(SystemExit) as error:
                self.invoke(serial, option, value)
            self.assertEqual(error.exception.code, 2)
            serial.Serial.assert_not_called()


if __name__ == "__main__":
    unittest.main()
