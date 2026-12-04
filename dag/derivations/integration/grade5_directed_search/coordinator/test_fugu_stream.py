"""Sakana Responses SSE fixtures; no provider calls."""
import io
import json
import unittest
from unittest.mock import patch

from . import fugu_stream
from .fugu_stream import FuguStreamError, read_response


def envelope(kind, obj):
    return b"event: " + kind.encode() + b"\r\ndata: " + json.dumps({"type": kind, **obj}).encode() + b"\r\n\r\n"


class FuguStreamTests(unittest.TestCase):
    def test_created_id_is_durable_before_next_event_and_complete_response_survives(self):
        created = envelope("response.created", {"response": {"id": "resp-fixture", "status": "in_progress"}})
        delta = envelope("response.output_text.delta", {"response_id": "resp-fixture", "delta": "partial"})
        final = {"id": "resp-fixture", "status": "completed", "model": "fugu-ultra-v2.0",
                 "output": [{"type": "message", "content": [{"type": "output_text", "text": "proof"}]}],
                 "usage": {"input_tokens": 1, "output_tokens": 2,
                           "output_tokens_details": {"orchestration_output_tokens": 9}}}
        header = b"\xef\xbb\xbf: keepalive\r\nretry: 9999\r\n\r\n"
        wire = header + created + delta + envelope("response.completed", {"response": final})
        notices, chunks = [], []
        stream = io.BytesIO(wire)
        actual = read_response(stream, lambda i: notices.append((i, stream.tell())), chunks.append)
        self.assertEqual(notices, [("resp-fixture", len(header + created))])
        self.assertEqual(b"".join(chunks), wire)
        self.assertEqual(json.loads(actual), final)

    def test_truncation_after_id_preserves_only_id(self):
        first = envelope("response.created", {"response": {"id": "resp_first"}})
        incomplete = b'data: {"type":"response.completed","response":{"id":"resp_first","status":"completed"}}\n'
        for tail in (b"", incomplete, b"data: [DONE]\n\n"):
            with self.subTest(tail=tail[:10]):
                ids = []
                with self.assertRaises(FuguStreamError):
                    read_response(io.BytesIO(first + tail), ids.append)
                self.assertEqual(ids, ["resp_first"])

    def test_every_other_terminal_is_retained_without_an_invented_charge(self):
        for status in ("incomplete", "failed", "cancelled"):
            with self.subTest(status=status):
                final = {"id": "resp-test", "status": status, "error": {"code": "test"}}
                raw = envelope("response." + status, {"response": final})
                ids = []
                self.assertEqual(json.loads(read_response(io.BytesIO(raw), ids.append)), final)
                self.assertEqual(ids, ["resp-test"])

    def test_mismatched_ids_status_or_event_and_malformed_payload_refuse(self):
        start = envelope("response.created", {"response": {"id": "resp-test"}})
        cases = [
            envelope("response.completed", {"response": {"id": "resp-other", "status": "completed"}}),
            envelope("response.completed", {"response": {"id": "resp-test", "status": "failed"}}),
            envelope("response.completed", {"response": {"status": "completed"}}),
            b'event: response.created\ndata: {"type":"error"}\n\n',
            b'data: {"type":"response.created","response_id":"sk-secret-fake"}\n\n',
            b'data: {"type":"error","message":"private-provider-message"}\n\n',
            b'data: invalid-private-plaintext\n\n',
        ]
        for tail in cases:
            ids = []
            with self.subTest(tail=tail[:20]), self.assertRaises(FuguStreamError) as e:
                read_response(io.BytesIO(start + tail), ids.append)
            self.assertEqual(ids, ["resp-test"])
            self.assertNotIn("private", str(e.exception))
            self.assertNotIn("sk-secret", str(e.exception))

    def test_multiple_data_lines_and_message_event(self):
        wire = (b'event: message\ndata: {"type":"response.completed",\n'
                b'data: "response":{"id":"resp_t","status":"completed"}}\n\n')
        ids = []
        self.assertEqual(json.loads(read_response(io.BytesIO(wire), ids.append))["id"], "resp_t")

    def test_overlong_frame_is_rejected_before_dispatch_to_journal(self):
        chunks = []
        with patch.object(fugu_stream, "_MAX_EVENT_BYTES", 8), self.assertRaises(FuguStreamError):
            read_response(io.BytesIO(b"data: invalidlong"), self.fail, chunks.append)
        self.assertEqual(chunks, [])

    def test_durable_id_callback_failure_aborts_without_consuming_next_event(self):
        start = envelope("response.created", {"response": {"id": "resp-test"}})
        stream = io.BytesIO(start + envelope("response.completed", {"response": {"id": "resp-test", "status": "completed"}}))
        def fail_commit(_):
            raise OSError("journal unavailable")
        with self.assertRaisesRegex(OSError, "journal unavailable"):
            read_response(stream, fail_commit)
        self.assertEqual(stream.tell(), len(start))
