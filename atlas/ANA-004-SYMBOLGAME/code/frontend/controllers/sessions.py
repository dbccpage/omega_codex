"""Use cases as the interface sees them. Every answer about state comes from
replaying the session through the engine."""
from __future__ import annotations

import secrets
import threading
from typing import Any

from ..domain.session import Session
from ..infrastructure import engine

MAX_SESSIONS = 200


class UnknownSession(KeyError):
    pass


class SessionController:
    def __init__(self) -> None:
        self._sessions: dict[str, Session] = {}
        self._lock = threading.Lock()

    def _get(self, session_id: str) -> Session:
        try:
            return self._sessions[session_id]
        except KeyError:
            raise UnknownSession(session_id) from None

    def _store(self, session: Session) -> str:
        if len(self._sessions) >= MAX_SESSIONS:
            raise engine.EngineError("session limit reached")
        session_id = secrets.token_hex(8)
        self._sessions[session_id] = session
        return session_id

    def create(self, problem: dict) -> dict:
        engine.call("validate_problem", problem=problem)
        with self._lock:
            session_id = self._store(Session(problem))
        return {"session_id": session_id, **self.view(session_id)}

    def view(self, session_id: str) -> dict:
        s = self._get(session_id)
        return engine.call("replay", problem=s.problem, log=list(s.log))

    def preview(self, session_id: str, move: dict, proposer_id: str, rationale: str = "") -> dict:
        s = self._get(session_id)
        return engine.call(
            "preview", problem=s.problem, log=list(s.log), move=move,
            proposer_id=proposer_id, rationale=rationale,
        )

    def submit(self, session_id: str, proposal: dict) -> dict:
        """Append the proposal, accepted or refused, and return the verdict on it."""
        with self._lock:
            candidate = self._get(session_id).extended(proposal)
            replay = engine.call("replay", problem=candidate.problem, log=list(candidate.log))
            self._sessions[session_id] = candidate
        return {"verdict": replay["verdicts"][-1], **replay}

    def prompt(self, session_id: str) -> dict:
        s = self._get(session_id)
        return engine.call("prompt", problem=s.problem, log=list(s.log))

    def complete(self, session_id: str, **limit: int) -> dict:
        """Proposals from the engine's search. None is submitted here."""
        s = self._get(session_id)
        return engine.call("complete", problem=s.problem, log=list(s.log), **limit)

    def export(self, session_id: str) -> dict:
        return self._get(session_id).to_record()

    def load(self, record: dict) -> dict:
        """Replay a recorded session. State is recomputed, never read from the record."""
        session = Session.from_record(record)
        replay = engine.call("replay", problem=session.problem, log=list(session.log))
        with self._lock:
            session_id = self._store(session)
        return {"session_id": session_id, **replay}

    capabilities = staticmethod(lambda: engine.call("capabilities"))

    def rewrite(self, request: dict) -> Any:
        command = "rewrite_replay" if "steps" in request else "rewrite_reach"
        return engine.call(command, **request)
