"""HTTP surface. Start with: uvicorn frontend.api.app:app"""
from __future__ import annotations

from pathlib import Path

from fastapi import FastAPI, Request
from fastapi.responses import FileResponse, JSONResponse
from pydantic import Field

from ..contracts import Move, ProblemSpec, Proposal, Wire, dump
from ..controllers.sessions import SessionController, UnknownSession
from ..infrastructure import engine

UI = Path(__file__).resolve().parents[1] / "ui"
EXAMPLES = Path(__file__).resolve().parents[2] / "examples"


class PreviewRequest(Wire):
    move: Move
    proposer_id: str = "ui"
    rationale: str = ""


class SessionRecord(Wire):
    schema_: str = Field(alias="schema")
    problem: ProblemSpec
    log: list[Proposal]


class RewriteRequest(Wire):
    rules: list[dict[str, str]]
    source: str
    steps: list[dict[str, str | int]] | None = None


def create_app() -> FastAPI:
    app = FastAPI(title="Symbol Game", version="0.1.0")
    sessions = SessionController()

    @app.exception_handler(engine.EngineError)
    def bad_request(_: Request, error: engine.EngineError):
        return JSONResponse({"error": str(error)}, status_code=422)

    @app.exception_handler(engine.EngineUnavailable)
    def unavailable(_: Request, error: engine.EngineUnavailable):
        return JSONResponse({"error": str(error)}, status_code=503)

    @app.exception_handler(UnknownSession)
    def unknown(_: Request, __: UnknownSession):
        return JSONResponse({"error": "unknown session"}, status_code=404)

    @app.get("/")
    def index():
        return FileResponse(UI / "index.html")

    @app.get("/app.js")
    def script():
        return FileResponse(UI / "app.js", media_type="text/javascript")

    @app.get("/api/capabilities")
    def capabilities():
        return sessions.capabilities()

    @app.get("/api/examples")
    def examples():
        import json

        return {p.stem: json.loads(p.read_text()) for p in sorted(EXAMPLES.glob("*.json"))}

    @app.post("/api/validate")
    def validate(problem: ProblemSpec):
        return engine.call("validate_problem", problem=dump(problem))

    @app.post("/api/sessions")
    def create(problem: ProblemSpec):
        return sessions.create(dump(problem))

    @app.post("/api/sessions/load")
    def load(record: SessionRecord):
        return sessions.load(dump(record))

    @app.get("/api/sessions/{session_id}")
    def view(session_id: str):
        return sessions.view(session_id)

    @app.post("/api/sessions/{session_id}/preview")
    def preview(session_id: str, body: PreviewRequest):
        return sessions.preview(session_id, dump(body.move), body.proposer_id, body.rationale)

    @app.post("/api/sessions/{session_id}/proposals")
    def submit(session_id: str, proposal: Proposal):
        return sessions.submit(session_id, dump(proposal))

    @app.get("/api/sessions/{session_id}/prompt")
    def prompt(session_id: str):
        return sessions.prompt(session_id)

    @app.get("/api/sessions/{session_id}/completion")
    def completion(session_id: str):
        return sessions.complete(session_id)

    @app.get("/api/sessions/{session_id}/export")
    def export(session_id: str):
        return sessions.export(session_id)

    @app.post("/api/rewrite")
    def rewrite(body: RewriteRequest):
        return sessions.rewrite(body.model_dump(exclude_none=True))

    return app


app = create_app()
