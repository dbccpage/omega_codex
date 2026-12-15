import os
import sys
import json
import datetime
from fastapi import FastAPI
from fastapi.responses import HTMLResponse, JSONResponse
from pydantic import BaseModel

# Hardening path configurations: ensure our parent folder is in python path
current_dir = os.path.dirname(os.path.abspath(__file__))
python_root = os.path.abspath(os.path.join(current_dir, ".."))
sys.path.insert(0, python_root)

from omega_engines.anomalon_engine import run_anomalon_review  # noqa: E402

app = FastAPI(title="Omega Engine Symbol Game Execution Dashboard")

# Templates path
templates_dir = os.path.join(current_dir, "templates")


@app.get("/", response_class=HTMLResponse)
def get_dashboard():
    index_path = os.path.join(templates_dir, "index.html")
    if os.path.exists(index_path):
        with open(index_path, "r", encoding="utf-8") as f:
            return HTMLResponse(content=f.read())
    return HTMLResponse(
        content="<h3>Index template not found. Ensure templates/index.html is created.</h3>",
        status_code=404,
    )


class AnomalonReviewRequest(BaseModel):
    textType: str
    text: str


@app.post("/api/anomalon/review")
def run_anomalon_review_endpoint(req: AnomalonReviewRequest):
    try:
        result = run_anomalon_review(req.textType, req.text)
        return JSONResponse(content=result)
    except Exception as e:
        return JSONResponse(content={"error": str(e)}, status_code=500)


class SymbolGameSolveRequest(BaseModel):
    prompt: str
    problem: str = ""
    max_iterations: int = 2
    dephasing_p: float = 0.5
    provider: str = ""  # ollama | groq | cerebras | anthropic | mock | "" (auto)
    mode: str = "proofer"  # candidate_ideas | proofer | operator


def write_dag_line(filepath: str, data: dict):
    # Ensure folder exists
    os.makedirs(os.path.dirname(filepath), exist_ok=True)
    with open(filepath, "a", encoding="utf-8") as f:
        log_entry = {"timestamp": datetime.datetime.utcnow().isoformat() + "Z", **data}
        f.write(json.dumps(log_entry) + "\n")


@app.post("/api/execute")
def execute_pipeline(req: SymbolGameSolveRequest):
    try:
        from omega_pipelines.symbol_game_orchestrator import SymbolGameOrchestrator

        # Normalize and map mode
        mode_str = req.mode.lower()
        if "ideas" in mode_str or "candidate" in mode_str or "mode_1" in mode_str:
            mapped_mode = "candidate_ideas"
        elif "operator" in mode_str or "tower" in mode_str or "mode_5" in mode_str:
            mapped_mode = "operator"
        else:
            mapped_mode = "proofer"

        orchestrator = SymbolGameOrchestrator(
            mode=mapped_mode,
            seed=req.prompt,
            provider=req.provider or None,
            dephasing_p=req.dephasing_p,
        )
        result = orchestrator.execute()
        return JSONResponse(content=result)
    except Exception as e:
        import traceback

        traceback.print_exc()
        return JSONResponse(
            content={"error": str(e), "status": "failed"}, status_code=500
        )


@app.get("/api/dag")
def get_dag_logs():
    dag_path = os.path.join(python_root, "execution_dag.jsonl")
    if not os.path.exists(dag_path):
        return JSONResponse(content=[])
    try:
        logs = []
        with open(dag_path, "r", encoding="utf-8") as f:
            for line in f:
                if line.strip():
                    logs.append(json.loads(line))
        return JSONResponse(content=logs)
    except Exception as e:
        return JSONResponse(content={"error": str(e)}, status_code=500)


@app.delete("/api/dag")
def clear_dag_logs():
    dag_path = os.path.join(python_root, "execution_dag.jsonl")
    try:
        if os.path.exists(dag_path):
            os.remove(dag_path)
        return JSONResponse(
            content={"status": "success", "message": "DAG logs cleared."}
        )
    except Exception as e:
        return JSONResponse(content={"error": str(e)}, status_code=500)


if __name__ == "__main__":
    import uvicorn

    # Start the server on localhost:8000
    uvicorn.run(app, host="127.0.0.1", port=8000)
