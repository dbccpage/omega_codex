"""Two-task probe of gpt-6.2-astra (effort=max) for a QM + GR + qualia experiment design.

Task 1: ask the model what the best question is (the question that would make an advanced
        frontier LLM design an experiment combining QM, GR, and qualia in both the
        adjectival and adverbial senses). The model must return it between
        <QUESTION> ... </QUESTION> tags.
Task 2: send that returned question back, unchanged, as the prompt and record the answer.

Credentials: OPENAI_API_KEY is read from the repo .env (never printed or written).
Each invocation writes its four output files to a new qualia-qm-gr-* directory in the
current working directory. Install openai and python-dotenv to run the probe.
"""
from __future__ import annotations

import json
import os
import re
import sys
import tempfile
import time
from pathlib import Path

from dotenv import load_dotenv
from openai import OpenAI

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
load_dotenv(REPO / ".env", override=False)
MODEL = "gpt-6.2-astra"
EFFORT = "max"

EXAMPLE_QUESTION = (
    "Design an experiment where QM, GR, and human decision making as a duo is made while "
    "standing, arguing, and thinking and the choice is between two colors: red or green. "
    "Use spaceships, black holes, and your imagination to give me an experiment that teases "
    "out adverbial and adjectival qualia together with QM and GR required."
)

TASK1_PROMPT = f"""I want to ask an advanced frontier LLM to design a physics problem or thought
experiment that must combine three things at once: quantum mechanics (QM), general relativity (GR),
and qualia, where qualia are treated in BOTH the adjectival sense (the experience has a quality,
for example 'the red-ness' that a state has) and the adverbial sense (the experiencing is done in a
manner, for example 'sensing redly', a mode of the act rather than a property of an object).

Here is an example of the kind of question I would write myself:

\"\"\"{EXAMPLE_QUESTION}\"\"\"

TASK: Write the best version of this question, i.e. the question that most reliably makes a
frontier LLM produce a rigorous, non-vague, testable-in-principle experiment in which neither QM nor
GR nor the adjectival/adverbial qualia distinction can be removed without destroying the
design. Requirements for your rewritten question:
- It must force the answer to say, for each of QM, GR, and each qualia reading, what observable or
  record would differ if that ingredient were removed (a necessity check).
- It must ask for explicit separation of what is physics (derivable, with formulas or a stated
  model), what is a modelling assumption, and what is speculation about experience.
- It must ask for a concrete decision protocol (the red/green choice or a better binary choice) with
  timing, who/what is in which frame, and what is recorded.
- It must ask for a section stating what the experiment does NOT establish about consciousness.
- It may keep or improve the spaceship / black hole / standing, arguing, thinking imagery.

Return: (1) a short rationale (under 200 words) for the changes you made to my example, and
(2) the final question between the literal tags <QUESTION> and </QUESTION>. The text between the tags
will be sent back to you verbatim as the prompt of a second task, so it must be self-contained."""


def client() -> OpenAI:
    key = os.environ.get("OPENAI_API_KEY", "").strip()
    if not key:
        sys.exit("OPENAI_API_KEY missing from environment/.env")
    return OpenAI(api_key=key)


def run(c: OpenAI, prompt: str, tag: str, output_dir: Path) -> tuple[str, dict]:
    resp = c.responses.create(
        model=MODEL,
        input=prompt,
        reasoning={"effort": EFFORT},
        max_output_tokens=64000,
        background=True,
    )
    print(f"[{tag}] queued {resp.id}", flush=True)
    t0 = time.monotonic()
    while getattr(resp, "status", None) in ("queued", "in_progress"):
        if time.monotonic() - t0 > 3600:
            raise TimeoutError(f"{tag} exceeded 3600s")
        time.sleep(10)
        resp = c.responses.retrieve(response_id=resp.id)
    if resp.status != "completed":
        raise RuntimeError(f"{tag} ended status={resp.status} error={getattr(resp,'error',None)}")
    usage = getattr(resp, "usage", None)
    meta = {
        "response_id": resp.id,
        "model": MODEL,
        "effort": EFFORT,
        "status": resp.status,
        "seconds": round(time.monotonic() - t0, 1),
        "usage": usage.model_dump() if usage is not None and hasattr(usage, "model_dump") else None,
        "prompt": prompt,
        "output_text": resp.output_text or "",
    }
    (output_dir / f"{tag}_response.json").write_text(json.dumps(meta, indent=2), encoding="utf-8")
    print(f"[{tag}] completed in {meta['seconds']}s usage={meta['usage']}", flush=True)
    return meta["output_text"], meta


def main() -> int:
    c = client()
    output_dir = Path(tempfile.mkdtemp(prefix="qualia-qm-gr-", dir=Path.cwd()))
    print(f"Writing probe results to {output_dir}", flush=True)
    out1, _ = run(c, TASK1_PROMPT, "task1", output_dir)
    match = re.search(r"<QUESTION>(.*?)</QUESTION>", out1, re.S)
    if not match or out1.count("<QUESTION>") != 1 or out1.count("</QUESTION>") != 1:
        print("Task 1 must return exactly one <QUESTION> block.", file=sys.stderr)
        return 2
    question = match.group(1).strip()
    if not question:
        print("Task 1 returned an empty question.", file=sys.stderr)
        return 2
    (output_dir / "task1_question.txt").write_text(question + "\n", encoding="utf-8")
    out2, _ = run(c, question, "task2", output_dir)
    (output_dir / "task2_answer.md").write_text(out2, encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
