"""Split the Regge Walk records into one file per prompt, antibody and operad.

Run from anywhere: python3 extract.py  (needs PyYAML for the round-trip check).
Reads only the walk folder; rewrites prompts/, antibodies/ and operads/ here.
"""
import hashlib
import json
import re
import shutil
from pathlib import Path

import yaml

OUT = Path(__file__).resolve().parent
WALK = OUT.parent
KINDS = {"antibodies": "antibody", "operads": "operad"}


def slug(text, used):
    """At most 15 characters; a numeric tail separates repeats."""
    base = re.sub(r"[^a-z0-9]+", "-", text.lower()).strip("-")
    candidate, n = base[:15].rstrip("-"), 1
    while candidate in used:
        n += 1
        candidate = base[: 15 - len(f"-{n}")].rstrip("-") + f"-{n}"
    used.add(candidate)
    return candidate


def yaml_text(digest, meta, text, key="prompt"):
    head = f"sha256: {digest}\n" + "".join(f"{k}: {json.dumps(v)}\n" for k, v in meta.items())
    keep = "+" if text.endswith("\n\n") else "" if text.endswith("\n") else "-"
    body = "".join(f"  {line}\n" if line else "\n" for line in text.removesuffix("\n").split("\n"))
    return f"{head}{key}: |2{keep}\n{body}"


def title_of(step, kind, text):
    if kind == "eval":
        text = text[text.index("WALK SPEC:"):]
    found = re.search(rf"^(?:ROUND )?{step}\s*[:—-]\s*(.+)$", text, re.M)
    if not found and kind == "main":
        found = re.search(rf"^#+ .*{step}\b\W+(.+)$", text, re.M)
    return found.group(1) if found else "prompt"


def prompts():
    used, by_step = set(), {}
    for folder in sorted(WALK.glob("expedition_*/RW-*")):
        step = folder.name
        for name, kind in (("prompt.txt", ""), ("prompt_main.txt", "main"), ("prompt_eval.txt", "eval")):
            source = folder / name
            if not source.exists():
                continue
            raw = source.read_bytes()
            text, digest = raw.decode("utf-8"), hashlib.sha256(raw).hexdigest()
            stem = step.lower().replace("-", "")
            label = " ".join(filter(None, [stem, kind, title_of(step, kind, text)]))
            target = OUT / "prompts" / f"reggewalk_prompt_{slug(label, used)}.yaml"
            meta = {"step": step, "role": kind or "research", "source": str(source.relative_to(WALK))}
            target.write_text(yaml_text(digest, meta, text), encoding="utf-8", newline="")
            loaded = yaml.safe_load(target.read_bytes())
            assert loaded["prompt"] == text, target
            assert hashlib.sha256(loaded["prompt"].encode()).hexdigest() == loaded["sha256"], target
            by_step[(step, kind)] = (digest, target.name, text)
    return by_step


def responses(by_step):
    """One golden response file per recorded reply, linked to the prompt that elicited it."""
    used = set()
    for folder in sorted(WALK.glob("expedition_*/RW-*")):
        step = folder.name
        for name, kind in (("response.md", ""), ("response_main.md", "main"), ("response_eval.md", "eval")):
            source = folder / name
            if not source.exists():
                continue
            raw = source.read_bytes()
            text, digest = raw.decode("utf-8"), hashlib.sha256(raw).hexdigest()
            prompt_digest, prompt_file, _ = by_step[(step, kind)]
            stem = step.lower().replace("-", "")
            label = " ".join(filter(None, [stem, kind, "response"]))
            target = OUT / "responses" / f"reggewalk_response_{slug(label, used)}.yaml"
            meta = {"prompt_sha256": prompt_digest, "prompt_file": prompt_file,
                    "step": step, "role": kind or "research", "source": str(source.relative_to(WALK))}
            target.write_text(yaml_text(digest, meta, text, key="response"), encoding="utf-8", newline="")
            loaded = yaml.safe_load(target.read_bytes())
            assert loaded["response"] == text, target
            assert hashlib.sha256(loaded["response"].encode()).hexdigest() == loaded["sha256"], target
            assert loaded["prompt_sha256"] == prompt_digest and loaded["prompt_file"] == prompt_file, target


def emit(kind, used, name, fields):
    label = re.sub(r"^(AB|OP)-(REVIEW: |RW2: |RW2-SCREEN: )?", "", name)
    target = OUT / kind / f"reggewalk_{KINDS[kind]}_{slug(label, used[kind])}.json"
    target.write_text(json.dumps(fields, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


def link(prompt, basis):
    return {"prompt_sha256": prompt[0] if prompt else None,
            "prompt_file": prompt[1] if prompt else None, "fk_basis": basis}


def sections(markdown, prefix):
    for match in re.finditer(rf"^## ({prefix}[^\n]*)\n(.*?)(?=^#|^---|\Z)", markdown, re.M | re.S):
        yield match.group(1).strip(), match.group(2).strip()


def main():
    for folder in ("prompts", "responses", *KINDS):
        shutil.rmtree(OUT / folder, ignore_errors=True)
        (OUT / folder).mkdir()
    by_step = prompts()
    responses(by_step)
    used = {kind: set() for kind in KINDS}

    # 1. Items each walk step reported in its own record.
    for folder in sorted(WALK.glob("expedition_*/RW-*")):
        step = folder.name
        record = json.loads((folder / "record.json").read_text(encoding="utf-8"))
        prompt = by_step.get((step, "")) or by_step[(step, "main")]
        for kind in KINDS:
            for item in record.get(kind) or []:
                emit(kind, used, item["name"], {
                    **link(prompt, "reported in the response to this prompt"),
                    "step": step, "source": str((folder / "record.json").relative_to(WALK)), **item})

    # 2. Items written into the Expedition II prompt itself (directive sections VI and VII).
    mains = [by_step[key] for key in sorted(by_step) if key[1] == "main"]
    for kind, prefix in (("antibodies", "AB"), ("operads", "OP")):
        for name, rule in re.findall(rf"^({prefix}-[A-Z-]+): (.+)$", mains[0][2], re.M):
            line = f"{name}: {rule}"
            emit(kind, used, name, {
                **link(mains[0], "defined in the text of this prompt"),
                "also_in_prompt_sha256": [p[0] for p in mains[1:] if line in p[2]],
                "name": name, "rule": rule.strip(), "source": "expedition_ii/directive.md"})

    # 3. The scan-checked antibody kept as its own file in the walk folder.
    source = "antibody_abx_ledger_group_notation_v1.md"
    emit("antibodies", used, "ABX-LEDGER-GROUP-NOTATION-001", {
        **link(by_step[("RW-006", "")], "first observed in the response to this prompt"),
        "name": "ABX-LEDGER-GROUP-NOTATION-001", "source": source,
        "definition": (WALK / source).read_text(encoding="utf-8")})

    # 4. Items the later review wrote into antibodies_and_operads.md.
    kept = (WALK / "antibodies_and_operads.md").read_text(encoding="utf-8")
    for kind, prefix in (("antibodies", "AB-REVIEW: "), ("operads", "OP-RW2: ")):
        for name, definition in sections(kept, prefix):
            steps = sorted(set(re.findall(r"RW-0\d\d", definition)))
            emit(kind, used, name, {
                **link(None, "written by the later review across several steps; no single prompt"),
                "cited_prompt_sha256": {s: (by_step.get((s, "")) or by_step[(s, "main")])[0] for s in steps},
                "name": name, "definition": definition, "source": "antibodies_and_operads.md"})
    for name, definition in re.findall(r"^- \*\*AB-RW2-SCREEN: (.+?)\.\*\*\s*(.*?)(?=^- \*\*|\Z)", kept, re.M | re.S):
        emit("antibodies", used, f"AB-RW2-SCREEN: {name}", {
            **link(None, "from the second walk (regge_walk_qm_gr), which has no prompt in this folder"),
            "name": f"AB-RW2-SCREEN: {name}", "definition": " ".join(definition.split()),
            "source": "antibodies_and_operads.md"})


if __name__ == "__main__":
    main()
