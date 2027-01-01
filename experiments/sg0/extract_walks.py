"""Same split as regge_walk/extracted/extract.py, for the three other walk folders.

Run: python3 extract_walks.py  (needs PyYAML). Rewrites <folder>/extracted/.
"""
import hashlib
import json
import re
import runpy
import shutil
from pathlib import Path

import yaml

HERE = Path(__file__).resolve().parent
BASE = runpy.run_path(str(HERE / "regge_walk" / "extracted" / "extract.py"))
slug, yaml_text = BASE["slug"], BASE["yaml_text"]


class Walk:
    def __init__(self, folder, prefix):
        self.root, self.prefix = HERE / folder, prefix
        self.out = self.root / "extracted"
        self.used = {kind: set() for kind in ("prompt", "antibody", "operad", "response")}
        for name in ("prompts", "responses", "antibodies", "operads"):  # keeps README.md
            shutil.rmtree(self.out / name, ignore_errors=True)
        (self.out / "prompts").mkdir(parents=True)

    def prompt(self, label, text, meta):
        """Write one prompt file and return (digest, file name)."""
        digest = hashlib.sha256(text.encode("utf-8")).hexdigest()
        target = self.out / "prompts" / f"{self.prefix}_prompt_{slug(label, self.used['prompt'])}.yaml"
        target.write_text(yaml_text(digest, meta, text), encoding="utf-8", newline="")
        loaded = yaml.safe_load(target.read_bytes())
        assert loaded["prompt"] == text and loaded["sha256"] == digest, target
        return digest, target.name

    def response(self, label, prompt, text, meta):
        """Write one golden response file, linked to the prompt that elicited it."""
        digest = hashlib.sha256(text.encode("utf-8")).hexdigest()
        folder = self.out / "responses"
        folder.mkdir(exist_ok=True)
        target = folder / f"{self.prefix}_response_{slug(label, self.used['response'])}.yaml"
        full_meta = {"prompt_sha256": prompt[0], "prompt_file": prompt[1], **meta}
        target.write_text(yaml_text(digest, full_meta, text, key="response"), encoding="utf-8", newline="")
        loaded = yaml.safe_load(target.read_bytes())
        assert loaded["response"] == text and loaded["sha256"] == digest, target
        assert loaded["prompt_sha256"] == prompt[0] and loaded["prompt_file"] == prompt[1], target
        return digest, target.name

    def item(self, kind, label, prompt, basis, **fields):
        folder = self.out / {"antibody": "antibodies", "operad": "operads"}[kind]
        folder.mkdir(exist_ok=True)
        target = folder / f"{self.prefix}_{kind}_{slug(label, self.used[kind])}.json"
        data = {"prompt_sha256": prompt[0], "prompt_file": prompt[1], "fk_basis": basis, **fields}
        target.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


def qm_gr():
    """Every call has a receipt; repeated trials send the same text, so one prompt file per text.
    Each receipt still gets its own response file: trials can return different replies."""
    walk, calls = Walk("regge_walk_qm_gr", "reggewalk"), {}
    for screen in ("screen", "bound_screen", "next_screen"):
        for receipt in sorted((walk.root / screen).glob("*.json")):
            data = json.loads(receipt.read_text(encoding="utf-8"))
            (message,) = data["request"]["messages"]
            calls.setdefault(message["content"], []).append((screen, data, str(receipt.relative_to(walk.root))))
    for text, uses in calls.items():
        screen, data, _ = uses[0]
        name = {"screen": "screen", "bound_screen": "bound", "next_screen": "next"}[screen]
        spin = f"j{data['spin']}" if screen == "screen" else ""
        prompt = walk.prompt(f"{name} {data['level']} {spin}".removeprefix("screen "), text,
                              {"step": f"{screen} {data['level']} spin {data['spin']}",
                               "sources": [u[2] for u in uses]})
        for screen, data, relpath in uses:
            name = {"screen": "screen", "bound_screen": "bound", "next_screen": "next"}[screen]
            walk.response(f"{name} {data['level']} {data['spin']} t{data['trial']}", prompt,
                          data.get("raw_response", ""),
                          {"step": f"{screen} {data['level']} spin {data['spin']} trial {data['trial']}",
                           "source": relpath, "finish": data.get("finish"), "checks": data.get("checks")})


def section(text, start, end):
    begin = text.index(start)
    return text[begin:text.index(end, begin + len(start))].strip().removesuffix("---").strip()


def research_logs():
    walk = Walk("research_logs", "researchlogs")
    by_name = {}
    for source in sorted(walk.root.glob("*_prompt.txt")) + sorted(walk.root.glob("NSE0_*.yaml")):
        stem = source.stem.removesuffix("_prompt")
        text = source.read_bytes().decode("utf-8")
        by_name[stem] = (walk.prompt(stem, text, {"step": stem, "source": source.name}), text)

    # Libraries written into the NSE0 prompts. Each later prompt repeats the earlier rows.
    rows = {}
    for stem in sorted(k for k in by_name if k.startswith("NSE0")):
        prompt, text = by_name[stem]
        for name, sep, rule in re.findall(r"^\s*((?:op|ab)\d{3})\s*([:|])\s*(.+?)\s*$", text, re.M):
            rows.setdefault((name, rule), []).append((prompt, stem))
    for (name, rule), uses in rows.items():
        walk.item("operad" if name.startswith("op") else "antibody", f"{name} {rule}", uses[0][0],
                  "defined in the text of this prompt", also_in_prompt_sha256=[u[0][0] for u in uses[1:]],
                  name=name, rule=rule, source=f"{uses[0][1]}.yaml")

    # Definitions the models gave in reply. (response, kind, name, from heading, to heading)
    replies = [
        ("sg_meta_001", "operad", "COMP", "- **O1 `COMP`**", "- **O2 "),
        ("sg_meta_001", "operad", "QUOT", "- **O2 `QUOT`**", "- **O3 "),
        ("sg_meta_001", "operad", "REP-SWITCH", "- **O3 `REP-SWITCH`**", "Antibodies:"),
        ("sg_meta_001", "antibody", "FUTURE-QUOTIENT", "- **A1 ", "- **A2 "),
        ("sg_meta_001", "antibody", "UNDIRECTED-REACH", "- **A2 ", "- **A3 "),
        ("sg_meta_001", "antibody", "FINITE-UNIVERSAL", "- **A3 ", "### 6."),
        ("sg_meta_002", "operad", "QUOT-MOVE", "## 4. Operad delta", "## 5."),
        ("sg_meta_002", "antibody", "DEMAND-SOUND-NOT-CONGRUENT", "## 5. Antibody delta", "**Refinement result"),
        ("rw_001", "operad", "Boundary-Evaluation", "## 8. At most one new operad", "## 9."),
        ("rw_001", "antibody", "Holonomy-Is-Not-Geometric-Curvature", "## 9. At most one new antibody", "## 10."),
    ]
    for stem, kind, name, start, end in replies:
        source = f"{stem}_response.md"
        definition = section((walk.root / source).read_text(encoding="utf-8"), start, end)
        walk.item(kind, name, by_name[stem][0], "reported in the response to this prompt",
                  name=name, definition=definition, source=source)

    # One golden response file per recorded reply. NSE0_SG007-010 have no response.md:
    # their replies were folded into the next prompt's accumulated state, not kept verbatim.
    for stem in ("rw_001", "sg_meta_001", "sg_meta_002"):
        source = f"{stem}_response.md"
        walk.response(f"{stem} response", by_name[stem][0],
                      (walk.root / source).read_text(encoding="utf-8"), {"step": stem, "source": source})


def two_rules():
    walk = Walk("the_two_rules", "tworules")
    prompts = {}
    for folder in sorted(walk.root.glob("expedition_i/TR-*")):
        record = json.loads((folder / "record.json").read_text(encoding="utf-8"))
        step = folder.name
        prompts[step] = walk.prompt(f"{step.replace('-', '')} {record['basin']}",
                                    (folder / "prompt.txt").read_bytes().decode("utf-8"),
                                    {"step": step, "basin": record["basin"],
                                     "source": str((folder / "prompt.txt").relative_to(walk.root))})
        response_source = folder / "response.md"
        walk.response(f"{step.replace('-', '')} {record['basin']} response", prompts[step],
                      response_source.read_bytes().decode("utf-8"),
                      {"step": step, "basin": record["basin"],
                       "source": str(response_source.relative_to(walk.root))})
    # Only TR-006 was asked for, and returned, an antibody. No reply defines an operad.
    source = "expedition_i/TR-006/response.md"
    reply = json.loads((walk.root / source).read_text(encoding="utf-8"))
    walk.item("antibody", "stale receipt admission", prompts["TR-006"],
              "reported in the response to this prompt", step="TR-006", source=source,
              record_status="malformed", definition=reply)


if __name__ == "__main__":
    qm_gr()
    research_logs()
    two_rules()
