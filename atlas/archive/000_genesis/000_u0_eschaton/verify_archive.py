"""Verify the U0 source register and recovered ZIP members. Uses the standard library."""
import csv
import hashlib
import json
import re
from pathlib import Path
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent


def rows(filename):
    with (ROOT / filename).open(encoding="utf-8", newline="") as file:
        return list(csv.DictReader(file, delimiter="\t"))


def check_digest(data, expected, name):
    if hashlib.sha256(data).hexdigest() != expected:
        raise ValueError(f"SHA-256 mismatch for {name}")


def verify_campaign():
    """Verify the twenty runs against the queued prompts and published byte registers."""
    plan = (ROOT / "U0_PLAN_66_75.md").read_text(encoding="utf-8")
    instructions = re.findall(r"^> (.+)$", plan, re.MULTILINE)
    sections = re.findall(
        r"^### (\d+)\. ([^\n]+)\n\n(.*?)(?=\n\n#)",
        plan, re.MULTILINE | re.DOTALL,
    )
    rounds = list(range(66, 76))
    if len(instructions) != 1 or [int(number) for number, _, _ in sections] != rounds:
        raise ValueError("The ten source prompts or shared instruction changed")
    prompts = {
        int(n): f"{instructions[0]}\n\n{n}. {title}\n\n{body}".encode("utf-8")
        for n, title, body in sections
    }
    register = rows("U0_RUNS_66_75.tsv")
    expected = {(n, model) for n in rounds for model in ("astra", "fugu")}
    seen, response_ids = set(), set()
    settings = {"astra": ("gpt-6.2-astra", "max", "128000"),
                "fugu": ("fugu-ultra-v2.0", "xhigh", "1000000")}
    for row in register:
        n, provider = int(row["round"]), row["provider"]
        key = n, provider
        if key not in expected or key in seen:
            raise ValueError(f"Unexpected or repeated campaign run {key}")
        seen.add(key)
        if (row["requested_model"], row["effort"], row["output_cap"]) != settings[provider]:
            raise ValueError(f"Wrong campaign settings for {key}")
        returned = row["returned_model"]
        if provider == "astra":
            model_ok = re.fullmatch(r"gpt-6\.2-astra(?:-\d{4}-\d{2}-\d{2})?", returned)
        else:
            model_ok = returned in ("fugu-ultra-v2.0", "fugu-ultra")
        if not model_ok:
            raise ValueError(f"Unexpected returned model for {key}: {returned}")
        if row["status"] != "completed" or not row["response_id"] or row["response_id"] in response_ids:
            raise ValueError(f"Missing, reused or incomplete provider response for {key}")
        response_ids.add(row["response_id"])
        doc = (ROOT / f"prompt_{n}.md").read_bytes()
        check_digest(doc, row["document_sha256"], f"round {n}")
        for kind, column in (("input", "prompt_sha256"), (provider + "-answer", "answer_sha256")):
            start = f"<!-- begin:round-{n}-{kind} -->\n".encode()
            end = f"\n<!-- end:round-{n}-{kind} -->".encode()
            if doc.count(start) != 1 or doc.count(end) != 1:
                raise ValueError(f"Missing or duplicate {kind} markers for {key}")
            content = doc.split(start, 1)[1].split(end, 1)[0]
            if not content.strip() or (kind == "input" and content != prompts[n]):
                raise ValueError(f"Unexpected {kind} content for {key}")
            check_digest(content, row[column], f"round {n} {kind}")
    if seen != expected:
        raise ValueError(f"Missing campaign runs: {sorted(expected - seen)}")
    return {f"prompt_{n}.md" for n in rounds}, len(register)


def verify_decision_memory():
    """Check the archived study against the reviewed edition and its receipt chain."""
    study = ROOT / "decision_memory"
    review_bytes = (study / "reference_review.json").read_bytes()
    check_digest(review_bytes, "45388192379b9b949ba9e8aaab12f11d434b57d04b3782ec02c4eb3263ede395",
                 "decision-memory reference review")
    review = json.loads(review_bytes)
    check_digest((study / "receipt.json").read_bytes(), review["previous_receipt_sha256"],
                 "original decision-memory receipt")
    check_digest((study / "replay.py").read_bytes(), review["replay_source_sha256"],
                 "reviewed decision-memory replay")
    check_digest((study / "consultations.json").read_bytes(),
                 "9cc286afb31d4fe8bab1050f314c1d4a541a230e77e8a3b870f986c48280dd0a",
                 "decision-memory consultations")


def verify():
    verify_decision_memory()
    register = rows("source-register.tsv")
    round_paths = {f"prompt_{n}.md" for n in (*range(1, 66), "9a")}
    recorded = {row["archive_path"] for row in register}
    campaign_paths, runs = verify_campaign()
    if {p.name for p in ROOT.glob("prompt_*.md")} != round_paths | campaign_paths or not round_paths <= recorded:
        raise ValueError("Numbered round inventory differs from the source edition")
    for row in register:
        name = row["archive_path"]
        path, member_separator, member = name.partition("!/")
        if member_separator:
            with ZipFile(ROOT / path) as archive:
                data = archive.read(member)
        else:
            data = (ROOT / path).read_bytes()
        check_digest(data, row["sha256"], name)

    inventory = rows("genesis/retired-lab-inventory.tsv")
    for name in sorted({row["archive"] for row in inventory}):
        members = [row for row in inventory if row["archive"] == name]
        with ZipFile(ROOT / name) as archive:
            if sorted(archive.namelist()) != sorted(row["original_member"] for row in members):
                raise ValueError(f"Member inventory differs for {name}")
            for row in members:
                member = row["original_member"]
                data = archive.read(member)
                if len(data) != int(row["bytes"]):
                    raise ValueError(f"Size mismatch for {member}")
                check_digest(data, row["sha256"], member)
    return len(round_paths), len(register), len(inventory), len(campaign_paths), runs


if __name__ == "__main__":
    rounds, sources, members, new_rounds, runs = verify()
    print(f"Verified {rounds} historical rounds, {sources} source entries, {members} lab archive members,"
          f" and {new_rounds} new rounds with {runs} complete provider runs. Verified the decision-memory replay and its three records.")
