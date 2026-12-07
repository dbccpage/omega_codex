"""Validate and package the recovered APS draft. No network or scientific inference."""

from pathlib import Path
from urllib.parse import urlsplit
import argparse
import hashlib
import json
import re
import shutil

ROOT = Path(__file__).resolve().parent
ID = re.compile(r"^[A-Za-z][A-Za-z0-9_-]{0,79}$")
SHA = re.compile(r"[a-f0-9]{64}")
CLAIM_STATUSES = {
    "definition",
    "theorem",
    "computed",
    "empirical",
    "assumption",
    "interpretation",
    "open",
    "illustrative",
}


def https_url(value):
    if type(value) is not str or any(
        c.isspace() or ord(c) < 32 or ord(c) == 127 for c in value
    ):
        return False
    try:
        p = urlsplit(value)
        return (
            p.scheme == "https"
            and bool(p.hostname)
            and p.username is None
            and p.password is None
            and (p.port is None or 0 < p.port < 65536)
        )
    except ValueError:
        return False


def validate(data, publication=False):
    errors = []

    def require(ok, message):
        if not ok:
            errors.append(message)

    def text(value, label, maximum=3000):
        ok = type(value) is str and bool(value.strip()) and len(value) <= maximum
        if ok:
            try:
                value.encode("utf-8")
            except UnicodeError:
                ok = False
        require(ok, f"{label}: missing, empty or too long")
        return ok

    if type(data) is not dict:
        return ["content must be an object"]
    require(
        type(data.get("schema_version")) is int and data["schema_version"] == 1,
        "schema_version must be integer 1",
    )
    for key in ("id", "version", "title", "eyebrow", "promise", "boundary"):
        text(data.get(key), key)
    require(
        type(data.get("id")) is str and bool(ID.fullmatch(data["id"])),
        "invalid course ID",
    )
    require(
        data.get("status") in ("illustrative", "draft", "approved"),
        "invalid course status",
    )
    if publication:
        require(
            data.get("status") == "approved",
            "publication requires approved course status",
        )
    approval_required = publication or data.get("status") == "approved"
    collections = {}
    for key in ("source_documents", "claims", "beats", "threads"):
        rows = data.get(key)
        if type(rows) is not list or not rows or any(type(r) is not dict for r in rows):
            errors.append(f"{key} must be a nonempty list of objects")
            continue
        ids = [r.get("id") for r in rows]
        if any(type(i) is not str or not ID.fullmatch(i) for i in ids):
            errors.append(f"{key}: invalid IDs")
            continue
        require(len(set(ids)) == len(ids), f"{key}: duplicate IDs")
        collections[key] = {r["id"]: r for r in rows}
    if len(collections) != 4 or any("duplicate IDs" in e for e in errors):
        return errors
    sources, claims, beats, posts = (
        collections[k] for k in ("source_documents", "claims", "beats", "threads")
    )

    def references(value, available, label, nonempty=True):
        ok = (
            type(value) is list
            and (bool(value) or not nonempty)
            and all(type(v) is str for v in value)
        )
        if ok:
            ok = len(set(value)) == len(value) and all(v in available for v in value)
        require(ok, f"{label}: invalid references")

    require(1 <= len(posts) <= 5, "Threads launch must contain 1 to 5 posts")
    for source in sources.values():
        label = "source " + source["id"]
        text(source.get("title"), label + ".title")
        loc = source.get("location")
        if text(loc, label + ".location"):
            if "://" in loc or re.match(
                r"^(javascript|data|file|vbscript):", loc.strip(), re.I
            ):
                require(https_url(loc), label + ": unsafe source URL")
            if approval_required:
                require(
                    https_url(loc),
                    label + ": publication needs a reader-facing HTTPS source URL",
                )
        require(
            type(source.get("approved")) is bool, label + ": approval must be boolean"
        )
        digest = source.get("sha256")
        require(
            digest is None or (type(digest) is str and bool(SHA.fullmatch(digest))),
            label + ": invalid SHA256",
        )
        if approval_required:
            require(source.get("approved") is True, label + " not approved")
            require(
                type(digest) is str and bool(SHA.fullmatch(digest)),
                label + " needs SHA256",
            )
    for claim in claims.values():
        label = "claim " + claim["id"]
        for key in ("statement", "status", "locator", "boundary"):
            text(claim.get(key), label + "." + key)
        require(
            type(claim.get("status")) is str and claim["status"] in CLAIM_STATUSES,
            label + ": unregistered status",
        )
        require(
            type(claim.get("source_id")) is str and claim["source_id"] in sources,
            label + ": missing source",
        )
        require(
            type(claim.get("approved")) is bool, label + ": approval must be boolean"
        )
        if approval_required:
            require(claim.get("approved") is True, label + " not approved")
    ordered = list(beats.values())
    known = set()
    for i, beat in enumerate(ordered):
        label = "beat " + beat["id"]
        for key in (
            "label",
            "kicker",
            "title",
            "setup",
            "reveal",
            "explanation",
            "math",
            "boundary",
        ):
            text(beat.get(key), label + "." + key)
        require(
            beat.get("type") in ("choice", "allocation", "read"),
            label + ": unsupported interaction",
        )
        require(
            beat.get("visual", "none") in ("none", "boxes"),
            label + ": unsupported visual",
        )
        require(
            beat.get("visual") != "boxes" or beat.get("type") == "choice",
            label + ": boxes belong to the fixed choice example",
        )
        require(
            beat.get("next")
            == (ordered[i + 1]["id"] if i + 1 < len(ordered) else None),
            label + ": stale next/order",
        )
        references(
            beat.get("prerequisites"), known, label + ".prerequisites", nonempty=False
        )
        references(beat.get("claim_ids"), claims, label + ".claim_ids")
        if beat.get("type") == "choice":
            opts = beat.get("options")
            if (
                type(opts) is not list
                or not 2 <= len(opts) <= 4
                or any(type(o) is not dict for o in opts)
            ):
                errors.append(label + ": invalid choices")
            else:
                ids = [o.get("id") for o in opts]
                valid = all(type(v) is str and ID.fullmatch(v) for v in ids)
                require(
                    valid and len(set(ids)) == len(ids) if valid else False,
                    label + ": invalid choice IDs",
                )
                require(
                    type(beat.get("answer_id")) is str and beat["answer_id"] in ids,
                    label + ": missing answer",
                )
                for option in opts:
                    for key in ("label", "feedback"):
                        text(option.get(key), label + ".option." + key)
        if beat.get("type") == "allocation":
            total, initial = beat.get("total"), beat.get("initial")
            require(
                type(total) is int
                and 1 <= total <= 100
                and type(initial) is int
                and 0 <= initial <= total,
                label + ": invalid allocation bounds",
            )
        known.add(beat["id"])
    for i, post in enumerate(posts.values(), 1):
        label = "post " + post["id"]
        body = post.get("body")
        if text(body, label + ".body", 500):
            require(
                len(body.encode("utf-16-le")) // 2 <= 500, label + ": UTF16 overflow"
            )
            require(body.startswith(f"{i}/{len(posts)} "), label + ": stale numbering")
        require(
            type(post.get("target_beat")) is str and post["target_beat"] in beats,
            label + ": invalid landing target",
        )
        references(post.get("claim_ids"), claims, label + ".claim_ids")
    return errors


def package(data, output=None, publication=False):
    errors = validate(data, publication=publication)
    if errors:
        raise ValueError("\n".join(errors))
    dest = Path(output) if output is not None else ROOT / "dist"
    dest.mkdir(parents=True, exist_ok=True)
    for name in ("index.html", "styles.css", "app.js"):
        if (dest / name).resolve() != (ROOT / "dist" / name).resolve():
            shutil.copyfile(ROOT / "dist" / name, dest / name)
    payload = json.dumps(
        data, ensure_ascii=True, separators=(",", ":"), allow_nan=False
    ).replace("<", "\\u003c")
    (dest / "content.js").write_text(
        "window.APS_PUBLICATION = "
        + ("true" if publication else "false")
        + ";\nwindow.APS_CONTENT = "
        + payload
        + ";\n",
        encoding="utf-8",
        newline="\n",
    )
    for filename, field in (
        ("explanation.md", "explanation"),
        ("mathematics.md", "math"),
    ):
        parts = ["# " + data["title"], f"Status: {data['status']}. {data['boundary']}"]
        for beat in data["beats"]:
            parts += [
                f"## {beat['id']} — {beat['title']}",
                beat["setup"],
                beat["reveal"],
                beat[field],
                "Boundary: " + beat["boundary"],
            ]
            for cid in beat["claim_ids"]:
                c = next(x for x in data["claims"] if x["id"] == cid)
                s = next(
                    x for x in data["source_documents"] if x["id"] == c["source_id"]
                )
                parts.append(
                    f"Source: {s['title']}; {s['location']}; {c['locator']}. Claim status: {c['status']}."
                )
        (dest / filename).write_text(
            "\n\n".join(parts) + "\n", encoding="utf-8", newline="\n"
        )
    html = (
        (dest / "index.html")
        .read_text(encoding="utf-8")
        .replace('content="index,follow"', 'content="noindex"')
    )
    if publication:
        html = html.replace('content="noindex"', 'content="index,follow"')
    (dest / "index.html").write_text(html, encoding="utf-8", newline="\n")
    canonical = json.dumps(
        data, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False
    ).encode()
    receipt = {
        "content_sha256": hashlib.sha256(canonical).hexdigest(),
        "content_hash_format": "canonical-json/1",
        "course_status": data["status"],
        "publication_requested": publication,
        "approval_scope": "Author attestations and syntax only; external source bytes and scientific truth are not checked.",
        "posts": [
            {
                "id": p["id"],
                "codepoints": len(p["body"]),
                "utf16": len(p["body"].encode("utf-16-le")) // 2,
            }
            for p in data["threads"]
        ],
        "assets": {
            p.name: {
                "bytes": p.stat().st_size,
                "sha256": hashlib.sha256(p.read_bytes()).hexdigest(),
            }
            for p in sorted(dest.iterdir())
            if p.is_file() and p.name != "build_receipt.json"
        },
    }
    receipt_path = (
        ROOT / "build_receipt.json" if output is None else dest / "build_receipt.json"
    )
    receipt_path.write_text(
        json.dumps(receipt, indent=2) + "\n", encoding="utf-8", newline="\n"
    )
    return receipt


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--publication", action="store_true")
    p.add_argument(
        "--check", action="store_true", help="Validate without writing files"
    )
    p.add_argument(
        "--output",
        type=Path,
        help="Package into another directory instead of the tracked draft preview",
    )
    args = p.parse_args()
    try:
        data = json.loads((ROOT / "content.json").read_text(encoding="utf-8"))
        errors = validate(data, publication=args.publication)
        if errors:
            raise ValueError("\n".join(errors))
        if args.check:
            print("APS content validation passed; no files written.")
        else:
            print(json.dumps(package(data, args.output, args.publication), indent=2))
    except (ValueError, OSError) as e:
        raise SystemExit(str(e)) from e


if __name__ == "__main__":
    main()
