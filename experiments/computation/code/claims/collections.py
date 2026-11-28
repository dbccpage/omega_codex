"""Domain checks for collections."""
import hashlib
import json


def read_json(path):
    return json.loads(path.read_bytes())


def validate_collections(root, graph, sources):
    inventory = {row["id"]: row for row in sources}
    papers = {}
    linked = set()
    for collection in graph.get("external_collections", []):
        release = read_json(root / collection["manifest"])
        files = {}
        for item in release["files"]:
            source_id = item["source_id"]
            path = root / item["local_path"]
            data = path.read_bytes()
            row = inventory[source_id]
            digest = hashlib.sha256(data).hexdigest()
            blob = hashlib.sha1(b"blob " + str(len(data)).encode() + bytes([0]) + data).hexdigest()
            if (source_id in files or digest != row["sha256"] or digest != item["sha256"]
                    or blob != item["git_blob"] or len(data) != item["size_bytes"]
                    or len(data) != row["size_bytes"] or row["repository_revision"] != release["revision"]):
                raise ValueError(f"release file mismatch: {path}")
            files[source_id] = item
        pdf_ids = set()
        for paper in release["papers"]:
            key = (collection["id"], paper["id"])
            pdf_id = paper["pdf_source"]
            base = f'{release["directory"]}/{paper["id"]}/'
            if (key in papers or pdf_id in pdf_ids or not files[pdf_id]["upstream_path"].startswith(base)
                    or not files[pdf_id]["upstream_path"].endswith(".pdf")
                    or files[paper["readme_source"]]["upstream_path"] != base + "README.md"):
                raise ValueError(f"invalid paper sources: {key}")
            review, anchor = paper["review"].split("#", 1)
            if review != collection["review"] or f'id="{anchor}"' not in (root / review).read_text(encoding="utf-8"):
                raise ValueError(f"missing review section: {key}")
            pdf_ids.add(pdf_id)
            papers[key] = pdf_id
        if pdf_ids != {sid for sid, item in files.items() if item["local_path"].endswith(".pdf")}:
            raise ValueError("unaccounted release PDF")
    for node in graph["nodes"]:
        for use in node.get("external_readings", []):
            key = (use["collection"], use["paper"])
            if (papers.get(key) != use["pdf_source"] or use["pdf_source"] not in node["source_refs"]
                    or use["role"] != "external_review" or not use["note"]):
                raise ValueError(f"invalid external reading on {node['id']}: {key}")
            linked.add(key)
        for paper_id, finding in node.get("external_findings", {}).items():
            pdf_id = finding["pdf_source"]
            if not any(use["paper"] == paper_id and use["pdf_source"] == pdf_id
                       for use in node.get("external_readings", [])):
                raise ValueError(f"finding on {node['id']} has no matching paper")
            if not 1 <= finding["page"] <= inventory[pdf_id]["page_count"]:
                raise ValueError("invalid finding page")
            for language in ("lean", "rust"):
                if f"local_{language}" in finding:
                    path = root / finding[f"local_{language}"]
                    if hashlib.sha256(path.read_bytes()).hexdigest() != finding[f"{language}_check"]["source_sha256"]:
                        raise ValueError(f"recorded {language} check belongs to different bytes: {path}")
    if set(papers) != linked:
        raise ValueError("release paper missing a DAG review connection")
    return len(linked)
