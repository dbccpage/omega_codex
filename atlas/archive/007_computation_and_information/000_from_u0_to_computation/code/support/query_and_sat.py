"""Pinned source and receipt helpers for query and sat."""
from custody import require
from support.eth_statements import checked
from support.lean_package import PACKAGE


MOD = "FromU0ToComputation.AlgebrizationQueryEvasion"


STEM = MOD.replace(".", "/")


SOURCE = PACKAGE + STEM + ".lean"


OBJECT = PACKAGE + ".lake/build/lib/lean/" + STEM + ".olean"


UPSTREAM = "11b6c7e3c927df2658f513b6b68ea7f8929c62c5"


def binding(row):
    raw = checked(row)
    result = {"source_id": row["id"], "sha256": row["sha256"]}
    if row["format"] == "utf8_text":
        span = [[1, len(raw.decode("utf-8-sig").splitlines())]]
        require(row["review_status"] == "reviewed_in_full" and row["reviewed_ranges"] == span, row["path"])
        result["lines"] = span[0]
    version = row.get("git_snapshot")
    if version:
        result["revision"] = version["revision"]
        result["git_blob"] = version["blob"]
    else:
        result["checkout_revision"] = row["repository_revision"]
    return result
