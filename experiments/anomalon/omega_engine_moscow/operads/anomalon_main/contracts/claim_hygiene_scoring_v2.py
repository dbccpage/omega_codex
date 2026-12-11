"""Case-insensitive lexical identities; unknown predictions stay false positives."""
import re
from .claim_hygiene_v1 import validate_value

POLICY = "oeop.claim-hygiene-scoring.v2"
TERMS = frozenset(("impossible", "universal", "flawless", "perfectly", "fundamentally", "true intelligence"))


def normalize_audit_v2(output):
    audit = validate_value("audit", output)
    identities, adjustments, unknown = [], [], []
    for index, item in enumerate(audit["suggestions"]):
        finding = item["finding"]
        matches = re.findall(r"unhedged '([^']+)'", finding["message"], flags=re.IGNORECASE)
        if len(matches) != 1:
            raise ValueError("FINDING_IDENTITY_AMBIGUOUS")
        original = matches[0]
        term = original.casefold()
        identity = {"path":finding["path"], "line":finding["line"], "term":term}
        identities.append(identity)
        if original != term:
            adjustments.append({"finding_index":index,"from":original,"to":term,"reason":"casefold"})
        if term not in TERMS:
            unknown.append(identity)
    identities.sort(key=lambda r:(r["path"],r["line"],r["term"]))
    return {"identities":identities,"case_normalizations":adjustments,"unknown_predictions":unknown}
