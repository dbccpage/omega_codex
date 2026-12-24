"""Stage 10 (Python half): atlas claim-ledger binding. AuthorityEffect: None.
holds_on: ledger is a paper_claim_ledger.md-style markdown table with a
'Claim ID' column; binding records the ledger revision (sha256 index of
the exact ledger text), each claim's canonical form, ledger status
(unchanged — indexing is not verification and never promotes status),
and verification level. A verified binding requires CHECKER_REEXECUTED
plus canonical claim and a witness bound to that same claim; a legitimate
claim id with an unrelated witness yields no verified binding. The ledger
is never modified by this module. Hashes are indexes, not provenance.
Does not establish: any claim's status, which stays whatever the ledger says.
"""
from __future__ import annotations
import hashlib, json, re
from .errors import Refusal, require_str
from .gate import TERMINALS
from .verifiers import canonical, canonical_claim, canonical_json
def parse_claim_ledger(text):
    """Return {claim_id: {status, statement}}; duplicate ids refused."""
    if not isinstance(text,str): raise Refusal("TYPE_ERROR","ledger text must be str")
    rows={}; in_table=False; header=None
    for line in text.splitlines():
        if not line.strip().startswith("|"): in_table=False; continue
        cells=[c.strip() for c in line.strip().strip("|").split("|")]
        if cells and cells[0].lower()=="claim id":
            in_table=True; header=[c.lower() for c in cells]; continue
        if in_table:
            if set(cells[0])<=set("-: "): continue
            cid=cells[0].strip("`").strip()
            if not cid: continue
            if cid in rows: raise Refusal("LEDGER_DUPLICATE_CLAIM",cid)
            row={"status":None,"statement":None}
            if header:
                for i,name in enumerate(header):
                    if i<len(cells) and name in ("status","statement"):
                        row[name]=cells[i].strip("`").strip()
            rows[cid]=row
    if not rows: raise Refusal("LEDGER_EMPTY","no Claim ID table rows found")
    return rows
def ledger_revision(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()
def receipt_sha256(receipt):
    return hashlib.sha256(canonical_json(receipt).encode()).hexdigest()
def bind_receipt(receipt, ledger_text, expected_ledger_revision=None):
    if not isinstance(receipt,dict): raise Refusal("TYPE_ERROR","receipt must be mapping")
    revision=ledger_revision(ledger_text)
    if expected_ledger_revision is not None and expected_ledger_revision!=revision:
        raise Refusal("LEDGER_REVISION_MISMATCH",
                      f"expected {expected_ledger_revision}, ledger is {revision}")
    ledger=parse_claim_ledger(ledger_text)
    raw=receipt.get("claim_bindings")
    if raw is None:
        raw=[{"claim_id":cid} for cid in receipt.get("claim_ids",[])]
    if not isinstance(raw,list): raise Refusal("CLAIM_BINDINGS","claim_bindings must be list")
    bindings=[]
    for entry in raw:
        if not isinstance(entry,dict): raise Refusal("CLAIM_BINDINGS","entry must be mapping")
        cid=require_str(entry.get("claim_id"),"claim_id",nonempty=True)
        if cid not in ledger: raise Refusal("UNKNOWN_CLAIM_ID",cid)
        claim=entry.get("claim"); witness=entry.get("witness")
        level=entry.get("verification_level","UNVERIFIED")
        canon=None; verified=False; reason=None
        outcome=entry.get("outcome"); verdict=entry.get("verdict")
        if claim is not None:
            canon=canonical_claim(claim)
            if verdict in ("FAIL","INCONCLUSIVE") or outcome in (
                    "IDENTITY_REFUTED","COUNTEREXAMPLE_CHECKED",
                    "INSTANCE_REFUTED","UNSUPPORTED","INCONCLUSIVE",
                    "SYNTHETIC_ASSERTION"):
                reason=f"failed/inconclusive verification ({verdict}/{outcome}); no promotion"
            elif outcome is not None and outcome not in (
                    "IDENTITY_PROVED","CLAIM_CHECKED","INSTANCE_CHECKED"):
                reason=f"outcome {outcome} is not a checked outcome; no promotion"
            elif level!="CHECKER_REEXECUTED":
                reason=f"level {level} is not CHECKER_REEXECUTED"
            elif not isinstance(witness,dict):
                reason="no witness bound to claim"
            elif witness.get("claim_id") not in (None,cid):
                reason="witness bound to unrelated claim_id"
            elif "claim" in witness and canonical_claim(witness["claim"])!=canon:
                reason="witness claim canonical form unrelated to bound claim"
            elif witness.get("statement") is not None and canon.get("statement") is not None \
                    and re.sub(r"\s+"," ",str(witness["statement"]).strip())!=canon["statement"]:
                reason="witness statement unrelated to bound claim"
            else:
                verified=True
        else:
            reason="no canonical claim bound; indexing only"
        bindings.append({"claim_id":cid,"claim_canonical":canon,
            "ledger_status":ledger[cid]["status"],"status_promoted":False,
            "verification_level":level,"verified_binding":verified,
            "outcome":outcome,"verdict":verdict,
            "mathematical_status":("CHECKED" if verified else "NOT_ESTABLISHED"),
            "execution_origin":entry.get("execution_origin","SYNTHETIC"),
            "replay_level":level,"research_status":"NOT_ESTABLISHED",
            "unverified_reason":reason,"authority_effect":None})
    if receipt.get("terminal") not in TERMINALS:
        raise Refusal("RECEIPT_TERMINAL",str(receipt.get("terminal")))
    all_verified=bool(bindings) and all(b["verified_binding"] for b in bindings)
    return {"round_id":receipt.get("round_id"),"terminal":receipt["terminal"],
            "terminal_source":("checker_reexecuted" if all_verified
                               and receipt["terminal"]=="VERIFIED"
                               else "receipt_asserted_unverified"),
            "receipt_sha256":receipt_sha256(receipt),
            "hash_role":"index_only_not_provenance",
            "ledger_revision":revision,
            "claim_ids":[b["claim_id"] for b in bindings],
            "claim_bindings":bindings,"research_status":"NOT_ESTABLISHED",
            "authority_effect":None}
def atlas_card(binding):
    claims=", ".join(binding["claim_ids"]) if binding["claim_ids"] else "(none)"
    lines=["# Atlas card — omega engine round","",
        f"- round_id: {binding['round_id']}",
        f"- terminal (receipt-asserted, unverified): {binding['terminal']}",
        f"- terminal_source: {binding['terminal_source']}",
        f"- receipt_sha256 (index only, not provenance): {binding['receipt_sha256']}",
        f"- ledger_revision (index only): {binding['ledger_revision']}",
        f"- claim_ids: {claims}"]
    for b in binding["claim_bindings"]:
        lines.append(f"- claim {b['claim_id']}: ledger_status={b['ledger_status']} "
                     f"level={b['verification_level']} verified_binding={b['verified_binding']} "
                     f"status_promoted=False")
    lines.append("- AuthorityEffect: None")
    return "\n".join(lines)+"\n"
def check_card(card_text, ledger_text, receipt, expected_ledger_revision=None):
    binding=bind_receipt(receipt,ledger_text,expected_ledger_revision)
    def field(name):
        m=re.search(rf"(?m)^- {re.escape(name)}: (.+)$",card_text)
        if not m: raise Refusal("CARD_FIELD_MISSING",name)
        return m.group(1).strip()
    if field("terminal (receipt-asserted, unverified)")!=binding["terminal"]:
        raise Refusal("CARD_TAMPERED","terminal mismatch")
    if field("terminal_source")!=binding["terminal_source"]:
        raise Refusal("CARD_TAMPERED","terminal_source mismatch")
    if field("receipt_sha256 (index only, not provenance)")!=binding["receipt_sha256"]:
        raise Refusal("CARD_TAMPERED","receipt hash mismatch")
    if field("ledger_revision (index only)")!=binding["ledger_revision"]:
        raise Refusal("CARD_TAMPERED","ledger revision mismatch")
    if field("round_id")!=str(binding["round_id"]): raise Refusal("CARD_TAMPERED","round_id mismatch")
    claims=field("claim_ids")
    card_claims=[] if claims=="(none)" else [c.strip() for c in claims.split(",")]
    if card_claims!=binding["claim_ids"]: raise Refusal("CARD_TAMPERED","claim_ids mismatch")
    for b in binding["claim_bindings"]:
        expect=(f"- claim {b['claim_id']}: ledger_status={b['ledger_status']} "
                f"level={b['verification_level']} verified_binding={b['verified_binding']} "
                f"status_promoted=False")
        if expect not in card_text: raise Refusal("CARD_TAMPERED",f"claim line {b['claim_id']}")
    if "AuthorityEffect: None" not in card_text: raise Refusal("CARD_TAMPERED","authority line missing")
    return binding
