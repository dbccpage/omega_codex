"""Stage 10 (Python half): atlas claim-ledger binding. AuthorityEffect: None.
holds_on: ledger is a paper_claim_ledger.md-style markdown table with a
'Claim ID' column (grounded on atlas/ANA-000-ONE-ALEPH/paper_claim_ledger.md);
every receipt claim_id must exist in the ledger; the atlas card revalidates
against ledger+receipt and refuses tampered terminal/hash/claims.
Hashes index the receipt; they do not prove the round happened or was checked.
The bound terminal is receipt-asserted and unverified by this module: it is
labelled as such in the binding and on the card, and no verified status is
derived from the hash or from the terminal string.
Does not establish: any claim's status, which stays whatever the ledger says.
"""
from __future__ import annotations
import hashlib, json, re
from .errors import Refusal, require_str
from .gate import TERMINALS
def parse_claim_ledger(text):
    ids=set(); in_table=False
    for line in text.splitlines():
        if not line.strip().startswith("|"): in_table=False; continue
        cells=[c.strip() for c in line.strip().strip("|").split("|")]
        if cells and cells[0].lower()=="claim id": in_table=True; continue
        if in_table:
            if set(cells[0])<=set("-: "): continue
            cid=cells[0].strip("`").strip()
            if cid: ids.add(cid)
    if not ids: raise Refusal("LEDGER_EMPTY","no Claim ID table rows found")
    return ids
def receipt_sha256(receipt):
    canon=json.dumps(receipt,sort_keys=True,separators=(",",":"),default=str)
    return hashlib.sha256(canon.encode()).hexdigest()
def bind_receipt(receipt, ledger_text):
    ids=parse_claim_ledger(ledger_text)
    claim_ids=receipt.get("claim_ids",[])
    if not isinstance(claim_ids,list): raise Refusal("CLAIM_IDS","claim_ids must be list")
    for cid in claim_ids:
        require_str(cid,"claim_id",nonempty=True)
        if cid not in ids: raise Refusal("UNKNOWN_CLAIM_ID",cid)
    if receipt.get("terminal") not in TERMINALS:
        raise Refusal("RECEIPT_TERMINAL",str(receipt.get("terminal")))
    return {"round_id":receipt.get("round_id"),"terminal":receipt["terminal"],
            "terminal_source":"receipt_asserted_unverified",
            "receipt_sha256":receipt_sha256(receipt),
            "hash_role":"index_only_not_provenance","claim_ids":list(claim_ids),
            "authority_effect":None}
def atlas_card(binding):
    claims=", ".join(binding["claim_ids"]) if binding["claim_ids"] else "(none)"
    return ("# Atlas card — omega engine round\n\n"
            f"- round_id: {binding['round_id']}\n"
            f"- terminal (receipt-asserted, unverified): {binding['terminal']}\n"
            f"- receipt_sha256 (index only, not provenance): {binding['receipt_sha256']}\n"
            f"- claim_ids: {claims}\n"
            "- AuthorityEffect: None\n")
def check_card(card_text, ledger_text, receipt):
    binding=bind_receipt(receipt,ledger_text)
    def field(name):
        m=re.search(rf"(?m)^- {re.escape(name)}: (.+)$",card_text)
        if not m: raise Refusal("CARD_FIELD_MISSING",name)
        return m.group(1).strip()
    if field("terminal (receipt-asserted, unverified)")!=binding["terminal"]:
        raise Refusal("CARD_TAMPERED","terminal mismatch")
    if field("receipt_sha256 (index only, not provenance)")!=binding["receipt_sha256"]:
        raise Refusal("CARD_TAMPERED","receipt hash mismatch")
    if field("round_id")!=str(binding["round_id"]): raise Refusal("CARD_TAMPERED","round_id mismatch")
    claims=field("claim_ids")
    card_claims=[] if claims=="(none)" else [c.strip() for c in claims.split(",")]
    if card_claims!=binding["claim_ids"]: raise Refusal("CARD_TAMPERED","claim_ids mismatch")
    if "AuthorityEffect: None" not in card_text: raise Refusal("CARD_TAMPERED","authority line missing")
    return binding
