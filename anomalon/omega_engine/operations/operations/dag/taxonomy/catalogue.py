"""Generate the subject crosswalk and registered file index for the Omega Codex DAG."""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import csv
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import unicodedata


ROOT = Path(__file__).resolve().parents[6]
if __package__ in (None, ""):
    sys.path.insert(0, str(ROOT))

from anomalon.omega_engine.operations.operations.dag.taxonomy.contract_bindings import ContractBindings

HERE = ROOT / "dag" / "taxonomy"
DAG_PATH = "dag/derivation_dag.json"
ID_PATTERN = re.compile(r"(DER|OWE|IMG|TFQ)-(\d+)")
GENERIC_ID_PATTERN = re.compile(r"([A-Z][A-Z0-9_]*)-([A-Za-z0-9_-]+)")
SLUG_PATTERN = re.compile(r"[a-z][a-z0-9]*(?:-[a-z0-9]+)*")
ARTIFACT_FIELDS = {
    "lean_file": "lean_source",
    "lean_files": "lean_source",
    "rust_modules": "rust_source",
    "rust_checks": "rust_check",
    "rust_adapters": "rust_adapter",
    "rust_diagnostics": "rust_diagnostic",
    "agda_files": "agda_source",
    "receipt_json": "lean_receipt",
    "rust_receipt_json": "rust_receipt",
    "legacy_audit_scripts": "historical_check",
    "receipt_checker_after_registration": "receipt_checker",
    "doc_refs": "document_reference",
}
ROLE_HINTS = {
    "characterization": r"\b(iff|if and only if|characterization|equivalence criterion)\b",
    "construction": r"\b(construction|algorithm|recursion|builds|constructs)\b",
    "countermodel": r"\b(countermodels?|counterexamples?|negative controls?)\b",
    "impossibility": r"\b(impossibility|indistinguishability|obstruction|cannot|no-go|non-recovery)\b",
    "bound": r"\b(bound|bounds|lower bound|upper bound|worst case|threshold)\b",
    "finite-census": r"\b(census|enumeration|exhaustive (enumeration|scan|search))\b",
    "reduction": r"\b(reduction|reduces to|reductions)\b",
    "representation": r"\b(representation|embedding|representation theorem|correspondence)\b",
    "verification": r"\b(verification|replay|bisimulation|certificate validation)\b",
}
STATUS_ROLES = {
    "OPEN_PROOF_OBLIGATION": "open-obligation",
    "PRICED_PROOF_OBLIGATION": "open-obligation",
    "DISCHARGED_PROOF_OBLIGATION": "obligation-record",
    "SUPPLIED_HOST_TERMS": "supplied-terms",
    "UNFREEZING_CHOICE": "design-choice",
    "ARCHIVED_UNREPLAYED_PAPER": "archive-record",
    "UNRECONSTRUCTED_EMPIRICAL_WORKFLOW": "empirical-workflow",
    "PLANNED_STAGE": "planned-target",
}


def git(*args: str) -> bytes:
    return subprocess.check_output(["git", "-C", str(ROOT), *args])


def sha256(data: str) -> str:
    return hashlib.sha256(data.encode("utf-8")).hexdigest()


def id_order(dag_id: str, *, allow_generic: bool = False) -> tuple[str, int, str]:
    match = ID_PATTERN.fullmatch(dag_id)
    if match:
        return match[1], int(match[2]), dag_id
    if allow_generic:
        generic = GENERIC_ID_PATTERN.fullmatch(dag_id)
        if generic:
            suffix = generic[2]
            num = int(suffix) if suffix.isdigit() else sys.maxsize
            return generic[1], num, dag_id
    raise ValueError(f"Invalid canonical DAG ID: {dag_id!r}")


def load_subject_systems(path: Path | None = None) -> dict[str, dict]:
    target = path or (HERE / "subject_systems.json")
    rows = json.loads(target.read_text(encoding="utf-8"))
    systems = keyed(rows, "system")
    for system_id, entry in systems.items():
        for req in ("system", "domain", "label", "url", "code_pattern", "cross_domain_default_edge"):
            if not isinstance(entry.get(req), str) or not entry[req].strip():
                raise ValueError(f"Subject system {system_id} missing non-empty {req}")
        re.compile(entry["code_pattern"])
    return systems


def load_vocabulary(
    *, include_extensions: bool = False, extensions_dir: Path | None = None, vocab_path: Path | None = None
) -> dict[str, dict]:
    base_path = vocab_path or (HERE / "vocabulary.json")
    vocab = keyed(json.loads(base_path.read_text(encoding="utf-8")), "key")
    if include_extensions:
        ext_root = extensions_dir or (HERE / "vocabulary_extensions")
        if ext_root.is_dir():
            for ext_file in sorted(ext_root.glob("*.json")):
                for row in json.loads(ext_file.read_text(encoding="utf-8")):
                    key = row["key"]
                    if key in vocab:
                        raise ValueError(f"Duplicate vocabulary key in extension {ext_file.name}: {key}")
                    vocab[key] = row
    return vocab


def validate_subject_refs(
    subjects: list[dict], subject_systems: dict[str, dict], vocabulary: dict[str, dict]
) -> None:
    compiled_patterns = {sys_id: re.compile(defn["code_pattern"]) for sys_id, defn in subject_systems.items()}
    for subj in subjects:
        sys_id = subj.get("system")
        code = subj.get("code")
        if not isinstance(sys_id, str) or sys_id not in subject_systems:
            raise ValueError(f"Unregistered subject system: {sys_id!r}")
        if not isinstance(code, str) or not compiled_patterns[sys_id].fullmatch(code):
            raise ValueError(f"Invalid subject code {code!r} for system {sys_id}")
        key = subj.get("key")
        if key is not None:
            if key not in vocabulary:
                raise ValueError(f"Unregistered vocabulary key: {key!r}")
            entry = vocabulary[key]
            if entry["system"] != sys_id or entry["code"] != code:
                raise ValueError(
                    f"Subject {key!r} disagrees with vocabulary ({entry['system']}:{entry['code']} != {sys_id}:{code})"
                )


def keyed(rows: list[dict], key: str) -> dict:
    result = {}
    for row in rows:
        value = row[key]
        if value in result:
            raise ValueError(f"Duplicate {key}: {value}")
        result[value] = row
    return result


def matchable(text: str) -> str:
    normalized = unicodedata.normalize("NFKC", text).casefold()
    return re.sub(r"[\u2010-\u2015\u2212]", "-", normalized)


def tsv(header: tuple[str, ...], rows: list[tuple]) -> str:
    result = io.StringIO(newline="")
    writer = csv.writer(result, delimiter="\t", lineterminator="\n")
    writer.writerow(header)
    writer.writerows(rows)
    return result.getvalue()


def topic_rules(vocabulary: dict) -> dict:
    return {topic: re.compile(row["title_pattern"]) for topic, row in vocabulary.items()}


def matches(text: str, rules: dict) -> list[str]:
    normalized = matchable(text)
    return [topic for topic, pattern in rules.items() if pattern.search(normalized)]


def descriptive_words(text: str) -> str:
    separated = re.sub(r"(?<=[a-z0-9])(?=[A-Z])|(?<=[A-Z])(?=[A-Z][a-z])", " ", text)
    return re.sub(r"[-_/]", " ", separated)


RECOVERED_CLAIM = re.compile(
    r"Discharged by (DER-\d+)\.\s+Recovered claim(?: \([^)\n]+\))?:\s+(.+?)\s+Read in\s",
    re.DOTALL,
)


REGISTERED_CLAIM_WITH_INTAKE = re.compile(
    r"Discharged by (DER-\d+)\.\s+(.+?)\s+Historical (?:intake|obligation):\s+"
    r"Recovered claim(?: \([^)\n]+\))?:",
    re.DOTALL,
)


REGISTERED_CLAIM_WITH_LEGACY_INTAKE = re.compile(
    r"(?:Resolved by )?(DER-\d+)\.\s+(.+?)\s+Recovered claim(?: \([^)\n]+\))?:",
    re.DOTALL,
)


def comparable_claim(text: str) -> str:
    # Preserve case, mathematical signs, and connective order.
    return " ".join(unicodedata.normalize("NFC", text).split()).removesuffix(".")


def add_identical_obligation_topics(nodes: dict, edges: list[dict], reviewed: dict) -> dict:
    """Reuse topics when the recorded discharge and indexed claim text both match."""
    extended = dict(reviewed)
    sources = defaultdict(set)
    for source_id, target_id in recorded_discharge_pairs(nodes, edges):
        sources[target_id].add(source_id)

    for target_id, source_ids in sources.items():
        if target_id in reviewed or len(source_ids) != 1:
            continue
        source_id = next(iter(source_ids))
        target = nodes[target_id]
        source = nodes[source_id]
        review = reviewed.get(source_id)
        if (target["status_detail"] != "DISCHARGED_PROOF_OBLIGATION" or
                source["bucket"] != "DERIVED" or not review or not review["primary"]):
            continue
        statement = target["statement"]
        recovered = RECOVERED_CLAIM.match(statement)
        matched = (
            recovered or REGISTERED_CLAIM_WITH_INTAKE.match(statement)
            or REGISTERED_CLAIM_WITH_LEGACY_INTAKE.match(statement)
        )
        if (not matched or matched[1] != source_id or
                comparable_claim(matched[2]) != comparable_claim(source["statement"])):
            continue
        claim_kind = "recovered claim" if recovered else "registered claim"
        extended[target_id] = {
            "code": target["code"],
            "statement_sha256": sha256(target["statement"]),
            "primary": review["primary"],
            "secondary": review["secondary"],
            "role": "obligation-record",
            "slug": review["slug"],
            "matching_source": source_id,
            "rationale": f"The {claim_kind} text matches the statement of {source_id}. The DAG records its discharge.",
        }
    return extended


def registered_lean_declarations(node: dict) -> tuple[str, str, frozenset[str]] | None:
    artifacts = node["artifacts"]
    source, module = artifacts.get("lean_file"), artifacts.get("lean_module")
    declarations = artifacts.get("lean_theorems")
    if source and module and declarations:
        return source, module, frozenset(declarations)
    return None


ORIGINAL_HOST_REPLAY_NOTE = (
    "Registers the kernel replay on the original classical terms. "
    "The native obligation retains its stricter dependency policy."
)


DAG_ID_TOKEN = re.compile(r"\b(?:DER|OWE|IMG|TFQ)-\d+\b")

AFFIRMATIVE_DISCHARGE_NOTES = frozenset({
    "Discharges the original obligation.",
    "Discharges the recovered claim.",
    "Discharges the historical claim on the stated terms.",
    "Discharges this recovered claim on the terms stated by the checked declarations.",
    "Discharges this target on the terms of its named Lean declaration.",
    "Discharges the target on its recorded terms.",
    "Discharges the recovered obligation on the terms of the linked Lean declarations.",
    "Discharges the recovered obligation on the terms of the checked declarations.",
    "Discharges the obligation on the stated proof or fixture terms.",
    "Discharges the target on its stated terms.",
    "Discharges the target on the stated terms.",
    "Discharges the historical statement on its named terms.",
    "Discharges the historical claim on the terms of the cited declarations.",
    "Discharges the source claim on its recorded terms.",
    "Discharges the recovered obligation on the supplied terms.",
    "Discharges the pinned finite census on its source terms.",
    "The receipt on the derived result discharges this historical obligation.",
    "The receipt on the derived result discharges this obligation.",
    "The fixed-carrier equivalence to BinarySelection discharges the unordered pointing price.",
})

DISCHARGE_DISQUALIFIER = re.compile(
    r"\b(?:"
    r"if|unless|whether|when|whenever|provided|assuming|supposing|pending|until|once|"
    r"later|eventual|eventually|conditional|conditionally|partial|partially|"
    r"only\s+(?:for|when|if|after)|"
    r"would|could|might|may|should|cannot|never|neither|nor|not|none|nothing|nobody|nowhere|"
    r"without\s+discharg\w*|fails?\s+to|yet\s+to|except\b|modulo\s+an?\s+open|"
    r"remains?\s+(?:open|owed|unproved|undischarged)"
    r")\b"
    r"|\bno\s+(?:obligation|obligations|target|targets|claim|claims|statement|statements|"
    r"result|results|discharge|proof|theorem|theorems|node|nodes)\b",
    re.I,
)


def is_affirmative_discharge_note(source_id: str, target_id: str, note: str) -> bool:
    """Validate an unqualified complete discharge note with exact text and endpoint checks."""
    if note in AFFIRMATIVE_DISCHARGE_NOTES:
        return True
    if note == f"Discharged by {source_id}." or note == f"Discharges {target_id}.":
        return True
    return bool(re.fullmatch(
        rf"Resolved by {re.escape(source_id)} \([A-Za-z0-9_]+(?:, [A-Za-z0-9_]+)*\)\. "
        r"Discharges the target on the terms of the corresponding Lean declaration\.",
        note,
    ))


def is_reviewed_scoped_discharge_note(
    source_id: str, target_id: str, note: str, target_statement: str,
    lean_declarations: frozenset[str] = frozenset(),
) -> bool:
    """Validate a complete scoped discharge note on an explicitly reviewed comparison edge."""
    if not note.endswith(".") or DISCHARGE_DISQUALIFIER.search(note):
        return False
    target_acknowledges_source = (
        bool(re.match(rf"^Discharged\b[^.\n]*\bby {re.escape(source_id)}\b", target_statement))
        or target_statement.rstrip().endswith(f"Discharged by {source_id}.")
    )
    if not target_acknowledges_source:
        return False
    if re.fullmatch(
        r"The receipt on the derived result discharges this historical obligation; "
        r"the statement for every carrier is DER-\d+\.",
        note,
    ):
        return True
    if re.fullmatch(
        r"Discharges host-Nat-free iteration index NCode and host-List-free occurrence histories "
        r"OccHistCode inside U Bool over S0_lean_core_host while ungenerated step supply stays in OWE-\d+\.",
        note,
    ):
        return True
    if not set(DAG_ID_TOKEN.findall(note)) <= {source_id, target_id}:
        return False
    if re.fullmatch(
        rf"Constructively discharges {re.escape(target_id)} [^\n;]+, retiring [a-z0-9_]+_terms on R\d+\.",
        note,
    ):
        return True
    if re.fullmatch(
        rf"Discharges {re.escape(target_id)} "
        r"(?:across|at|by|in|on|via|with|\(|exact\b|single-branch\b|formal\b|Q-modified\b|residual\b|origin\b)"
        r"[^\n;]*\.",
        note,
    ):
        return True
    named_decl = re.fullmatch(
        rf"{re.escape(source_id)} discharges ([a-z0-9_]+)(?: by agreement with ([a-z0-9_]+))?\.",
        note,
    )
    if named_decl:
        return bool(lean_declarations) and named_decl[1] in lean_declarations
    if re.fullmatch(
        rf"{re.escape(source_id)} discharges (?:the |satisfiability under exchange of end labels)[^\n]*\.",
        note,
    ):
        return True
    return bool(re.fullmatch(
        r"Discharges the [^\n;]+ (?:with|together with) [^\n;]+\.",
        note,
    ))


def recorded_discharge_edges(
    nodes: dict, edges: list[dict], *, allow_scoped_notes: bool = False
) -> dict[tuple[str, str], str]:
    discharges: dict[tuple[str, str], str] = {}

    def record(pair: tuple[str, str], raw_note: str) -> None:
        if pair in discharges and discharges[pair] != raw_note:
            raise ValueError(f"Multiple discharge notes for {pair[0]} -> {pair[1]}")
        discharges[pair] = raw_note

    for edge in edges:
        if edge["kind"] != "extends_to":
            continue
        source_id, target_id = edge["from"], edge["to"]
        raw_note = edge["note"]
        note = raw_note.rstrip()
        if is_affirmative_discharge_note(source_id, target_id, note):
            record((source_id, target_id), raw_note)
            continue

        source = nodes[source_id]
        statement = nodes[target_id]["statement"]
        declarations = registered_lean_declarations(source)
        lean_theorems = declarations[2] if declarations else frozenset()

        terminal_suffix = f". Discharged by {source_id}."
        if (note.endswith(terminal_suffix) and len(note) > len(terminal_suffix)
                and statement.rstrip().endswith(note)):
            record((source_id, target_id), raw_note)
            continue

        if allow_scoped_notes and is_reviewed_scoped_discharge_note(
            source_id, target_id, note, statement, lean_theorems
        ):
            record((source_id, target_id), raw_note)
            continue

        receipt_note = f"{source_id} checks the recovered assertion on the terms in its linked receipt."
        checks_receipt = note == receipt_note and source["artifacts"].get("receipt_json")
        if (statement.startswith((f"Discharged by {source_id}. ", f"Resolved by {source_id}. "))
                and (comparable_claim(note) == comparable_claim(source["statement"]) or checks_receipt)):
            record((source_id, target_id), raw_note)
            continue

        copied = REGISTERED_CLAIM_WITH_INTAKE.match(statement)
        if (note == "Establishes the finite or conditional statement on the documented input terms."
                and copied and copied[1] == source_id
                and comparable_claim(copied[2]) == comparable_claim(source["statement"])):
            record((source_id, target_id), raw_note)
            continue

        matched_decl_prefix = False
        for declaration_prefix in (
            "Discharge on the terms of the verified declarations. ",
            "Discharge on the checked terms. ",
        ):
            if declarations and note.startswith(declaration_prefix) and note.endswith("."):
                named = set(note[len(declaration_prefix):-1].split(", "))
                if named <= lean_theorems:
                    record((source_id, target_id), raw_note)
                    matched_decl_prefix = True
                    break
        if matched_decl_prefix:
            continue
        if declarations and note == "Discharge on the checked terms.":
            record((source_id, target_id), raw_note)
            continue

        prefix = f"{source_id} supplies "
        if not note.startswith(prefix) or not note.endswith("."):
            continue
        supplied = set(note[len(prefix):-1].split(", "))
        if not declarations or not supplied <= lean_theorems:
            continue
        if statement.rstrip().endswith(f"Discharged by {source_id}.") or (
            copied and copied[1] == source_id
            and comparable_claim(copied[2]) == comparable_claim(source["statement"])
        ):
            record((source_id, target_id), raw_note)
    return discharges


def recorded_discharge_pairs(nodes: dict, edges: list[dict]) -> set[tuple[str, str]]:
    return set(recorded_discharge_edges(nodes, edges, allow_scoped_notes=False))


def check_inherited_discharges(
    nodes: dict, edges: list[dict], reviewed: dict, inherited_records: dict
) -> dict:
    """Verify that every automatically inherited row matches its bound statements and edge note."""
    discharges = recorded_discharge_edges(nodes, edges, allow_scoped_notes=False)
    extended = add_identical_obligation_topics(nodes, edges, reviewed)
    actual_ids = set(extended) - set(reviewed)
    for dag_id in sorted(set(inherited_records) - actual_ids, key=id_order):
        raise ValueError(
            f"Inherited discharge changed for {dag_id}: {inherited_records[dag_id]['source_id']}"
        )
    for dag_id in sorted(actual_ids - set(inherited_records), key=id_order):
        raise ValueError(
            f"Unrecorded inherited discharge for {dag_id}: {extended[dag_id]['matching_source']}"
        )
    for dag_id, expected in inherited_records.items():
        source_id = expected["source_id"]
        edge_note = discharges.get((source_id, dag_id))
        if (source_id != extended[dag_id]["matching_source"]
                or edge_note is None
                or expected["statement_sha256"] != sha256(nodes[dag_id]["statement"])
                or expected["source_statement_sha256"] != sha256(nodes[source_id]["statement"])
                or expected["edge_note_sha256"] != sha256(edge_note)):
            raise ValueError(f"Inherited discharge changed for {dag_id}: {source_id}")
    return extended


def check_review_comparisons(nodes: dict, edges: list[dict], reviews: dict) -> Counter:
    discharges = recorded_discharge_edges(nodes, edges, allow_scoped_notes=True)
    original_host_replays = {
        (edge["from"], edge["to"])
        for edge in edges
        if edge["kind"] == "extends_to" and edge["note"] in {
            ORIGINAL_HOST_REPLAY_NOTE,
            f"Original-host proof registered at {edge['from']}. Native Lean discharge remains open.",
            f"Original-host Lean proof registered at {edge['from']}. Native Lean discharge remains open.",
        }
    }
    counterexamples = {
        (edge["from"], edge["to"])
        for edge in edges
        if edge["kind"] == "extends_to"
        and (
            edge["note"] == "Registers a checked counterexample to the historical statement."
            or (edge["note"] == "Prices the missing totality term with a finite counterexample."
                and nodes[edge["to"]]["statement"].startswith(f"Counterexample in {edge['from']}. "))
        )
    }
    corrections = {
        (edge["from"], edge["to"])
        for edge in edges
        if edge["kind"] == "extends_to"
        and edge["note"] == f"{edge['from']} corrects the historical assertion with a pinned-source counterexample."
    }
    counts: Counter = Counter()
    for dag_id, review in reviews.items():
        comparison = review.get("comparison")
        if comparison is None:
            continue
        related_id = comparison["dag_id"]
        related = nodes.get(related_id)
        target = nodes.get(dag_id)
        if related is None or target is None or related_id == dag_id:
            raise ValueError(f"Invalid comparison for {dag_id}: {related_id}")
        if comparison["statement_sha256"] != sha256(related["statement"]):
            raise ValueError(f"Compared statement changed for {dag_id}: {related_id}")
        basis = comparison["basis"]
        if basis == "recorded-discharge":
            edge_note = discharges.get((related_id, dag_id))
            if (edge_note is None
                    or target["status_detail"] != "DISCHARGED_PROOF_OBLIGATION"
                    or comparison.get("edge_note_sha256") != sha256(edge_note)):
                raise ValueError(f"Recorded discharge changed for {dag_id}: {related_id}")
        elif basis == "original-host-replay":
            if ((related_id, dag_id) not in original_host_replays
                    or related["bucket"] != "DERIVED"
                    or target["status_detail"] != "OPEN_PROOF_OBLIGATION"):
                raise ValueError(f"Original-host replay changed for {dag_id}: {related_id}")
        elif basis == "recorded-correction":
            if ((related_id, dag_id) not in corrections
                    or target["status_detail"] != "DISCHARGED_PROOF_OBLIGATION"
                    or not target["statement"].startswith(f"Discharged by {related_id}. ")
                    or not related["artifacts"].get("receipt_json")):
                raise ValueError(f"Recorded correction changed for {dag_id}: {related_id}")
        elif basis == "priced-obligation-counterexample":
            if ((related_id, dag_id) not in counterexamples
                    or related["bucket"] != "DERIVED"
                    or target["status_detail"] != "PRICED_PROOF_OBLIGATION"):
                raise ValueError(f"Checked counterexample changed for {dag_id}: {related_id}")
        elif basis == "shared-lean-declarations":
            declaration = registered_lean_declarations(related)
            if declaration is None or declaration != registered_lean_declarations(target):
                raise ValueError(f"Shared Lean registration changed for {dag_id}: {related_id}")
        else:
            raise ValueError(f"Unknown comparison basis for {dag_id}: {basis}")
        counts[basis] += 1
    return counts


def render_topics(
    nodes: dict, vocabulary: dict, reviewed: dict, supplies_count: Counter | None = None,
    stage_topics: dict[str, list[str]] | None = None,
) -> tuple[str, Counter]:
    supplies_count = supplies_count or Counter()
    stage_topics = stage_topics or {}
    unknown_reviews = reviewed.keys() - nodes.keys()
    if unknown_reviews:
        raise ValueError(f"Reviews refer to absent DAG IDs: {sorted(unknown_reviews)}")
    rules = topic_rules(vocabulary)
    counts: Counter = Counter()
    index = []
    for dag_id, node in sorted(nodes.items(), key=lambda item: id_order(item[0])):
        review = reviewed.get(dag_id)
        title = matchable(node["title"])
        lexical = matches(title, rules)
        code_topics = matches(descriptive_words(node["code"]), rules)
        module = node["artifacts"].get("lean_module") or node.get("lean_module") or ""
        parts = module.split(".")
        definition_topics = matches(descriptive_words(parts[-1]), rules)
        topic_hints = set(lexical + code_topics + definition_topics)
        status = node["status_detail"]
        default_role = STATUS_ROLES.get(status)
        hints = [role for role, pattern in ROLE_HINTS.items() if re.search(pattern, title)]
        role = default_role or ",".join(hints)
        role_basis = "dag-status" if default_role else ("title" if hints else "")
        primary = ""
        secondary = []
        slug = ""
        note = ""
        comparison = {}
        if review:
            if review["statement_sha256"] != sha256(node["statement"]) or review["code"] != node["code"]:
                raise ValueError(f"Reviewed claim changed. Read and renew the review for {dag_id}")
            primary = review["primary"]
            secondary = review["secondary"]
            role = review["role"]
            subjects = [primary, *secondary] if primary else secondary
            if bool(primary) == (role == "catalogue-record"):
                raise ValueError(f"Subject applicability and role disagree for {dag_id}")
            if role == "catalogue-record" and secondary:
                raise ValueError(f"Catalogue record carries secondary subjects: {dag_id}")
            if len(set(subjects)) != len(subjects):
                raise ValueError(f"Repeated topic in review for {dag_id}")
            if not set(subjects) <= vocabulary.keys():
                raise ValueError(f"Unregistered topic in review for {dag_id}")
            if role not in ROLE_HINTS and role not in STATUS_ROLES.values() and role not in {
                "theorem", "definition", "catalogue-record", "projection-of-terms",
            }:
                raise ValueError(f"Unregistered claim role in review for {dag_id}: {role}")
            role_basis = "dag-status" if review.get("matching_source") else "statement-review"
            slug = review["slug"]
            if not SLUG_PATTERN.fullmatch(slug):
                raise ValueError(f"Invalid descriptive slug for {dag_id}: {slug}")
            note = review["rationale"]
            comparison = review.get("comparison", {})
            if review.get("matching_source"):
                state = "identical-claim-text"
            else:
                state = "statement-reviewed" if primary else "reviewed-catalogue-record"
        elif len(topic_hints) > 1:
            state = "several-metadata-matches"
        elif topic_hints:
            state = "one-metadata-match"
        else:
            state = "no-metadata-match"
        counts[state] += 1
        index.append((
            dag_id, node["title"], node["bucket"], status, node["layer"],
            node.get("stage", ""),
            ",".join(stage_topics.get(node.get("stage", ""), [])) if dag_id.startswith("TFQ-") else "",
            supplies_count[dag_id], role, role_basis, state, primary,
            ",".join(secondary), ",".join(lexical), ",".join(code_topics),
            ",".join(definition_topics), slug, review.get("matching_source", "") if review else "",
            comparison.get("dag_id", ""), comparison.get("basis", ""), note,
        ))
    return tsv((
        "dag_id", "title", "bucket", "status_detail", "dag_layer", "source_stage", "source_stage_context",
        "supplies_terms_edges_out", "claim_role", "role_basis", "topic_review", "primary", "secondary",
        "title_matches", "code_matches", "lean_module_stem_matches", "descriptive_slug",
        "matching_subject_source", "reviewed_against", "review_comparison", "rationale",
    ), index), counts


def references(artifacts: dict):
    for proof in artifacts.get("supporting_lean_proofs", []):
        yield proof["lean_file"], ARTIFACT_FIELDS["lean_file"]
        yield proof["receipt_json"], ARTIFACT_FIELDS["receipt_json"]
    for field, role in ARTIFACT_FIELDS.items():
        value = artifacts.get(field)
        if value is None:
            continue
        paths = [value] if isinstance(value, str) else value
        if not isinstance(paths, list) or any(not isinstance(path, str) for path in paths):
            raise ValueError(f"Unexpected artifact reference shape for {field}: {value!r}")
        for path in paths:
            if path:
                yield path, role


def render_subject_claims(nodes: dict, vocabulary: dict, reviewed: dict) -> str:
    """Look up reviewed claims and their registered artifacts by a standard subject."""
    rows = []
    for dag_id, review in reviewed.items():
        if not review["primary"]:
            continue
        node = nodes[dag_id]
        prefix, number = dag_id.lower().split("-", 1)
        stem = f"{prefix}_{number}_{review['slug'].replace('-', '_')}"
        basis = "identical-claim-text" if review.get("matching_source") else "statement-reviewed"
        comparison = review.get("comparison", {})
        paths: dict[str, set[str]] = defaultdict(set)
        for path, role in references(node["artifacts"]):
            paths[role].add(path)

        assignments = [("primary", review["primary"])]
        assignments.extend(("secondary", subject) for subject in review["secondary"])
        for role, subject in assignments:
            term = vocabulary[subject]
            rows.append((
                term["system"], term["code"], subject, term["label"], dag_id, role, basis,
                node["title"], node["status_detail"], review["role"], stem,
                comparison.get("dag_id", ""), comparison.get("basis", ""),
                "|".join(sorted(paths["document_reference"])),
                "|".join(sorted(paths["lean_source"])),
                "|".join(sorted(paths["rust_source"])),
                "|".join(sorted(paths["rust_check"])),
                "|".join(sorted(paths["lean_receipt"] | paths["rust_receipt"])),
            ))
    rows.sort(key=lambda row: (row[0], row[1], row[2], id_order(row[4])))
    return tsv((
        "system", "code", "subject_key", "label", "dag_id", "subject_role", "topic_review",
        "title", "status_detail", "claim_role", "descriptive_derivation_stem",
        "reviewed_against", "review_comparison",
        "document_references", "lean_sources", "rust_sources", "rust_checks", "registered_receipts",
    ), rows)


def resolve_reference(reference: str, tracked: set[str]) -> tuple[str, str]:
    if re.match(r"^https?://", reference):
        return reference, "external"
    path = reference.split("#", 1)[0]
    parts = path.split("/")
    if any(part in {"", ".", ".."} for part in parts) or "\\" in path or ":" in path:
        return reference, "unrecognized-reference"
    return path, ("tracked" if path in tracked else "missing-from-tree")


ESTATE_ROOTS = {
    "dag/derivations": "derivations",
    "code/rust": "rust",
    "fm/lean": "lean",
    "lean4": "lean",
    "atlas/papers": "atlas-archive",
    "experiments": "experiments",
    "normal_forms": "normal-forms",
    "education": "education",
}


def file_style(path: PurePosixPath, estate: str) -> str:
    """Check the spelling below the estate root."""
    if estate == "lean" and path.suffix == ".lean":
        names = (*path.parts[:-1], path.stem)
        return (
            "pascal-case"
            if all(re.fullmatch(r"[A-Z][A-Za-z0-9]*", name) for name in names)
            else "mixed-or-other"
        )
    if estate == "rust" and path.suffix == ".rs":
        return (
            "snake-case"
            if re.fullmatch(r"[a-z][a-z0-9]*(?:_[a-z0-9]+)*", path.stem)
            else "mixed-or-other"
        )
    return ""


def render_estate(
    tracked: set[str], registered: dict[str, set[str]], direct: set[str], reviewed: dict
) -> tuple[str, Counter, str, str]:
    counts: Counter = Counter()
    files = []
    folder_files: Counter = Counter()
    folder_refs: Counter = Counter()
    folder_ids: dict[tuple[str, str], set[str]] = defaultdict(set)

    def subject_keys(dag_ids: set[str]) -> str:
        subjects = set()
        for dag_id in dag_ids & reviewed.keys():
            review = reviewed[dag_id]
            subjects.update((review["primary"], *review["secondary"]))
        return ",".join(sorted(subjects - {""}))

    for path in sorted(tracked):
        root = next((prefix for prefix in ESTATE_ROOTS if path.startswith(prefix + "/")), None)
        if root is None:
            continue
        pure = PurePosixPath(path)
        estate = ESTATE_ROOTS[root]
        ids = registered.get(path, set())
        if path in direct:
            registration = "direct-reference"
        elif ids:
            registration = "verified-relocation"
        else:
            registration = "no-direct-reference"
        files.append((
            path, estate, file_style(pure.relative_to(root), estate), registration,
            ",".join(sorted(ids, key=id_order)), subject_keys(ids),
        ))
        counts[estate, registration] += 1
        for parent in pure.parents:
            folder = str(parent)
            if folder != root and not folder.startswith(root + "/"):
                break
            key = (estate, folder)
            folder_files[key] += 1
            if ids:
                folder_refs[key] += 1
                folder_ids[key].update(ids)

    folder_rows = [
        (folder, estate, count, folder_refs[estate, folder],
         ",".join(sorted(folder_ids[estate, folder], key=id_order)),
         subject_keys(folder_ids[estate, folder]))
        for (estate, folder), count in sorted(folder_files.items())
    ]
    return (
        tsv(("path", "estate", "name_style", "dag_registration", "referencing_dag_ids",
             "linked_reviewed_subjects"), files),
        counts,
        tsv(("path", "tracked_files_below", "referenced_files_below", "dag_ids_linked_below"), [
            (folder, count, linked, ids)
            for folder, estate, count, linked, ids, _ in folder_rows if estate == "derivations"
        ]),
        tsv(("path", "estate", "tracked_files_below", "referenced_files_below", "dag_ids_linked_below",
             "linked_reviewed_subjects"), folder_rows),
    )


def render_files(
    nodes: dict, tracked: set[str], relocations: dict[str, str] | None = None,
    reviewed: dict | None = None, lean_placements: dict | None = None,
) -> tuple[str, Counter, str, Counter, str, str]:
    relocations = relocations or {}
    lean_placements = lean_placements or {}
    links: dict[tuple[str, str, str, str], set[str]] = defaultdict(set)
    for dag_id, node in nodes.items():
        for reference, role in references(node["artifacts"]):
            if role == "receipt_checker" and reference.endswith(")") and " (" in reference:
                path, resolution = reference, "prose-in-path-field"
            else:
                path, resolution = resolve_reference(reference, tracked)
            current_path = path if resolution == "tracked" else ""
            if resolution == "missing-from-tree":
                if role == "lean_source":
                    current_path, resolution = lean_placements.get((dag_id, path), ("", resolution))
                elif path in relocations:
                    current_path = relocations[path]
                    resolution = "verified-relocation"
            links[path, role, resolution, current_path].add(dag_id)
    link_rows = []
    counts: Counter = Counter()
    registered: dict[str, set[str]] = defaultdict(set)
    direct = set()
    for (path, role, resolution, current_path), ids in sorted(links.items()):
        link_rows.append((
            path, role, resolution, current_path, len(ids), ",".join(sorted(ids, key=id_order))
        ))
        counts[resolution] += 1
        if resolution in {"tracked", "verified-relocation"}:
            registered[current_path].update(ids)
        if resolution == "tracked":
            direct.add(path)

    return (
        tsv(("path", "artifact_role", "resolution", "current_path", "id_count", "dag_ids"), link_rows),
        counts,
        *render_estate(tracked, registered, direct, reviewed or {}),
    )


def source_stage_registry(
    source_graphs: dict, vocabulary: dict, records: dict
) -> dict[str, dict[str, list[str]]]:
    registry = {}
    for namespace, entries in records.items():
        if namespace not in source_graphs:
            raise ValueError(f"Unknown source graph for stage context: {namespace}")
        stages = set(source_graphs[namespace]["graph"]["stages"])
        topics_by_stage = {}
        for stage, record in keyed(entries, "stage").items():
            topics = record["topics"]
            if stage not in stages:
                raise ValueError(f"Unknown stage in {namespace}: {stage}")
            if not topics or len(set(topics)) != len(topics) or set(topics) - vocabulary.keys():
                raise ValueError(f"Invalid subjects for {namespace}/{stage}")
            if not record["rationale"].strip():
                raise ValueError(f"Missing stage rationale for {namespace}/{stage}")
            topics_by_stage[stage] = topics
        registry[namespace] = topics_by_stage
    return registry


def render_source_ids(
    sources: dict, canonical: dict, vocabulary: dict,
    stage_topics: dict[str, dict[str, list[str]]] | None = None,
) -> str:
    rules = topic_rules(vocabulary)
    rows = []
    stage_topics = stage_topics or {}
    for namespace, source in sorted(sources.items()):
        imported = keyed(source["graph"]["nodes"], "id")
        for source_id, node in sorted(imported.items()):
            target = canonical.get(source_id)
            uuid_match = bool(target and node.get("uuid") and node["uuid"] == target.get("uuid"))
            relation = "same-id-and-uuid" if uuid_match else "same-id-only" if target else "source-only"
            statement = node.get("statement", "")
            excerpt = " ".join(statement.split())
            if len(excerpt) > 240:
                excerpt = excerpt[:237].rstrip() + "..."
            stage = node.get("stage", "")
            context = stage_topics.get(namespace, {}).get(stage, [])
            rows.append((namespace, source_id, node.get("title", ""), excerpt, stage,
                         ",".join(context), node.get("status", ""), relation, source_id if target else "",
                         ",".join(matches(node.get("title", ""), rules)),
                         source["repository"], source["revision"]))
    return tsv(("namespace", "source_id", "source_title", "statement_excerpt", "source_stage",
                "source_stage_context", "source_status", "id_relationship", "same_id_in_canonical_graph",
                "title_matches", "source_repository", "source_revision"), rows)


def _load_graph_sources(revision: str | None) -> tuple[dict, dict[str, str], str, dict[str, str]]:
    if revision:
        dag_text = git("show", f"{revision}:{DAG_PATH}").decode("utf-8")
        records = git("ls-tree", "-r", "-z", revision)
        hash_offset = 2
    else:
        dag_text = (ROOT / DAG_PATH).read_text(encoding="utf-8")
        records = git("ls-files", "--stage", "-z")
        hash_offset = 1
    text = dag_text.replace("\r\n", "\n")
    tracked = {}
    regular = {}
    for record in records.decode("utf-8").split("\0"):
        if record:
            metadata, path = record.split("\t", 1)
            fields = metadata.split()
            if revision is None and fields[2] != "0":
                raise ValueError(f"Resolve the unmerged index entry for {path}")
            tracked[path] = fields[hash_offset]
            if fields[0] in {"100644", "100755"}:
                regular[path] = fields[hash_offset]
    return json.loads(text), tracked, sha256(text), regular


def load_graph(revision: str | None) -> tuple[dict, dict[str, str], str]:
    graph, tracked, digest, _ = _load_graph_sources(revision)
    return graph, tracked, digest


def verified_relocations(rows: list[dict], tracked: dict[str, str]) -> dict[str, str]:
    verified = {}
    for old, record in keyed(rows, "registered_path").items():
        new = record["current_path"]
        if tracked.get(new) == record["identical_git_blob"]:
            verified[old] = new
    return verified


def read_git_blobs(object_ids: set[str]) -> dict[str, bytes]:
    blobs = {}
    command = ["git", "-C", str(ROOT), "cat-file", "--batch"]
    with subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as process:
        for object_id in sorted(object_ids):
            process.stdin.write(object_id.encode("ascii") + b"\n")
            process.stdin.flush()
            header = process.stdout.readline().split()
            if len(header) != 3 or header[0] != object_id.encode("ascii") or header[1] != b"blob":
                raise ValueError(f"Expected Git blob {object_id}, got {header!r}")
            size = int(header[2])
            data = process.stdout.read(size)
            if len(data) != size or process.stdout.read(1) != b"\n":
                raise ValueError(f"Incomplete Git blob {object_id}")
            blobs[object_id] = data
        process.stdin.close()
        if process.wait():
            raise ValueError("git cat-file failed")
    return blobs


class _CatalogueSourceTree:
    """Read regular source and receipt blobs from the selected Git index or tree."""

    def __init__(self, tracked, blobs=None):
        self.paths = tracked
        self.blobs = {} if blobs is None else blobs

    def preload(self, paths):
        missing = {self.paths[path] for path in paths if path in self.paths} - self.blobs.keys()
        if missing:
            self.blobs.update(read_git_blobs(missing))

    def read(self, path):
        self.preload([path])
        return self.blobs[self.paths[path]]

    def sha256(self, path):
        return hashlib.sha256(self.read(path)).hexdigest()


def _lean_binding_index(inventory, nodes, tree, placements):
    rows = []
    counts = Counter()
    located = {}
    referencing_ids = defaultdict(set)
    for dag_id, node in nodes.items():
        artifacts = node["artifacts"]
        for proof in [artifacts, *artifacts.get("supporting_lean_proofs", [])]:
            source = proof.get("lean_file")
            receipt = proof.get("receipt_json")
            if source and receipt:
                referencing_ids[source, receipt].add(dag_id)

    tree.preload(path for entry in inventory
                 for path in (placements.current_path(entry["source"]), entry["receipt"]))

    for entry in sorted(inventory, key=lambda row: row["module"]):
        source, receipt = entry["source"], entry["receipt"]
        current = placements.current_path(source)
        present = current in tree.paths
        record = json.loads(tree.read(receipt)) if receipt in tree.paths else {}
        saved_path, expected = record.get("source", ""), record.get("source_sha256", "")
        observed = tree.sha256(current) if present else ""
        if not present or receipt not in tree.paths:
            status = "missing-source-or-receipt"
        elif not isinstance(saved_path, str) or not saved_path or placements.current_path(saved_path) != current:
            status = "source-path-mismatch"
        elif observed != expected:
            status = "source-digest-mismatch"
        elif current == source == saved_path:
            status = "source-path-and-digest-match"
        elif placements.matches_edition(source, current) and placements.matches_edition(saved_path, current):
            status = "relocated-source-and-digest-match"
        else:
            status = "source-custody-mismatch"
        counts[status] += 1
        ids = sorted(referencing_ids[source, receipt], key=id_order)
        if current != source and present:
            # A receipt qualifies only its own source and referencing nodes. A stale
            # edition remains findable without receiving verified relocation credit.
            resolution = "verified-relocation" if status == "relocated-source-and-digest-match" else status
            for dag_id in ids:
                located[dag_id, source] = current, resolution
        rows.append((entry["module"], source, current if present else "", receipt, saved_path,
                     expected, observed, status, ",".join(ids)))
    table = tsv((
        "module", "registered_source", "current_source", "receipt", "source_in_receipt",
        "source_sha256_in_receipt", "source_sha256_in_git", "source_binding", "referencing_dag_ids",
    ), rows)
    return table, counts, located


def render_lean_source_bindings(
    inventory: list[dict], nodes: dict, tracked: dict[str, str], blobs: dict[str, bytes]
) -> tuple[str, Counter]:
    """Render receipts using a supplied mapping of regular tracked files to Git blob IDs."""
    tree = _CatalogueSourceTree(tracked, blobs)
    table, counts, _ = _lean_binding_index(inventory, nodes, tree, ContractBindings(tree))
    return table, counts


CONTRACT_ROOT = "dag/derivations/10_snf_retirement/contracts_json"
CONTRACT_OBLIGATION = re.compile(
    r"\bThe contract (nf\.[A-Za-z0-9_.-]+) declares (?:"
    r"obligation ([\w.-]+)\b|this proof obligation, whitespace collapsed: "
    r"(?:id ([\w.-]+), |status Experimental conjecture))"
)


def render_normal_form_sources(nodes: dict, tracked: dict[str, str], reviewed: dict) -> str:
    """Connect named obligations to the manifests and source contracts they cite."""
    references = []
    for dag_id, node in nodes.items():
        match = CONTRACT_OBLIGATION.search(node["statement"])
        if match:
            contract_id, standard_id, recovered_id = match.groups()
            references.append((contract_id, dag_id, standard_id or recovered_id))

    header = (
        "contract_id", "obligation_id", "dag_id", "dag_status", "source_obligation_status",
        "primary_subject", "source_yaml", "archived_json", "source_revision",
        "source_yaml_sha256", "archived_json_sha256",
    )
    if not references:
        return tsv(header, [])

    manifest_path = f"{CONTRACT_ROOT}/MANIFEST.json"
    manifest_blob = tracked[manifest_path]
    manifest = json.loads(read_git_blobs({manifest_blob})[manifest_blob])
    entries = keyed(manifest["files"], "source")
    contracts = {}
    paths = set()
    for contract_id, _, _ in references:
        yaml_path = f"normal_forms/{contract_id}.yaml"
        manifest_entry = entries[yaml_path]
        json_path = f"{CONTRACT_ROOT}/{manifest_entry['json']}"
        contracts[contract_id] = yaml_path, json_path, manifest_entry
        paths.update((yaml_path, json_path))
    blobs = read_git_blobs({tracked[path] for path in paths})

    obligations = {}
    for contract_id, (yaml_path, json_path, entry) in contracts.items():
        yaml_bytes = blobs[tracked[yaml_path]]
        json_bytes = blobs[tracked[json_path]]
        if (hashlib.sha256(yaml_bytes).hexdigest() != entry["source_sha256"] or
                hashlib.sha256(json_bytes).hexdigest() != entry["json_sha256"]):
            raise ValueError(f"Normal-form contract source changed for {contract_id}")
        record = json.loads(json_bytes)
        if record["identity"]["id"] != contract_id:
            raise ValueError(f"Normal-form contract identity changed for {contract_id}")
        obligations[contract_id] = record["proof_obligations"]

    rows = []
    for contract_id, dag_id, obligation_id in sorted(references, key=lambda r: (r[0], id_order(r[1]))):
        matches = [ob for ob in obligations[contract_id] if ob.get("id") == obligation_id]
        if len(matches) != 1:
            raise ValueError(f"Normal-form obligation reference changed for {dag_id}: {obligation_id}")
        yaml_path, json_path, entry = contracts[contract_id]
        rows.append((
            contract_id, obligation_id or "", dag_id, nodes[dag_id]["status_detail"], matches[0]["status"],
            reviewed.get(dag_id, {}).get("primary", ""), yaml_path, json_path, manifest["source_commit"],
            entry["source_sha256"], entry["json_sha256"],
        ))
    return tsv(header, rows)


def catalogue_outputs(revision: str | None) -> dict[str, str]:
    graph, tracked, digest, regular = _load_graph_sources(revision)
    nodes = keyed(graph["nodes"], "id")
    vocabulary = keyed(json.loads((HERE / "vocabulary.json").read_text(encoding="utf-8")), "key")
    reviewed = keyed(json.loads((HERE / "reviews.json").read_text(encoding="utf-8")), "dag_id")
    inherited_records = keyed(
        json.loads((HERE / "inherited_discharges.json").read_text(encoding="utf-8")), "dag_id"
    )
    comparison_counts = check_review_comparisons(nodes, graph["edges"], reviewed)
    reviewed = check_inherited_discharges(nodes, graph["edges"], reviewed, inherited_records)
    supplies_count = Counter(edge["from"] for edge in graph["edges"] if edge["kind"] == "supplies_terms")
    sources = graph.get("source_graphs", {})
    stage_file = HERE / "source_stage_topics.json"
    stage_topics = source_stage_registry(sources, vocabulary, json.loads(stage_file.read_text(encoding="utf-8")))
    topics, topic_counts = render_topics(nodes, vocabulary, reviewed, supplies_count, stage_topics.get("tfqm"))
    with (HERE / "atlas_relocations.tsv").open(encoding="utf-8", newline="") as stream:
        relocations = verified_relocations(list(csv.DictReader(stream, delimiter="\t")), tracked)
    tree = _CatalogueSourceTree(regular)
    source_bindings, binding_counts, lean_placements = _lean_binding_index(
        graph.get("lean_inventory", []), nodes, tree, ContractBindings(tree)
    )
    files, link_counts, estate, estate_counts, folders, all_folders = render_files(
        nodes, set(tracked), relocations, reviewed, lean_placements
    )
    summary = {
        "dag_sha256_lf": digest,
        "canonical_nodes": len(nodes),
        "canonical_edges": len(graph["edges"]),
        "topic_review": dict(sorted(topic_counts.items())),
        "review_comparison": dict(sorted(comparison_counts.items())),
        "file_index_by_resolution": dict(sorted(link_counts.items())),
        "lean_receipt_source_bindings": dict(sorted(binding_counts.items())),
        "estate_by_registration": {
            f"{key[0]}/{key[1]}": count for key, count in sorted(estate_counts.items())
        },
        "embedded_source_stage_context": {
            namespace: sum(node.get("stage") in stage_topics.get(namespace, {})
                           for node in source["graph"]["nodes"])
            for namespace, source in sorted(sources.items())
        },
        "embedded_source_nodes": {
            namespace: len(source["graph"]["nodes"])
            for namespace, source in sorted(graph.get("source_graphs", {}).items())
        },
    }
    return {
        "dag_subjects.tsv": topics,
        "subject_claims.tsv": render_subject_claims(nodes, vocabulary, reviewed),
        "artifact_references.tsv": files,
        "lean_source_bindings.tsv": source_bindings,
        "file_estate.tsv": estate,
        "derivation_folders.tsv": folders,
        "estate_folders.tsv": all_folders,
        "normal_form_sources.tsv": render_normal_form_sources(nodes, tracked, reviewed),
        "source_ids.tsv": render_source_ids(sources, nodes, vocabulary, stage_topics),
        "summary.json": json.dumps(summary, indent=2) + "\n",
    }


def _infer_v2_repo_root(v2_root: Path, explicit_repo_root: Path | None = None) -> Path:
    if explicit_repo_root is not None:
        return explicit_repo_root.resolve()
    resolved = v2_root.resolve()
    for candidate in (resolved.parent.parent, resolved.parent):
        if (candidate / "dag/taxonomy/subject_systems.json").is_file() or (
            candidate / "dag/taxonomy/vocabulary.json"
        ).is_file():
            return candidate
    if resolved.parent.name == "dag":
        return resolved.parent.parent
    return ROOT


def validate_v2_taxonomy(v2_root: Path, *, repo_root: Path | None = None) -> dict:
    base_root = _infer_v2_repo_root(v2_root, repo_root)
    manifest = json.loads((v2_root / "manifest.json").read_text(encoding="utf-8"))
    sys_ref = manifest.get("subject_systems_ref")
    if sys_ref:
        if repo_root is not None or (base_root / sys_ref).is_file():
            sys_path = base_root / sys_ref
        elif (ROOT / sys_ref).is_file():
            sys_path = ROOT / sys_ref
        else:
            sys_path = base_root / sys_ref
    else:
        local_sys = base_root / "dag/taxonomy/subject_systems.json"
        sys_path = local_sys if local_sys.is_file() else (HERE / "subject_systems.json")

    vocab_candidate = sys_path.parent / "vocabulary.json"
    vocab_path = vocab_candidate if vocab_candidate.is_file() else (HERE / "vocabulary.json")

    ext_ref = manifest.get("vocabulary_extensions_dir")
    if ext_ref:
        if repo_root is not None or (base_root / ext_ref).is_dir():
            ext_dir = base_root / ext_ref
        elif (ROOT / ext_ref).is_dir():
            ext_dir = ROOT / ext_ref
        else:
            ext_dir = base_root / ext_ref
    else:
        local_ext = sys_path.parent / "vocabulary_extensions"
        ext_dir = local_ext if local_ext.is_dir() else (HERE / "vocabulary_extensions")

    systems = load_subject_systems(sys_path)
    vocabulary = load_vocabulary(include_extensions=True, extensions_dir=ext_dir, vocab_path=vocab_path)

    node_files = sorted((v2_root / "nodes").rglob("*.json"))
    edge_files = sorted((v2_root / "edges").rglob("*.json"))
    systems_used: Counter = Counter()
    review_states: Counter = Counter()
    for nf in node_files:
        node = json.loads(nf.read_text(encoding="utf-8"))
        nid = node["id"]
        id_order(nid, allow_generic=True)
        stmt_sha = sha256(node["statement"])
        if node.get("statement_sha256") != stmt_sha:
            raise ValueError(f"Statement SHA mismatch for {nid}")
        tax_rev = node.get("taxonomy_review")
        if tax_rev is not None:
            rev_sha = tax_rev.get("reviewed_statement_sha256")
            if rev_sha is not None and rev_sha != stmt_sha:
                raise ValueError(f"Reviewed claim changed. Read and renew the review for {nid}")
            review_states[tax_rev.get("topic_review", "reviewed")] += 1
        else:
            review_states["unreviewed"] += 1
        subjects = node.get("subjects") or []
        validate_subject_refs(subjects, systems, vocabulary)
        for s in subjects:
            systems_used[s["system"]] += 1

    return {
        "schema_version": manifest.get("schema_version", "2.0.0"),
        "v2_root": str(v2_root),
        "canonical_nodes": len(node_files),
        "canonical_edges": len(edge_files),
        "registered_subject_systems": sorted(systems),
        "vocabulary_entries": len(vocabulary),
        "systems_used": dict(sorted(systems_used.items())),
        "taxonomy_review_states": dict(sorted(review_states.items())),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["generate", "check"])
    parser.add_argument("--revision", help="Read the DAG and tracked filenames from this Git revision")
    parser.add_argument("--v2-root", help="Validate sharded DAG v2 taxonomy and subject extensions under this root")
    parser.add_argument("--repo-root", help="Repository root for resolving --v2-root and taxonomy references")
    args = parser.parse_args()
    if args.v2_root:
        explicit_repo = Path(args.repo_root).resolve() if args.repo_root else None
        raw_v2 = Path(args.v2_root)
        if raw_v2.is_absolute():
            v2_root = raw_v2
        elif explicit_repo is not None:
            v2_root = explicit_repo / raw_v2
        elif (Path.cwd() / raw_v2).exists():
            v2_root = Path.cwd() / raw_v2
        else:
            v2_root = ROOT / raw_v2
        summary = validate_v2_taxonomy(v2_root, repo_root=explicit_repo)
        print(json.dumps(summary, indent=2))
        return 0
    outputs = catalogue_outputs(args.revision)
    if args.mode == "generate":
        for name, contents in outputs.items():
            (HERE / name).write_text(contents, encoding="utf-8", newline="\n")
    else:
        differences = [
            name for name, contents in outputs.items()
            if not (HERE / name).is_file() or (HERE / name).read_text(encoding="utf-8") != contents
        ]
        if differences:
            parser.exit(1, "Taxonomy index differs: " + ", ".join(differences) + "\n")
    print(outputs["summary.json"], end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
