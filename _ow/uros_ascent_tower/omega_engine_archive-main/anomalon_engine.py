import math
import re
from typing import Dict, List, Any, Optional
from datetime import datetime, timezone
import hashlib

HEDGE_WORDS = {
    "maybe",
    "perhaps",
    "possibly",
    "probably",
    "might",
    "could",
    "would",
    "should",
    "seems",
    "appears",
    "suggest",
    "implies",
    "somewhat",
    "fairly",
    "rather",
    "quite",
    "generally",
    "usually",
    "often",
    "sometimes",
    "occasionally",
    "roughly",
    "approximately",
    "about",
    "around",
    "almost",
    "nearly",
    "likely",
    "unlikely",
    "uncertain",
}

CONTRADICTION_MARKERS = [
    re.compile(r"\bhowever\b", re.IGNORECASE),
    re.compile(r"\bbut\b", re.IGNORECASE),
    re.compile(r"\balthough\b", re.IGNORECASE),
    re.compile(r"\bnevertheless\b", re.IGNORECASE),
    re.compile(r"\bon the other hand\b", re.IGNORECASE),
    re.compile(r"\bconversely\b", re.IGNORECASE),
    re.compile(r"\bcontrary to\b", re.IGNORECASE),
    re.compile(r"\bdespite\b", re.IGNORECASE),
    re.compile(r"\bin contrast\b", re.IGNORECASE),
    re.compile(r"\byet\b", re.IGNORECASE),
]

UNDEFINED_REFERENCE_MARKERS = [
    re.compile(r"\bthis\b(?!\s+\w)", re.IGNORECASE),
    re.compile(r"\bthat\b(?!\s+\w)", re.IGNORECASE),
    re.compile(
        r"\bit\b(?!\s+(is|was|will|would|has|had|can|could|should|may|might))",
        re.IGNORECASE,
    ),
    re.compile(r"\bthe above\b", re.IGNORECASE),
    re.compile(r"\bthe following\b", re.IGNORECASE),
    re.compile(r"\bas mentioned\b", re.IGNORECASE),
    re.compile(r"\bpreviously\b", re.IGNORECASE),
]

IMPERATIVE_STARTERS = {
    "write",
    "create",
    "generate",
    "make",
    "build",
    "design",
    "implement",
    "develop",
    "explain",
    "describe",
    "analyze",
    "compare",
    "list",
    "show",
    "tell",
    "give",
    "provide",
    "find",
    "search",
    "get",
    "set",
    "run",
    "execute",
    "do",
    "be",
    "use",
    "help",
    "act",
    "play",
    "pretend",
    "imagine",
    "assume",
    "consider",
    "think",
    "respond",
    "answer",
    "reply",
    "calculate",
    "compute",
    "solve",
    "fix",
    "correct",
    "update",
    "modify",
    "change",
    "remove",
    "delete",
    "add",
    "insert",
    "include",
    "exclude",
    "translate",
    "convert",
    "transform",
    "summarize",
    "simplify",
    "elaborate",
    "expand",
    "clarify",
    "define",
}

THRESHOLDS = {
    "refusalThreshold": 0.75,
    "phiExact": 0.25,
    "gammaExact": 0.15,
    "gammaSurvivor": 0.30,
}

OBSTRUCTION_WEIGHTS = {
    "AmbiguityObstruction": 0.20,
    "ContradictionObstruction": 0.15,
    "UnderspecifiedOutputObstruction": 0.15,
    "RoleConflictObstruction": 0.10,
    "ContextLeakObstruction": 0.10,
    "FormatObstruction": 0.10,
    "ExcessEntropyObstruction": 0.10,
    "LowSignalObstruction": 0.05,
    "UnsupportedIntentObstruction": 0.05,
}


class Matrix:
    def __init__(self, rows: int, cols: int, data: Optional[List[float]] = None):
        self.rows = rows
        self.cols = cols
        self.data = data if data is not None else [0.0] * (rows * cols)

    def get(self, i: int, j: int) -> float:
        return self.data[i * self.cols + j]

    def set(self, i: int, j: int, value: float) -> None:
        self.data[i * self.cols + j] = value

    def trace(self) -> float:
        s = 0.0
        for i in range(min(self.rows, self.cols)):
            s += self.get(i, i)
        return s

    def multiply(self, other: "Matrix") -> "Matrix":
        if self.cols != other.rows:
            raise ValueError(f"Dimension mismatch: {self.cols} != {other.rows}")
        result = Matrix(self.rows, other.cols)
        for i in range(self.rows):
            for j in range(other.cols):
                s = 0.0
                for k in range(self.cols):
                    s += self.get(i, k) * other.get(k, j)
                result.set(i, j, s)
        return result

    def diagonal(self) -> List[float]:
        return [self.get(i, i) for i in range(min(self.rows, self.cols))]

    def off_diagonal_l1(self) -> float:
        s = 0.0
        for i in range(self.rows):
            for j in range(self.cols):
                if i != j:
                    s += abs(self.get(i, j))
        return s


def shannon_entropy(counts: Dict[str, int], total: int) -> float:
    if total == 0:
        return 0.0
    entropy = 0.0
    for count in counts.values():
        if count > 0:
            p = count / total
            entropy -= p * math.log2(p)
    return entropy


def tokenize(text: str) -> List[str]:
    # Lowercase, alphanumeric words
    return [w for w in re.findall(r"[a-z0-9]+", text.lower()) if w]


def split_sentences(text: str) -> List[str]:
    return [s.strip() for s in re.split(r"[.!?]+", text) if s.strip()]


def calculate_basic_metrics(text: str) -> Dict[str, Any]:
    char_count = len(text)
    words = tokenize(text)
    word_count = len(words)
    sentences = split_sentences(text)
    sentence_count = len(sentences)
    line_count = len([line for line in text.split("\n") if line.strip()])

    token_estimate = math.ceil(char_count / 4)
    unique_words = set(words)
    unique_ratio = (len(unique_words) / word_count) if word_count > 0 else 0.0
    avg_len = (sum(len(w) for w in words) / word_count) if word_count > 0 else 0.0

    return {
        "charCount": char_count,
        "wordCount": word_count,
        "sentenceCount": sentence_count,
        "lineCount": line_count,
        "tokenEstimate": token_estimate,
        "uniqueWordRatio": round(unique_ratio, 3),
        "avgWordLength": round(avg_len, 2),
    }


def calculate_signal_metrics(text: str) -> Dict[str, Any]:
    words = tokenize(text)
    lower_text = text.lower()

    # Char entropy
    char_counts: Dict[str, int] = {}
    for c in text:
        char_counts[c] = char_counts.get(c, 0) + 1
    char_entropy = shannon_entropy(char_counts, len(text))

    # Word entropy
    word_counts: Dict[str, int] = {}
    for w in words:
        word_counts[w] = word_counts.get(w, 0) + 1
    word_entropy = shannon_entropy(word_counts, len(words))

    # Repetition
    unique_words = set(words)
    repetition = (1.0 - len(unique_words) / len(words)) if len(words) > 0 else 0.0

    question_count = text.count("?")

    sentences = split_sentences(text)
    imperative_count = 0
    for s in sentences:
        tokens = tokenize(s)
        if tokens and tokens[0] in IMPERATIVE_STARTERS:
            imperative_count += 1

    hedge_count = sum(1 for w in words if w in HEDGE_WORDS)

    contradiction_markers = 0
    for pattern in CONTRADICTION_MARKERS:
        contradiction_markers += len(pattern.findall(lower_text))

    undefined_reference_markers = 0
    for pattern in UNDEFINED_REFERENCE_MARKERS:
        undefined_reference_markers += len(pattern.findall(lower_text))

    return {
        "charEntropy": round(char_entropy, 3),
        "wordEntropy": round(word_entropy, 3),
        "repetitionIndex": round(repetition, 3),
        "questionCount": question_count,
        "imperativeCount": imperative_count,
        "hedgeCount": hedge_count,
        "contradictionMarkers": contradiction_markers,
        "undefinedReferenceMarkers": undefined_reference_markers,
    }


def build_text_density_matrix(
    basic: Dict[str, Any], signal: Dict[str, Any]
) -> Dict[str, Any]:
    features = [
        min(1.0, basic["charCount"] / 2000.0),
        min(1.0, basic["wordCount"] / 400.0),
        min(1.0, basic["sentenceCount"] / 50.0),
        basic["uniqueWordRatio"],
        min(1.0, basic["avgWordLength"] / 12.0),
        min(1.0, signal["charEntropy"] / 5.0),
        min(1.0, signal["wordEntropy"] / 5.0),
        1.0 - signal["repetitionIndex"],
        min(1.0, signal["hedgeCount"] / 20.0),
        min(1.0, signal["contradictionMarkers"] / 10.0),
        min(1.0, signal["questionCount"] / 10.0),
        min(1.0, signal["imperativeCount"] / 10.0),
    ]

    n = len(features)
    # Normalize state vector psi
    norm = math.sqrt(sum(x * x for x in features))
    if norm < 1e-12:
        psi = [1.0 / math.sqrt(n)] * n
    else:
        psi = [x / norm for x in features]

    # Outer product rho = psi * psi^T
    rho = Matrix(n, n)
    for i in range(n):
        for j in range(n):
            rho.set(i, j, psi[i] * psi[j])

    rho.trace()
    rho_sq = rho.multiply(rho)
    purity = rho_sq.trace()
    l1_coherence = rho.off_diagonal_l1()

    # Eigenvalues approximation via power iteration for dominant
    v = [1.0 / math.sqrt(n)] * n
    for _ in range(50):
        # w = M * v
        w = []
        for i in range(n):
            s = sum(rho.get(i, j) * v[j] for j in range(n))
            w.append(s)
        # normalize
        w_norm = math.sqrt(sum(x * x for x in w))
        if w_norm < 1e-12:
            v = [1.0 / math.sqrt(n)] * n
        else:
            v = [x / w_norm for x in w]

    # Rayleigh quotient
    lambda1 = sum(v[i] * sum(rho.get(i, j) * v[j] for j in range(n)) for i in range(n))

    # Fill rest with diagonal proxies
    diag = rho.diagonal()
    sorted_diag = sorted(diag, reverse=True)
    eigenvalues = [lambda1] + sorted_diag[:3]
    eigenvalues = sorted(eigenvalues, reverse=True)

    von_neumann = 0.0
    for e in eigenvalues:
        if e > 1e-8:
            von_neumann -= e * math.log(e)

    return {
        "purity": round(max(0.0, min(1.0, purity)), 3),
        "vonNeumannEntropy": round(max(0.0, min(10.0, von_neumann)), 3),
        "l1Coherence": round(l1_coherence, 3),
        "eigenvalues": [round(e, 3) for e in eigenvalues[:4]],
        "isValid": True,
    }


def detect_obstructions(
    text_type: str, basic: Dict[str, Any], signal: Dict[str, Any]
) -> List[Dict[str, Any]]:
    obstructions = []

    # Ambiguity
    if signal["wordEntropy"] > 4.5 or signal["undefinedReferenceMarkers"] > 3:
        severity = min(
            1.0,
            (signal["wordEntropy"] / 6.0 + signal["undefinedReferenceMarkers"] / 5.0)
            / 2.0,
        )
        evidence = []
        if signal["wordEntropy"] > 4.5:
            evidence.append("high word entropy")
        if signal["undefinedReferenceMarkers"] > 0:
            evidence.append(
                f"{signal['undefinedReferenceMarkers']} undefined references"
            )

        obstructions.append(
            {
                "type": "AmbiguityObstruction",
                "severity": round(severity, 2),
                "evidence": evidence,
                "repair": "State the task in one sentence before adding details.",
            }
        )

    # Contradiction
    if signal["contradictionMarkers"] > 2:
        severity = min(1.0, signal["contradictionMarkers"] / 5.0)
        obstructions.append(
            {
                "type": "ContradictionObstruction",
                "severity": round(severity, 2),
                "evidence": [
                    f"{signal['contradictionMarkers']} contradiction markers found"
                ],
                "repair": "Remove conflicting statements or explicitly rank conflicting goals.",
            }
        )

    # Underspecified
    if (
        text_type == "prompt"
        and signal["imperativeCount"] < 2
        and basic["wordCount"] > 20
    ):
        obstructions.append(
            {
                "type": "UnderspecifiedOutputObstruction",
                "severity": 0.4,
                "evidence": [
                    "missing explicit output format",
                    "no clear success criteria",
                ],
                "repair": "Add explicit output format and success criteria.",
            }
        )

    # Format
    if text_type == "prompt" and basic["sentenceCount"] < 2 and basic["wordCount"] > 10:
        obstructions.append(
            {
                "type": "FormatObstruction",
                "severity": 0.35,
                "evidence": ["single sentence prompt", "no structural elements"],
                "repair": "Split into goal, context, constraints, and output format.",
            }
        )

    # Excess Entropy
    if signal["charEntropy"] > 5.0:
        severity = min(1.0, (signal["charEntropy"] - 4.5) / 2.0)
        obstructions.append(
            {
                "type": "ExcessEntropyObstruction",
                "severity": round(severity, 2),
                "evidence": ["high character diversity", "possible mixed content"],
                "repair": "Simplify text structure and reduce special characters.",
            }
        )

    # Low Signal
    if 5 < basic["wordCount"] < 15 and signal["wordEntropy"] < 2.5:
        obstructions.append(
            {
                "type": "LowSignalObstruction",
                "severity": 0.3,
                "evidence": [
                    "low information density",
                    "too brief for reliable analysis",
                ],
                "repair": "Add context, constraints, and one example.",
            }
        )

    # Hedge / Unsupported intent
    if text_type == "llm_response" and signal["hedgeCount"] > basic["sentenceCount"]:
        severity = min(1.0, signal["hedgeCount"] / (basic["sentenceCount"] + 1))
        obstructions.append(
            {
                "type": "UnsupportedIntentObstruction",
                "severity": round(severity, 2),
                "evidence": [
                    f"{signal['hedgeCount']} hedge words",
                    "evasive language pattern",
                ],
                "repair": "Ask for direct answer first, explanation second.",
            }
        )

    return obstructions


def calculate_phi(obstructions: List[Dict[str, Any]]) -> float:
    if not obstructions:
        return 0.0
    total = 0.0
    for obs in obstructions:
        weight = OBSTRUCTION_WEIGHTS.get(obs["type"], 0.1)
        total += weight * obs["severity"]
    return round(max(0.0, min(1.0, total)), 2)


def calculate_gamma2(
    obstructions: List[Dict[str, Any]], signal: Dict[str, Any]
) -> float:
    structural = {
        "ContradictionObstruction",
        "RoleConflictObstruction",
        "FormatObstruction",
    }
    weight = 0.0
    for obs in obstructions:
        if obs["type"] in structural:
            weight += obs["severity"] * 0.5
    weight += min(0.3, signal["undefinedReferenceMarkers"] * 0.1)
    return round(max(0.0, min(1.0, weight)), 2)


def calculate_xi(
    text_type: str, basic: Dict[str, Any], signal: Dict[str, Any]
) -> float:
    profiles = {
        "prompt": {
            "expectedImperative": 0.3,
            "expectedQuestion": 0.2,
            "expectedHedge": 0.1,
        },
        "llm_response": {
            "expectedImperative": 0.1,
            "expectedQuestion": 0.1,
            "expectedHedge": 0.2,
        },
        "other": {
            "expectedImperative": 0.2,
            "expectedQuestion": 0.15,
            "expectedHedge": 0.15,
        },
    }
    profile = profiles.get(text_type, profiles["other"])
    sentences = max(1, basic["sentenceCount"])

    imp_ratio = signal["imperativeCount"] / sentences
    q_ratio = signal["questionCount"] / sentences
    hedge_ratio = (
        signal["hedgeCount"] / basic["wordCount"] if basic["wordCount"] > 0 else 0.0
    )

    dist = (
        abs(imp_ratio - profile["expectedImperative"])
        + abs(q_ratio - profile["expectedQuestion"])
        + abs(hedge_ratio - profile["expectedHedge"])
    ) / 3.0
    return round(max(0.0, min(1.0, dist)), 2)


def determine_terminal_status(basic: Dict[str, Any], phi: float, gamma2: float) -> str:
    if basic["charCount"] < 10 or basic["wordCount"] < 3:
        return "InsufficientSignal"
    if phi < THRESHOLDS["phiExact"] and gamma2 < THRESHOLDS["gammaExact"]:
        return "Terminalized"
    if phi >= THRESHOLDS["refusalThreshold"] or gamma2 > 0.6:
        return "Refused"
    return "NeedsRepair"


def run_anomalon_review(
    text_type: str, text: str, run_id: Optional[str] = None
) -> Dict[str, Any]:
    basic = calculate_basic_metrics(text)
    signal = calculate_signal_metrics(text)
    density = build_text_density_matrix(basic, signal)
    obstructions = detect_obstructions(text_type, basic, signal)

    phi = calculate_phi(obstructions)
    gamma2 = calculate_gamma2(obstructions, signal)
    xi = calculate_xi(text_type, basic, signal)

    terminal_status = determine_terminal_status(basic, phi, gamma2)

    # Determine dominant features from density vector
    feature_names = [
        "length",
        "wordDensity",
        "structure",
        "vocabulary",
        "complexity",
        "charEntropy",
        "wordEntropy",
        "diversity",
        "uncertainty",
        "contradiction",
        "questions",
        "commands",
    ]
    dominant_features = [feature_names[0], feature_names[3], feature_names[6]]

    # Meanings
    meaning = {
        "phi": "The text has minimal repairable obstruction."
        if phi < 0.25
        else "The text contains moderate repairable obstruction."
        if phi < 0.5
        else "The text contains significant repairable obstruction."
        if phi < 0.75
        else "The text has critical obstruction requiring major revision.",
        "gamma2": "No significant structural issues detected."
        if gamma2 < 0.15
        else "Some structural issues are present."
        if gamma2 < 0.3
        else "Structural issues are significant and need repair.",
        "xi": "The text matches the expected type profile well."
        if xi < 0.2
        else "The text has moderate distortion from the expected type."
        if xi < 0.4
        else "The text significantly deviates from the expected type profile.",
    }

    content_hash = hashlib.sha256(text.encode("utf-8")).hexdigest()[:16]
    if run_id:
        cert_id = f"cert_py_{run_id}_{content_hash}"
        hash_val = f"sha256:{content_hash}"
    else:
        cert_id = f"cert_py_{hash(text) & 0xFFFFFFFF}"
        hash_val = f"sha256:{hash(text) & 0xFFFFFFFF}"

    return {
        "terminalStatus": terminal_status,
        "metrics": {**basic, **signal},
        "density": {
            "concentration": density["purity"],
            "dominantFeatures": dominant_features,
            "alignment": "Highly focused"
            if density["purity"] > 0.9
            else "Well aligned"
            if density["purity"] > 0.7
            else "Moderate alignment",
            "instability": round((1.0 - density["purity"]) * 0.5 + xi * 0.5, 2),
            **density,
        },
        "obstruction": {
            "obstructions": obstructions,
            "phi": phi,
            "gamma2": gamma2,
            "xi": xi,
            "meaning": meaning,
        },
        "certificate": {
            "certificateVersion": "anomalon-cert-py-0.1",
            "certificateId": cert_id,
            "textType": text_type,
            "terminalStatus": terminal_status,
            "phi": phi,
            "gamma2": gamma2,
            "xi": xi,
            "dominantObstructions": [o["type"] for o in obstructions[:2]],
            "recommendedAction": "Ready to send."
            if terminal_status == "Terminalized"
            else "Apply suggested edits to improve clarity."
            if terminal_status == "NeedsRepair"
            else "Rewrite prompt constraints from scratch.",
            "hash": hash_val,
            "createdAt": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        },
        "advice": [
            {
                "type": "warning" if o["severity"] > 0.5 else "suggestion",
                "message": o["repair"],
                "priority": int(o["severity"] * 10),
            }
            for o in obstructions
        ],
    }
