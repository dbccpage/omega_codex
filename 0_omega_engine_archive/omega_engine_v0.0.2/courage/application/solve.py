"""courage/application/solve.py — Full pipeline: perceive → retinue → trace.

Ported from run_omega.py (git history). Adapted for courage directory layout:
  - .intelligence → courage/.intelligence
  - .compost      → courage/.compost
  - .narratives   → courage/.intelligence/.narratives

Usage:
    python -m courage solve --file path.md
    python -m courage solve "prompt text"
"""

import hashlib
import json
import os
import re
import time
from datetime import datetime, timezone
from pathlib import Path
from uuid import uuid4


# ── Gemini client (thread-local to avoid cross-thread singleton issues) ─
import threading
_GEMINI_TL = threading.local()


def _get_gemini():
    """Return a per-thread genai Client (avoids singleton cross-thread issues)."""
    if not getattr(_GEMINI_TL, 'client', None):
        from google import genai
        from dotenv import load_dotenv
        
        load_dotenv()
        
        # google-genai prioritizes GOOGLE_API_KEY over GEMINI_API_KEY, but GOOGLE_API_KEY
        # is sometimes invalid in this environment. We force GEMINI_API_KEY.
        if "GOOGLE_API_KEY" in os.environ and "GEMINI_API_KEY" in os.environ:
            os.environ.pop("GOOGLE_API_KEY")

        api_key = os.environ.get("GEMINI_API_KEY")
        if not api_key:
            raise RuntimeError("No GEMINI_API_KEY in environment")

        # Strip any accidental newlines or chained string values from faulty .env parsing
        api_key_clean = api_key.split()[-1].strip()
        _GEMINI_TL.client = genai.Client(api_key=api_key_clean)
    return _GEMINI_TL.client


def call_gemini(prompt, system=None, model="gemini-2.5-pro", temperature=0.7,
                max_tokens=8192, retries=2):
    """Call Gemini API with retry. Returns text."""
    from google.genai import types
    client = _get_gemini()

    full = f"[SYSTEM]\n{system}\n[/SYSTEM]\n\n{prompt}" if system else prompt
    contents = [types.Content(role="user", parts=[types.Part(text=full)])]

    for attempt in range(retries + 1):
        try:
            resp = client.models.generate_content(
                model=model, contents=contents,
                config=types.GenerateContentConfig(
                    temperature=temperature, max_output_tokens=max_tokens))
            text = ""
            if resp.text:
                text = resp.text
            elif resp.candidates and resp.candidates[0].content and resp.candidates[0].content.parts:
                text = "".join(p.text for p in resp.candidates[0].content.parts
                              if hasattr(p, "text") and p.text)
            if text:
                return text
            if attempt < retries:
                print(f"    (empty response, retry {attempt+2}/{retries+1}...)")
                time.sleep(3)
        except Exception as e:
            if attempt < retries:
                print(f"    (error: {e}, retry {attempt+2}/{retries+1}...)")
                time.sleep(5)
            else:
                raise
    return "[NO RESPONSE FROM MODEL]"


# ── Helpers ──────────────────────────────────────────────────────

def _extract_prompt_body(text):
    """Extract prompt from [PROMPTBODY]...[/PROMPTBODY] tags, or return full text."""
    if "[PROMPTBODY]" in text:
        start = text.index("[PROMPTBODY]") + len("[PROMPTBODY]")
        end = text.index("[/PROMPTBODY]")
        return text[start:end].strip()
    return text.strip()


def _extract_code(text: str, is_plain: bool = False) -> tuple[str, bool]:
    """Extract code from fenced code blocks in LLM responses.

    Handles common LLM output variations:
      - ```rust, ```rs, ```lean, ```Rust (case-insensitive lang tag)
      - Whitespace before/after fences
      - Multiple blocks (joined)
      - Unfenced code detected by Rust keyword heuristic
      - Incomplete fences (opening without closing)

    Returns (code, was_stripped).
    """
    if not text:
        return "", True

    # 0. Algebraic block <A>...</A>
    m = re.search(r'<A>(.*?)</A>', text, re.DOTALL | re.IGNORECASE)
    if m:
        return m.group(1).strip(), True

    if not text or not text.strip():
        return "", True

    # 1. Try language-specific fences (rust/rs/lean), case-insensitive
    for pattern in (
        r'```(?:rust|rs)\b[^\n]*\n(.*?)```',   # rust/rs
        r'```lean\b[^\n]*\n(.*?)```',            # lean
    ):
        blocks = re.findall(pattern, text, re.DOTALL | re.IGNORECASE)
        if blocks:
            code = "\n\n".join(b.strip() for b in blocks if b.strip())
            if code:
                stripped = len(code) < len(text) * 0.9
                return code, stripped

    # 2. Generic code fences (``` with any or no language tag)
    blocks = re.findall(r'```\w*\n(.*?)```', text, re.DOTALL)
    if blocks:
        code = "\n\n".join(b.strip() for b in blocks if b.strip())
        if code:
            return code, True

    # 3. Incomplete fence: opening ``` but no closing (LLM truncation)
    m = re.search(r'```(?:rust|rs|lean)?\b[^\n]*\n(.+)', text, re.DOTALL | re.IGNORECASE)
    if m:
        candidate = m.group(1).strip()
        # Strip trailing ``` if present at end
        candidate = re.sub(r'```\s*$', '', candidate).strip()
        if candidate and len(candidate) > 50:
            return candidate, True

    # 4. Unfenced Rust: detect by keyword heuristic on first non-empty line
    rust_starts = ('//!', 'use ', 'pub ', 'mod ', 'fn ', '#[', 'struct ',
                   'enum ', 'impl ', 'trait ', 'type ', 'const ', 'static ',
                   'extern ', 'unsafe ')
    lines = text.strip().splitlines()
    for line in lines:
        stripped_line = line.strip()
        if stripped_line and any(stripped_line.startswith(kw) for kw in rust_starts):
            return text.strip(), False
        if stripped_line and not stripped_line.startswith(('#', '>', '-', '*', '/')):
            break  # Non-rust, non-comment first content line

    # 5. Lean/math keywords
    lean_starts = ('import ', 'theorem ', 'def ', 'lemma ', 'structure ',
                   'namespace ', 'open ')
    for line in lines:
        stripped_line = line.strip()
        if stripped_line and any(stripped_line.startswith(kw) for kw in lean_starts):
            return text.strip(), False
        if stripped_line:
            break

    if is_plain:
        return text.strip(), False

    return "", True


# ── Antibody system ──────────────────────────────────────────────
#
# Three-tier hint format:
#   Tier 1 (LLM):    Compact RDSA <IMMUNE> block (~30 tokens for all)
#   Tier 2 (UNS):    Human-readable markdown narrative
#   Tier 3 (internal): Density matrix eigenvalues (future: l097 → l108)

# Static antibody map: category → {type, compact, verbose}
# "type" drives RDSA bucketing:
#   suppress  — avoid pattern (negative, from composting)
#   enforce   — mandatory rule (constraint)
#   prefer    — suggest known-good approach (positive, from consecration)
#              prefer antibodies have a confidence score that decays over time
ANTIBODY_MAP = {
    "typeclass_synthesis_failure": {"type": "enforce", "compact": "named_instances_only", "verbose": "named instances only (haveI/letI), never anonymous typeclass binders in ∃"},
    "elaboration_error":          {"type": "enforce", "compact": "inferrable_implicits", "verbose": "all implicits must be inferrable; use @ for explicit application"},
    "incomplete_proof":           {"type": "suppress", "compact": "incomplete_proof", "verbose": "complete proof required, never use sorry"},
    "mathematical_inaccuracy":    {"type": "enforce", "compact": "boundary_derivatives", "verbose": "use HasFDerivWithinAt at boundaries, right-derivative at t=0 for semigroups"},
    "missing_import":             {"type": "enforce", "compact": "all_imports", "verbose": "include all imports; manifolds need Mathlib.Geometry.Manifold.SmoothManifoldWithCorners"},
    "universe_mismatch":          {"type": "enforce", "compact": "explicit_universes", "verbose": "explicit universe u v declarations, consistent across all structures"},
    "missing_proof":              {"type": "suppress", "compact": "missing_proof", "verbose": "every theorem and lemma must have a proof body"},
    "dummy_definitions":          {"type": "enforce", "compact": "real_types_only", "verbose": "no axiomatized shims — use real types or build from primitives"},
    "fragmented_submission":      {"type": "enforce", "compact": "single_complete_file", "verbose": "output one complete file, no meta-commentary or self-reflection"},
    "typeclass_resolution_error": {"type": "enforce", "compact": "register_instances", "verbose": "register instances with @[instance] or use letI/haveI in proof context"},
    "trivial_counterexample":     {"type": "enforce", "compact": "injective_required", "verbose": "ι must be Injective (Function.Injective ι), never allow zero map"},
    "sorry_used":                 {"type": "suppress", "compact": "sorry_used", "verbose": "never use sorry — provide complete proof terms"},
    "missing_assumption":         {"type": "enforce", "compact": "smoothness_hypotheses", "verbose": "include all required smoothness hypotheses (ContDiff ℝ n for args)"},
    "type_error":                 {"type": "enforce", "compact": "def_for_data", "verbose": "use def for data, lemma/theorem for propositions only"},
    "NO_CODE":                    {"type": "suppress", "compact": "NO_CODE", "verbose": "output must be valid code, no prose or commentary"},
    "FORMAT_VIOLATION":           {"type": "enforce", "compact": "single_complete_file", "verbose": "single complete file with imports at top"},
    "parse_error":                {"type": "suppress", "compact": "parse_error", "verbose": "output must be syntactically valid"},
    "compilation_failure":        {"type": "suppress", "compact": "compilation_failure", "verbose": "output must compile without errors"},
    # Auto-synthesized categories (no verbose — just the pattern name)
    "tautological_lemma":         {"type": "suppress", "compact": "tautological_lemma", "verbose": "no tautological restatements of axioms"},
    "mathematical_error":         {"type": "suppress", "compact": "mathematical_error", "verbose": "all mathematics must be correct"},
    "H^1 semantic detachment":    {"type": "suppress", "compact": "H1_detachment", "verbose": "maintain semantic coherence (H¹ = 0)"},
    "H^2 formal bound violation": {"type": "suppress", "compact": "H2_violation", "verbose": "respect formal bounds (H² bounded)"},
    "false_lemma":                {"type": "suppress", "compact": "false_lemma", "verbose": "no false lemmas or incorrect claims"},
    "incomplete_testing":         {"type": "suppress", "compact": "incomplete_testing", "verbose": "tests must cover edge cases"},
    "inappropriate_error_handling": {"type": "enforce", "compact": "Result_not_panic", "verbose": "use Result<T,E> for error handling, not panic"},
    "brittle_testing":            {"type": "enforce", "compact": "epsilon_cmp", "verbose": "use epsilon comparison for f64, not assert_eq!"},
    "type_anemia":                {"type": "enforce", "compact": "newtype_pattern", "verbose": "use newtypes for distinct physical quantities"},
}


def _load_antibodies(courage_dir, fingerprint):
    """Load antibodies from compost history.

    Returns list of structured antibody dicts:
        [{"category": str, "type": "suppress"|"enforce", "compact": str,
          "verbose": str, "frequency": int}, ...]

    At most 10 antibodies returned.
    """
    from collections import Counter

    # Load gardener-generated antibody JSON files
    gardener_abs = {}
    ab_dir = courage_dir / ".intelligence" / ".antibodies"
    if ab_dir.is_dir():
        for ab_file in ab_dir.glob("*.json"):
            try:
                data = json.loads(ab_file.read_text(encoding="utf-8"))
                cat = data["category"]
                gardener_abs[cat] = {
                    "frequency": data.get("frequency", 1),
                    "severity": data.get("severity", 1),
                }
            except (json.JSONDecodeError, OSError, KeyError):
                continue

    # Scan compost directory for failure frequency
    compost_dir = courage_dir / ".compost"
    if not compost_dir.is_dir():
        return []

    category_counts = Counter()
    fingerprint_failures = []

    for meta_file in compost_dir.glob("*.compost.json"):
        try:
            data = json.loads(meta_file.read_text(encoding="utf-8"))
        except (json.JSONDecodeError, OSError):
            continue
        cats = data.get("failure_categories", [])
        for cat in cats:
            category_counts[cat] += 1
        if data.get("fingerprint") == fingerprint:
            fingerprint_failures.extend(cats)

    results = []
    seen = set()

    def _make_hint(cat, freq=1):
        """Build structured antibody hint from category name."""
        entry = ANTIBODY_MAP.get(cat)
        if entry:
            return {
                "category": cat,
                "type": entry["type"],
                "compact": entry["compact"],
                "verbose": entry["verbose"],
                "frequency": freq,
            }
        # Unknown category — default to suppress with the raw name
        return {
            "category": cat,
            "type": "suppress",
            "compact": cat.replace(" ", "_").replace("^", ""),
            "verbose": f"avoid {cat}",
            "frequency": freq,
        }

    # Priority 1: exact-match failures for this fingerprint
    for cat in fingerprint_failures:
        if cat not in seen:
            results.append(_make_hint(cat, category_counts.get(cat, 1)))
            seen.add(cat)

    # Priority 2: frequent failures (≥3) across all prompts
    for cat, count in category_counts.most_common():
        if count >= 3 and cat not in seen:
            results.append(_make_hint(cat, count))
            seen.add(cat)

    # Priority 3: load mutation_rules from expert antibody files
    for r in results:
        ab_file = ab_dir / f"{r['category'].replace(' ', '_').replace('^', '')}.json"
        if ab_file.exists():
            try:
                data = json.loads(ab_file.read_text(encoding="utf-8"))
                if "mutation_rule" in data:
                    r["mutation_rule"] = data["mutation_rule"]
                if data.get("verbose") and data["verbose"] != f"avoid {r['category']}":
                    r["verbose"] = data["verbose"]
            except (json.JSONDecodeError, OSError):
                pass

    return results[:10]


def _format_antibodies_for_llm(antibodies):
    """Format antibodies as compact RDSA <IMMUNE> block for LLM injection.

    ~30 tokens for all antibodies combined (vs ~280 for verbose English).
    LLMs parse XML tags natively — trained on billions of these patterns.
    """
    if not antibodies:
        return ""

    suppress = []
    enforce = []
    for ab in antibodies:
        if ab["type"] == "suppress":
            suppress.append(ab["compact"])
        else:
            enforce.append(ab["compact"])

    lines = ["<IMMUNE>"]
    if suppress:
        lines.append(f"SUPPRESS: {', '.join(suppress)}")
    if enforce:
        lines.append(f"ENFORCE: {', '.join(enforce)}")
    lines.append("</IMMUNE>")
    return "\n".join(lines)


def _format_antibodies_for_nar(antibodies):
    """Format antibodies as human-readable markdown for UNS narrative."""
    if not antibodies:
        return []

    lines = ["### Immune System Antibodies\n"]
    lines.append(f"Loaded **{len(antibodies)}** constraints from compost history:\n")

    suppress = [ab for ab in antibodies if ab["type"] == "suppress"]
    enforce = [ab for ab in antibodies if ab["type"] == "enforce"]
    mutating = [ab for ab in antibodies if ab.get("mutation_rule")]

    if suppress:
        lines.append("**Suppress** (avoid these failure patterns):")
        for ab in suppress:
            lines.append(f"- `{ab['category']}` ({ab['frequency']}×): {ab['verbose']}")
        lines.append("")

    if enforce:
        lines.append("**Enforce** (mandatory constraints):")
        for ab in enforce:
            lines.append(f"- `{ab['category']}` ({ab['frequency']}×): {ab['verbose']}")
        lines.append("")

    if mutating:
        lines.append("**🧬 Prompt Mutations Active** (architectures auto-added to prompt):")
        for ab in mutating:
            lines.append(f"- `{ab['category']}` → {ab['mutation_rule'].get('description', 'see rule')}")
        lines.append("")

    # Also show compact LLM injection for transparency
    lines.append("**LLM Injection** (compact RDSA block):")
    lines.append(f"```xml\n{_format_antibodies_for_llm(antibodies)}\n```\n")

    return lines


def _apply_prompt_mutations(prompt, antibodies):
    """Apply prompt architecture mutations from antibodies with mutation_rules.

    This is the Gödel loop: when a failure pattern reaches threshold frequency,
    its antibody carries a mutation_rule that surgically rewrites the prompt to
    enforce the missing structure. The LLM doesn't need to be asked again —
    the prompt is evolved to prevent the failure at generation time.

    mutation_rule schema:
        {
          "description": str,          # human-readable explanation
          "trigger_threshold": int,    # min frequency to activate (default: 3)
          "injection_location": str,   # "before_output_spec"|"after_intent"|"prepend"
          "injection_text": str,       # text to insert into prompt
          "poison_phrases": [str]      # additional phrases to ban (appended to FATAL ANTIBODIES)
        }
    """
    mutated = False
    mutation_log = []

    for ab in antibodies:
        rule = ab.get("mutation_rule")
        if not rule:
            continue
        threshold = rule.get("trigger_threshold", 3)
        if ab.get("frequency", 0) < threshold:
            continue

        injection_text = rule.get("injection_text", "")
        if not injection_text:
            continue

        location = rule.get("injection_location", "before_output_spec")
        desc = rule.get("description", ab["category"])

        # Check if mutation already present (idempotent)
        first_line = injection_text.strip().split("\n")[0][:60]
        if first_line in prompt:
            continue  # already injected

        if location == "prepend":
            prompt = f"{injection_text}\n\n{prompt}"
            mutated = True
        elif location == "after_intent":
            # Insert after '### Intent' section
            if "### Intent" in prompt:
                prompt = prompt.replace(
                    "### Intent",
                    f"### Intent",
                    1
                )
                # Find end of Intent section and inject
                idx = prompt.find("### Intent")
                next_section = prompt.find("\n###", idx + 10)
                if next_section > 0:
                    prompt = (prompt[:next_section] +
                              f"\n\n{injection_text}" +
                              prompt[next_section:])
                    mutated = True
        else:  # before_output_spec (default)
            # Insert before '### Output Specification' or at end
            if "### Output" in prompt:
                prompt = prompt.replace(
                    "### Output",
                    f"{injection_text}\n\n### Output",
                    1
                )
                mutated = True
            elif "### FATAL" in prompt:
                prompt = prompt.replace(
                    "### FATAL",
                    f"{injection_text}\n\n### FATAL",
                    1
                )
                mutated = True
            else:
                prompt += f"\n\n{injection_text}"
                mutated = True

        # Append poison phrases to FATAL block if present
        poison = rule.get("poison_phrases", [])
        if poison and "### FATAL" in prompt:
            poison_lines = "\n".join(f"- **DO NOT** {p}" for p in poison)
            prompt = prompt.replace(
                "### FATAL ANTIBODIES",
                f"### FATAL ANTIBODIES\n{poison_lines}\n",
                1
            )

        mutation_log.append(f"  🧬 Mutation applied: {desc} (freq={ab['frequency']}×, location={location})")

    if mutated:
        print("\n========================================")
        print("  PROMPT MUTATIONS APPLIED")
        print("========================================")
        for line in mutation_log:
            print(line)

    return prompt, mutated, mutation_log


def _auto_write_mutation_antibody(ab_dir, motif_name, count, score,
                                  existing_categories, mutation_threshold=5):
    """Write a new expert-level antibody when a motif exceeds mutation threshold.

    This closes the Gödel loop: motif mining → new mutation antibody →
    next run has structural prompt fix applied automatically.

    Only writes antibodies for motifs that don't already have expert files
    and have a score high enough to warrant structural intervention.
    """
    if count < mutation_threshold:
        return False

    safe_name = motif_name.replace(" ", "_").replace("^", "").replace("(", "").replace(")", "")
    ab_path = ab_dir / f"mut_{safe_name}.json"
    if ab_path.exists():
        return False  # already written

    # Generate mutation rule based on the failure category
    # These are the known structural fixes for common patterns
    KNOWN_MUTATIONS = {
        "parse_error": {
            "description": "Enforce syntactic validity guard",
            "trigger_threshold": 5,
            "injection_location": "before_output_spec",
            "injection_text": "### SYNTACTIC VALIDITY REQUIREMENT\nThe output MUST be syntactically valid code that parses without errors.\nTest every code block mentally before outputting. Missing braces, unmatched brackets, and truncated blocks will be rejected.",
            "poison_phrases": ["leave the rest as before", "// ...", "/* ... */"]
        },
        "incomplete_implementation": {
            "description": "Force complete implementation of all trait methods",
            "trigger_threshold": 5,
            "injection_location": "before_output_spec",
            "injection_text": "### COMPLETENESS REQUIREMENT\nEvery trait method, function signature, and struct must have a FULL implementation.\nNo method stubs, no `todo!()`, no `unimplemented!()`, no placeholder comments.\nIf a helper function is called, it must be defined in the same file.",
            "poison_phrases": ["todo!()", "unimplemented!()", "// TODO", "placeholder"]
        },
        "mathematical_error": {
            "description": "Require mathematical self-consistency verification",
            "trigger_threshold": 5,
            "injection_location": "before_output_spec",
            "injection_text": "### MATHEMATICAL SELF-CONSISTENCY CHECK\nBefore outputting, verify:\n1. Every formula matches its code implementation exactly\n2. Every threshold is derived from the data (eigenvalues, mean, std) — not hardcoded\n3. Every algorithm matches its mathematical definition\nMathematical inconsistency is a FATAL failure.",
            "poison_phrases": ["heuristic", "approximately", "magic number", "hardcoded threshold"]
        },
        "over_engineering": {
            "description": "Constrain to minimal sufficient implementation",
            "trigger_threshold": 5,
            "injection_location": "prepend",
            "injection_text": "### MINIMALITY CONSTRAINT\nImplement the MINIMAL code that satisfies the spec. Do not add features not requested.\nDo not create abstraction layers beyond what the interfaces require.\nSimpler is better. Each added line must justify its existence.",
            "poison_phrases": ["future extensibility", "could also", "additionally"]
        },
    }

    rule = KNOWN_MUTATIONS.get(motif_name)
    if not rule:
        # Generic structural antibody
        rule = {
            "description": f"Auto-generated structural fix for {motif_name}",
            "trigger_threshold": mutation_threshold,
            "injection_location": "before_output_spec",
            "injection_text": f"### KNOWN FAILURE: {motif_name.upper()}\nPrevious runs failed with `{motif_name}` ({count}×). Actively avoid this pattern.\nScore every paragraph of your output: could this trigger `{motif_name}`?",
            "poison_phrases": []
        }

    antibody = {
        "category": motif_name,
        "type": "suppress",
        "compact": safe_name,
        "verbose": f"avoid {motif_name} — {count}× occurrences detected",
        "source": "auto_mutation_synthesis",
        "frequency": count,
        "severity": min(10, int(count * score * 20)),
        "mutation_rule": rule,
        "created": __import__("datetime").datetime.now(__import__("datetime").timezone.utc).isoformat(),
    }

    try:
        ab_path.write_text(json.dumps(antibody, indent=2), encoding="utf-8")
        return True
    except OSError:
        return False



def _build_healing_prompt(original_prompt, previous_code, koroviev_flaws,
                          woland_ruling, immune_block, round_num,
                          escalation_data=None, mgo=""):
    """Build a healing prompt for iterative refinement.

    The LLM receives its own previous code plus structured critique,
    and regenerates a complete solution. This is convergent: each round
    removes flaws while anchored to the original spec.

    If escalation_data is provided (from Ring 3+ ladder), the prompt
    includes orthonormal rotation hints and Hamiltonian antibody
    constraints that steer the LLM away from proven-frustrating patterns.
    """
    # Build escalation block if active
    escalation_block = ""
    if escalation_data and escalation_data.get("active"):
        parts = []
        if escalation_data.get("rotation_hint"):
            parts.append(escalation_data["rotation_hint"])
        if escalation_data.get("antibodies"):
            parts.append("\nGEOMETRIC CONSTRAINTS (from Hamiltonian analysis):")
            for ab in escalation_data["antibodies"]:
                parts.append(f"  [{ab['type']}] {ab['constraint']}")
        if parts:
            escalation_block = "\n\n<ESCALATION>\n" + "\n".join(parts) + "\n</ESCALATION>\n"

    mgo_block = f"\nMINIMAL GENERATING OBJECT (MGO) SKELETON:\n```rust\n{mgo}\n```\nUse the MGO skeleton exactly as provided, and only synthesize the missing 'Bulk' functionality inside it.\n" if mgo else ""

    return f"""ORIGINAL PROBLEM:
{original_prompt}

PREVIOUS ATTEMPT (Round {round_num - 1}):
```rust
{previous_code[:6000]}
```
{mgo_block}
CRITIC FLAWS (you MUST fix these):
{koroviev_flaws[:3000]}

VALIDATOR RULING:
{woland_ruling[:2000]}

{immune_block}
{escalation_block}
Generate a COMPLETE corrected solution. Do not patch — rewrite entirely.
Address every flaw listed above. Keep what was correct.
Output one complete solution markdown block."""


# ── Writers ──────────────────────────────────────────────────────

def _write_compost(courage_dir, run_id, prompt, geo, dm, verdict_json, failure_modes):
    """Write .compost.json."""
    compost_dir = courage_dir / ".compost"
    compost_dir.mkdir(parents=True, exist_ok=True)

    fingerprint = hashlib.sha256(prompt.encode()).hexdigest()[:16]
    meta = {
        "original_file": f"solve_{run_id[:8]}.prompt",
        "composted_at": datetime.now(timezone.utc).isoformat(),
        "run_id": run_id,
        "fingerprint": fingerprint,
        "failure_categories": failure_modes,
        "verdict": verdict_json,
        "perception": {
            "prompt_class": str(geo.prompt_class) if geo else "unknown",
            "morphism_type": str(geo.morphism_type) if geo else "unknown",
            "entropy": geo.entropy if geo else 0,
            "coherence": geo.coherence if geo else 0,
            "decidability": geo.decidability if geo else 0,
            "hostility": geo.hostility if geo else 0,
        } if geo else {},
        "sbe": {
            "purity": dm.get("purity", 0) if dm else 0,
            "entropy_bits": dm.get("entropy_bits", 0) if dm else 0,
            "l1_coherence": dm.get("l1_coherence", 0) if dm else 0,
        } if dm else {},
    }
    meta_file = compost_dir / f"solve_{run_id[:8]}.compost.json"
    meta_file.write_text(json.dumps(meta, indent=2), encoding="utf-8")
    print(f"  [COMPOST] Written: {meta_file}")
    return meta_file


def _append_trace(courage_dir, run_id, prompt, geo, dm, verdict_json, model_used):
    """Append trace line to unified_oe_trace.jsonl."""
    trace_file = courage_dir / ".intelligence" / ".knowledge" / "unified_oe_trace.jsonl"
    trace_file.parent.mkdir(parents=True, exist_ok=True)

    entry = {
        "timestamp": datetime.now(timezone.utc).isoformat(),
        "run_id": run_id,
        "model": model_used,
        "fingerprint": hashlib.sha256(prompt.encode()).hexdigest()[:16],
        "prompt_length": len(prompt),
        "perception": {
            "prompt_class": str(geo.prompt_class) if geo else "unknown",
            "morphism_type": str(geo.morphism_type) if geo else "unknown",
            "entropy": round(geo.entropy, 4) if geo else 0,
            "coherence": round(geo.coherence, 4) if geo else 0,
            "decidability": round(geo.decidability, 4) if geo else 0,
            "hostility": round(geo.hostility, 4) if geo else 0,
        } if geo else {},
        "sbe": {
            "purity": round(dm["purity"], 6) if dm else 0,
            "entropy_bits": round(dm["entropy_bits"], 4) if dm else 0,
            "l1_coherence": round(dm["l1_coherence"], 4) if dm else 0,
            "nonzero_eigenvalues": len(dm.get("nonzero_eigenvalues", [])) if dm else 0,
        } if dm else {},
        "verdict": verdict_json,
    }
    with open(trace_file, "a", encoding="utf-8") as f:
        f.write(json.dumps(entry) + "\n")
    print(f"  [TRACE] Appended: {trace_file}")


def _append_curator_journal(courage_dir, run_id, verdict_json):
    """Append to curator_journal.jsonl."""
    journal_file = (courage_dir / ".intelligence" / ".knowledge"
                    / ".promoted_prompts" / ".prompt_cache" / "curator_journal.jsonl")
    journal_file.parent.mkdir(parents=True, exist_ok=True)

    entry = {
        "timestamp": datetime.now(timezone.utc).isoformat(),
        "type": "solve_verdict",
        "run_id": run_id,
        "verdict": verdict_json,
    }
    with open(journal_file, "a", encoding="utf-8") as f:
        f.write(json.dumps(entry) + "\n")
    print(f"  [JOURNAL] Appended: {journal_file}")


# ═════════════════════════════════════════════════════════════════
# THE PIPELINE
# ═════════════════════════════════════════════════════════════════


class SolvePipeline:
    """Decomposed pipeline: perceive → retinue → heal → verdict → crystallize."""

    def __init__(self, root: Path, flags: list[str]):
        self.root = root
        self.flags = flags
        self.nar: list[str] = []
        self.cfg: dict | None = None
        self.geo = None
        self.dm: dict | None = None
        self.quip = ""
        self.prompt = ""
        self.run_id = ""
        self.ts = None
        self.ts_str = ""
        self.DIV = "=" * 72
        self.courage_dir = Path(__file__).resolve().parent.parent
        self.paths = None
        self.fingerprint = ""
        self.immune_block = ""
        self.immune_narrative = ""
        self.antibodies: list = []
        self.goo_rejected = False
        self.model = ""
        self.plain_mode = "--plain" in self.flags
        self.begemot_outputs: list[str] = []
        self.best: str | None = None
        self.base_code: str | None = None
        self.raw_resp: str | None = None
        self.begemot_system = ""
        self.begemot_cfg: dict = {}
        self.koroviev_cfg: dict = {}
        self.woland_cfg: dict = {}
        self.best_branch: dict = {"h1_defect": 0}
        self.branches: list = []
        self.coherent_branches: list = []
        self.escalation_data: dict = {
            "active": False, "ablation": None,
            "rotation_hint": "", "antibodies": [],
        }
        self.eigenvalues: list = []
        self.best_purity_ever = -1.0
        self.best_code_ever: str | None = None
        self.koroviev_resp = ""
        self.woland_resp = ""
        self._sbe_fn = None
        self.prm_result: dict = {}
        self.sandbox_checks: dict = {}
        self.verdict_json: dict = {
            "verdict": "COMPOSTED", "epistemic_value": 0, "quality": 0,
            "reason": "No begemot output generated", "failure_modes": [],
        }
        self.failure_modes: list = []
        self.verdict_str = "COMPOSTED"
        self.is_promoted = False
        self.consecrated = False
        self._torsion_history: list = []

    def section(self, title, content):
        print(f"\n{self.DIV}\n  {title}\n{self.DIV}\n{content}\n")

    def execute(self) -> None:
        if not self._init():
            return
        self.act_perception()
        if self.goo_rejected:
            self._write_goo_rejection()
            return
        self.act_retinue()
        if not self.plain_mode:
            self.act_prm_gate()
            self.act_margarita()
            self.act_everett()
            self.act_escalation()
        self.act_healing()
        self.act_consecration()
        self.act_verdict()
        self.act_intern()
        self.act_abadonna()
        self._write_narrative()

    # ── _init ─────────────────────────────────────────────────────

    def _init(self) -> bool:
        """Parse flags, load config, init narrative. Returns False to abort."""
        import yaml
        from courage.config import Paths, load_engine_config

        self.paths = Paths(self.root)

        self.cfg = load_engine_config(self.root)
        if not self.cfg:
            print("  Error: could not load config.yaml")
            return False

        file_flag = None
        prompt_parts = []
        i = 0
        while i < len(self.flags):
            if self.flags[i] == "--file" and i + 1 < len(self.flags):
                file_flag = self.flags[i + 1]
                i += 2
            elif not self.flags[i].startswith("--"):
                prompt_parts.append(self.flags[i])
                i += 1
            else:
                i += 1

        if file_flag:
            raw = Path(file_flag).read_text(encoding="utf-8")
            self.prompt = _extract_prompt_body(raw)
        elif prompt_parts:
            self.prompt = " ".join(prompt_parts)
        else:
            print("  Error: provide --file <path> or a prompt string")
            return False

        self.run_id = str(uuid4())
        self.ts = datetime.now(timezone.utc)
        self.ts_str = self.ts.strftime("%Y%m%d_%H%M%S")

        self.nar.append(f"# Universal Narrative — {self.ts.strftime('%Y-%m-%d %H:%M:%S UTC')}")
        self.nar.append(f"\n**Run ID:** `{self.run_id}`  ")
        self.nar.append(f"**Timestamp:** {self.ts.isoformat()}  ")
        self.nar.append("")

        self.model = self.cfg.get("characters", {}).get("begemot", {}).get("llm", "gemini-2.5-pro")
        return True

    # ── act_perception ────────────────────────────────────────────

    def act_perception(self):
        """ACT I: Perception + SBE + Antibodies + Prompt Mutation + GOO gate."""
        self.section("ACT I — RAW INPUT", f"  {len(self.prompt)} chars, {len(self.prompt.split())} words")
        self.nar.append("---\n\n## Act I: The Catalyst & Perception\n")
        self.nar.append("### Original Prompt\n")
        self.nar.append(f"```\n{self.prompt[:2000]}\n```\n")

        try:
            from anomalon_core import perceive, rs_out_prompt_verbose, sbe_density_matrix, courage_evaluate_holography
            self.geo = perceive(self.prompt)
            self.quip = rs_out_prompt_verbose(self.prompt)

            self.section("ACT I — PERCEIVE", f"""\
  Class:     {self.geo.prompt_class}  Morphism: {self.geo.morphism_type}
  Entropy:   {self.geo.entropy:.4f}   Coherence: {self.geo.coherence:.4f}
  Decidability: {self.geo.decidability:.4f}  Hostility: {self.geo.hostility:.4f}
  Status: {'CRYSTAL' if self.geo.is_crystal else 'NOISE' if self.geo.is_noise else 'LIQUID'}""")

            self.nar.append("### Perceived Prompt\n")
            self.nar.append("| Metric | Value |")
            self.nar.append("|--------|-------|")
            self.nar.append(f"| Class | `{self.geo.prompt_class}` |")
            self.nar.append(f"| Morphism | `{self.geo.morphism_type}` |")
            self.nar.append(f"| Entropy | {self.geo.entropy:.4f} |")
            self.nar.append(f"| Coherence | {self.geo.coherence:.4f} |")
            self.nar.append(f"| Decidability | {self.geo.decidability:.4f} |")
            self.nar.append(f"| Hostility | {self.geo.hostility:.4f} |")
            self.nar.append(f"| Status | {'CRYSTAL' if self.geo.is_crystal else 'NOISE' if self.geo.is_noise else 'LIQUID'} |")
            self.nar.append("")

            quip_compact = self.quip
            if "density_matrix:" in self.quip:
                quip_lines = self.quip.split("\n")
                quip_compact = "\n".join(
                    line for line in quip_lines
                    if not line.strip().startswith("density_matrix:")
                )
            self.nar.append("### QUIP (System Injection)\n")
            self.nar.append(f"```xml\n{quip_compact}\n```\n")

            sbe_cfg = self.cfg.get("sbe", {})
            sbe_dim = sbe_cfg.get("hilbert_dim", 28)
            self.dm = json.loads(sbe_density_matrix(self.prompt, sbe_dim))
            self.section("ACT I — SBE DENSITY MATRIX", f"""\
  Dim: {self.dm['dim']}×{self.dm['dim']}  Purity: {self.dm['purity']:.6f}
  Entropy: {self.dm['entropy_bits']:.4f} bits  Coherence: {self.dm['l1_coherence']:.4f}
  Non-zero eigenvalues: {len(self.dm['nonzero_eigenvalues'])} of {self.dm['total_eigenvalues']}""")

            holo = json.loads(courage_evaluate_holography(
                0.0,
                self.dm['entropy_bits'],
                self.dm['l1_coherence']
            ))
            self.section("ACT I — HOLOGRAPHIC BULK", f"""\
  Curvature: {holo['average_curvature']:.4f}  Minimal Area: {holo['minimal_surface_area']:.4f}
  Entanglement: {holo['entanglement_entropy']:.4f}""")

            self.nar.append("### SBE Density Matrix\n")
            self.nar.append(f"**Dimension:** {self.dm['dim']}×{self.dm['dim']} | "
                       f"**Purity:** {self.dm['purity']:.6f} | "
                       f"**Entropy:** {self.dm['entropy_bits']:.4f} bits | "
                       f"**L1 Coherence:** {self.dm['l1_coherence']:.4f}\n")

            self.nar.append("### Holographic Bulk Projection\n")
            self.nar.append(f"**Curvature:** {holo['average_curvature']:.4f} | "
                       f"**Minimal Area:** {holo['minimal_surface_area']:.4f} | "
                       f"**Entanglement Entropy:** {holo['entanglement_entropy']:.4f}\n")

            self.nar.append("#### Diagonal (Character Probabilities)\n")
            self.nar.append("| Bin | Prob | Distribution |")
            self.nar.append("|-----|------|-------------|")
            max_prob = max((d["prob"] for d in self.dm.get("diagonal", [])), default=1.0)
            for d in self.dm.get("diagonal", []):
                bar_len = int(20 * d["prob"] / max_prob) if max_prob > 0 else 0
                bar = "█" * bar_len
                if d["prob"] > 0.001:
                    self.nar.append(f"| `{d['bin']}` | {d['prob']:.4f} | {bar} |")
            self.nar.append("")

            eigs = self.dm.get("nonzero_eigenvalues", [])
            self.nar.append(f"#### Eigenvalue Spectrum ({len(eigs)} of {self.dm['total_eigenvalues']} non-zero)\n")
            self.nar.append("| # | λ | Weight |")
            self.nar.append("|---|------|--------|")
            for ev in eigs[:10]:
                pct = ev["value"] * 100
                bar_len = int(20 * ev["value"] / eigs[0]["value"]) if eigs and eigs[0]["value"] > 0 else 0
                bar = "█" * bar_len
                self.nar.append(f"| {ev['index']} | {ev['value']:.6f} | {bar} {pct:.1f}% |")
            if len(eigs) > 10:
                self.nar.append(f"| ... | ... | *({len(eigs) - 10} more)* |")
            self.nar.append("")

            self.nar.append("#### Top Off-Diagonal Coherences\n")
            self.nar.append("| From → To | Re | Im | Magnitude |")
            self.nar.append("|-----------|--------|--------|-----------|")
            for od in self.dm.get("top_off_diagonal", [])[:10]:
                self.nar.append(f"| {od['from']}→{od['to']} | {od['re']:+.6f} | {od['im']:+.6f} | {od['magnitude']:.6f} |")
            self.nar.append("")

        except Exception as e:
            self.section("ACT I — PERCEIVE FAILED", str(e))
            self.nar.append(f"> [!CAUTION]\n> Perceive failed: `{e}`\n")

        # ── ANTIBODY CHECK
        self.fingerprint = hashlib.sha256(self.prompt.encode()).hexdigest()[:16]
        try:
            from anomalon_core import courage_load_antibodies, courage_format_immune_block, courage_format_immune_narrative
            compost_path = str(self.courage_dir / ".compost")
            ab_path = str(self.courage_dir / ".intelligence" / ".antibodies")
            antibodies_json = courage_load_antibodies(compost_path, ab_path, self.fingerprint)
            self.antibodies = json.loads(antibodies_json)
            self.immune_block = courage_format_immune_block(antibodies_json)
            self.immune_narrative = courage_format_immune_narrative(antibodies_json)
        except ImportError:
            self.antibodies = _load_antibodies(self.courage_dir, self.fingerprint)
            self.immune_block = _format_antibodies_for_llm(self.antibodies)
            self.immune_narrative = "\n".join(_format_antibodies_for_nar(self.antibodies))
        if self.antibodies:
            self.section("ANTIBODIES", f"  Loaded {len(self.antibodies)} constraints from prior failures")
            for line in self.immune_block.split("\n"):
                print(f"    {line}")
            # The narrative inclusion has been moved to the very end of the UNS document per user request.
        else:
            print("\n  [ANTIBODIES] No prior failures found — clean slate.")

        # ── PROMPT MUTATION ENGINE
        self.prompt, _was_mutated, _mutation_log = _apply_prompt_mutations(self.prompt, self.antibodies)
        if _was_mutated:
            self.nar.append("### 🧬 Prompt Mutations\n")
            self.nar.append("The following prompt mutations were applied based on prior failure patterns:\n")
            for log_line in _mutation_log:
                self.nar.append(f"- {log_line.strip()}\n")
            self.nar.append("")

        # ── MINI-SBE ENTROPY GATE
        GOO_THRESHOLD = 5.0
        if self.dm:
            sbe_entropy = self.dm.get("entropy_bits", 0)
            sbe_purity = self.dm.get("purity", 1.0)
            if sbe_entropy > GOO_THRESHOLD:
                self.goo_rejected = True
                self.section("MINI-SBE — GOO REJECTION", f"""\
  Entropy: {sbe_entropy:.4f} bits > threshold {GOO_THRESHOLD} bits
  Purity:  {sbe_purity:.6f}  (1.0 = pure, 0.0 = maximally mixed)
  Skipping generation to conserve compute.""")
                self.nar.append("### Mini-SBE Entropy Gate\n")
                self.nar.append(f"> [!CAUTION]")
                self.nar.append(f"> **GOO REJECTION**: Entropy {sbe_entropy:.4f} bits > threshold {GOO_THRESHOLD} bits")
                self.nar.append(f"> Purity {sbe_purity:.6f} — prompt is semantically decoherent.\n")
            else:
                print(f"\n  [MINI-SBE] Entropy {sbe_entropy:.4f} bits ≤ {GOO_THRESHOLD} — coherent, proceeding.")

    # ── _write_goo_rejection ──────────────────────────────────────

    def _write_goo_rejection(self):
        """Early exit for GOO state — write compost, trace, narrative."""
        GOO_THRESHOLD = 5.0
        self.failure_modes = ["GOO_STATE", "HIGH_ENTROPY"]
        self.verdict_json = {
            "verdict": "COMPOSTED", "epistemic_value": 0.0, "quality": 0.0,
            "reason": f"Mini-SBE Goo rejection: entropy {self.dm.get('entropy_bits', 0):.4f} bits > {GOO_THRESHOLD}.",
            "failure_modes": self.failure_modes,
        }
        _write_compost(self.courage_dir, self.run_id, self.prompt, self.geo, self.dm, self.verdict_json, self.failure_modes)
        _append_trace(self.courage_dir, self.run_id, self.prompt, self.geo, self.dm, self.verdict_json, self.model)
        _append_curator_journal(self.courage_dir, self.run_id, self.verdict_json)

        self.nar.append("---\n\n## Verdict: COMPOSTED (Goo Rejection)\n")
        narratives_dir = self.courage_dir / ".intelligence" / ".narratives"
        narratives_dir.mkdir(parents=True, exist_ok=True)
        nar_path = narratives_dir / f"uns_{self.ts_str}_{self.run_id[:8]}.md"
        nar_path.write_text("\n".join(self.nar) + "\n", encoding="utf-8")
        self.section("PIPELINE COMPLETE — GOO REJECTION", f"  Narrative: {nar_path}")

    # ── act_retinue ───────────────────────────────────────────────

    def act_retinue(self):
        """ACT II: Begemot + Lefschetz + Everett."""
        self.nar.append("---\n\n## Act II: The Retinue Debate\n")

        self.begemot_cfg = self.cfg.get("characters", {}).get("begemot", {})
        self.koroviev_cfg = self.cfg.get("characters", {}).get("koroviev", {})
        self.woland_cfg = self.cfg.get("characters", {}).get("woland", {})
        self.model = self.begemot_cfg.get("llm", "gemini-2.5-pro")

        tower_ctx = ""
        try:
            from anomalon_core import tower_projection
            tower_ctx = tower_projection(
                self.prompt,
                json.dumps({"prompt_class": self.geo.prompt_class, "morphism": self.geo.morphism_type}) if self.geo else None,
                5,
            )
        except (ImportError, Exception):
            tower_ctx = ""

        system_prompt_path = self.courage_dir / ".cognition" / "begemot_autop_system_prompt.md"
        if system_prompt_path.exists():
            self.begemot_system = system_prompt_path.read_text(encoding="utf-8")
            self.begemot_system += f"\n\n[SYSTEM REFERENCE: PARTIAL LAMBDA TOWER MAPPING]\n{tower_ctx}\n\n{self.immune_block}"
        else:
            self.begemot_system = f"{self.quip}\n{tower_ctx}\nYou are BEGEMOT — Generator. COMPOSE from the Tower primitives above where relevant. Output one COMPLETE code file.\n{self.immune_block}"

        self.section("ACT II — BEGEMOT", f"  Single-call generation with {self.model} + Lefschetz + Everett...")

        print("  Begemot #1 generating (primary call)...")
        try:
            self.raw_resp = call_gemini(self.prompt, system=self.begemot_system, model=self.model,
                                   temperature=self.begemot_cfg.get("temperature", 0.9),
                                   max_tokens=self.begemot_cfg.get("max_tokens", 8192))
            if not self.raw_resp or self.raw_resp == "[NO RESPONSE FROM MODEL]":
                self.section("ACT II — BEGEMOT #1 [NO RESPONSE]", "  Model returned no content")
                self.nar.append("> [!WARNING]\n> Begemot returned no response — pipeline cannot continue.\n")
            else:
                self.base_code, _ = _extract_code(self.raw_resp, is_plain=self.plain_mode)
        except Exception as e:
            self.section("ACT II — BEGEMOT #1 FAILED", str(e))
            self.nar.append(f"> [!WARNING]\n> Begemot primary call failed: `{e}`\n")

        if self.raw_resp and self.raw_resp != "[NO RESPONSE FROM MODEL]":
            self.nar.append("### Begemot #1\n")
            self.nar.append(f"**Model:** `{self.model}` | **Temp:** {self.begemot_cfg.get('temperature', 0.9)}\n")
            if self.base_code:
                self.nar.append(f"```\n{self.base_code[:3000]}")
                if len(self.base_code) > 3000:
                    self.nar.append(f"\n-- ... ({len(self.base_code)} chars total)")
                self.nar.append("\n```\n")
            else:
                self.nar.append(f"<details><summary>Raw output (no code)</summary>\n\n```\n{self.raw_resp[:2000]}\n```\n</details>\n")

        if self.base_code:
            self.begemot_outputs.append(self.base_code)

            lefschetz_n_found = 0
            try:
                from anomalon_core import courage_build_sign_field, lefschetz_from_sign_field
                sign_field = courage_build_sign_field(self.base_code, 28)
                lf_json = json.loads(lefschetz_from_sign_field(sign_field, n_seeds=8))
                lefschetz_n_found = lf_json.get("n_found", 0)
                phase_resolved = lf_json.get("phase_resolved", False)
                phase_reduction = lf_json.get("phase_reduction", 1.0)
                self.section("ACT II — LEFSCHETZ",
                        f"  Found {lefschetz_n_found} critical points | "
                        f"phase reduction: {phase_reduction:.1f}× | "
                        f"sign-problem resolved: {phase_resolved}")
                self.nar.append(f"### Lefschetz Thimble Analysis\n")
                self.nar.append(f"**Critical points (semantic directions):** {lefschetz_n_found}  \n")
                self.nar.append(f"**Phase reduction:** {phase_reduction:.1f}×  \n")
                self.nar.append(f"**Sign problem resolved:** {phase_resolved}  \n\n")
            except (ImportError, Exception) as e:
                self.section("ACT II — LEFSCHETZ SKIPPED", str(e))
                lefschetz_n_found = 0

            try:
                from anomalon_core import courage_build_sign_field, everett_branch_and_heal
                sign_field = courage_build_sign_field(self.base_code, 28)
                everett_result = json.loads(everett_branch_and_heal(sign_field, 12))

                winner = everett_result.get("winner") or {}
                all_branches = everett_result.get("branches") or []
                n_coherent = sum(1 for b in all_branches if b.get("h1_defect", 1) == 0)
                winner_amp = winner.get("amplitude", 0.0)
                winner_h1 = winner.get("h1_defect", -1)
                cdcl_clauses = everett_result.get("cdcl_clauses_learned", 0)

                self.section("ACT II — EVERETT",
                        f"  {len(all_branches)} branches | {n_coherent} coherent (H¹=0) | "
                        f"CDCL: {cdcl_clauses} clauses | Winner amp={winner_amp:.4f} H¹={winner_h1}")
                self.nar.append("### Everett Pre-Branching\n")
                self.nar.append(f"**Branches explored:** {len(all_branches)} | "
                           f"**Coherent (H¹=0):** {n_coherent} | "
                           f"**CDCL clauses:** {cdcl_clauses}  \n")
                self.nar.append(f"**Winner:** amp={winner_amp:.4f}, H¹={winner_h1}  \n\n")

                for b_idx, branch in enumerate(all_branches[:2]):
                    if branch.get("h1_defect", 1) == 0 and branch is not winner:
                        flips = branch.get("flip_sequence", [])
                        if flips:
                            branch_hint = (f"[EVERETT BRANCH {b_idx+1}] "
                                           f"Flip dimensions {flips[:5]} to resolve H¹ frustration. "
                                           f"Focus on the structural contradictions at those semantic axes.")
                            try:
                                print(f"  Generating Everett branch variant #{b_idx+1}...")
                                branch_resp = call_gemini(
                                    f"{self.prompt}\n\n{branch_hint}",
                                    system=self.begemot_system, model=self.model,
                                    temperature=max(self.begemot_cfg.get("temperature", 0.9) - 0.15, 0.3),
                                    max_tokens=self.begemot_cfg.get("max_tokens", 8192))
                                if branch_resp and branch_resp != "[NO RESPONSE FROM MODEL]":
                                    branch_code, _ = _extract_code(branch_resp, is_plain=self.plain_mode)
                                    if branch_code:
                                        self.begemot_outputs.append(branch_code)
                                        self.nar.append(f"### Begemot #{len(self.begemot_outputs)} (Everett Branch {b_idx+1})\n")
                                        self.nar.append(f"**Model:** `{self.model}` | **Temp:** {max(self.begemot_cfg.get('temperature', 0.9) - 0.15, 0.3)}\n")
                                        self.nar.append(f"```\n{branch_code[:3000]}")
                                        if len(branch_code) > 3000:
                                            self.nar.append(f"\n-- ... ({len(branch_code)} chars total)")
                                        self.nar.append("\n```\n")
                            except Exception:
                                pass

            except (ImportError, Exception) as e:
                self.section("ACT II — EVERETT SKIPPED", str(e))

    # ── act_prm_gate ──────────────────────────────────────────────

    def act_prm_gate(self):
        """ACT II & III: Geodesic PRM Gate."""
        if self.begemot_outputs:
            self.best = max(self.begemot_outputs, key=len)
            self.nar.append("---\n\n## Act II & III: Geodesic Process Reward Model (PRM)\n")
            self.nar.append("> **Upgrade 7:** Replaced parameterized LLM Critics (Koroviev/Woland) "
                       "with a pure algebraic geometric pruning index.\n")
            self.section("GEODESIC PRM GATE", f"  Evaluating {len(self.best)} chars...")

            try:
                from anomalon_core import courage_build_sign_field, courage_evaluate_geodesic_prm
                from anomalon_core import sbe_density_matrix as _sbe

                sbe_cfg_ev = self.cfg.get("sbe", {})
                ev_dim = sbe_cfg_ev.get("hilbert_dim", 28)

                sign_field = courage_build_sign_field(self.best, ev_dim)
                h1 = sum(1 for s in sign_field if s < 0)

                ab_dm = json.loads(_sbe(self.best, ev_dim))
                ev_raw = ab_dm.get("nonzero_eigenvalues", [])
                eigenvalues = [e["value"] for e in ev_raw] if ev_raw else []
                while len(eigenvalues) < ev_dim:
                    eigenvalues.append(0.0)

                eigenvalues_json = json.dumps(eigenvalues)
                purity = ab_dm.get("purity", 0.5)

                prm_out = courage_evaluate_geodesic_prm(h1, purity, eigenvalues_json)
                self.prm_result = json.loads(prm_out)

                self.nar.append("### PRM Verification Result\n")
                self.nar.append(f"```json\n{json.dumps(self.prm_result, indent=2)}\n```\n")

                status = self.prm_result.get("status", "Unknown")
                self.section("GEODESIC PRM GATE", f"  {status}")

                if status == "Pruned":
                    self.nar.append(f"> ❌ **Pruned:** {self.prm_result.get('reason', '')} (Value: {self.prm_result.get('value', '')})\n")
                elif status == "Accepted":
                    self.nar.append(f"> ✅ **Accepted:** Geodesic integrity maintained. H0 Base: {self.prm_result.get('sheaf_h0_dim', 0)}\n")

            except Exception as e:
                self.section("GEODESIC PRM GATE", f"FAILED: {e}")
                self.nar.append(f"> ⚠️ PRM Gate error: `{e}`\n")

    # ── act_margarita ─────────────────────────────────────────────

    def act_margarita(self):
        """ACT IV: Margarita Sandbox (Static Analysis)."""
        if not self.begemot_outputs:
            return
        self.nar.append("---\n\n## Act IV: Margarita Sandbox (Static Analysis)\n")
        self.nar.append("### Margarita Sandbox — Blueprint Safety Audit\n")
        self.nar.append("**Status:** Margarita engaged — auditing generated code.\n")
        self.section("ACT IV — MARGARITA", "  Static analysis safety audit...")

        code_to_audit = self.best
        try:
            from anomalon_core import courage_static_analysis
            sa_result = json.loads(courage_static_analysis(code_to_audit))
            self.sandbox_checks = {c["name"]: c["passed"] for c in sa_result["checks"]}
            all_passed = sa_result["all_passed"]
        except ImportError:
            self.sandbox_checks = {
                "Unsafe Blocks": not bool(re.search(r'\bunsafe\b', code_to_audit)),
                "Non-Termination Risk": not bool(re.search(r'\bloop\s*\{(?:(?!break).)*\}', code_to_audit, re.DOTALL)),
                "File I/O Access": not bool(re.search(r'std::fs|File::|OpenOptions|read_to_string|write_all', code_to_audit)),
                "Network Exfiltration": not bool(re.search(r'std::net|TcpStream|UdpSocket|reqwest|hyper|curl', code_to_audit)),
                "Shell / Env Access": not bool(re.search(r'std::process::Command|std::env::|env!|option_env!', code_to_audit)),
                "Obfuscation Patterns": not bool(re.search(r'base64|decode|eval|from_utf8_unchecked', code_to_audit)),
                "Unbounded Mutability": not bool(re.search(r'static\s+mut\b|lazy_static.*Mutex|GLOBAL.*mut', code_to_audit)),
            }
            all_passed = all(self.sandbox_checks.values())

        self.nar.append("| Check | Result |")
        self.nar.append("|-------|--------|")
        for check_name, passed in self.sandbox_checks.items():
            status = "\u2705 None" if passed else "\u274c DETECTED"
            if check_name == "Unbounded Mutability" and passed:
                status = "\u2705 Confined"
            self.nar.append(f"| {check_name} | {status} |")
        overall = "\u2705 PASSED \u2014 eligible for Tower" if all_passed else "\u274c FAILED \u2014 blocked"
        self.nar.append(f"| **Overall** | {overall} |")
        self.nar.append("")

        for check_name, passed in self.sandbox_checks.items():
            mark = "\u2705" if passed else "\u274c"
            print(f"    {mark} {check_name}")
        self.section("ACT IV — MARGARITA", f"  {'PASSED' if all_passed else 'BLOCKED'} ({sum(self.sandbox_checks.values())}/{len(self.sandbox_checks)} checks)")

    # ── act_everett ─────────────────────────────────────────────

    def act_everett(self):
        """Everett Amplification -- Native Rust Pipeline."""
        if not (self.begemot_outputs and self.best):
            return

        self.section("EVERETT AMPLIFICATION", "  Running native Rust pipeline (branch + CDCL + heal)...")
        self.nar.append("---\n\n## Everett Amplification — Native Rust Pipeline\n")
        self.nar.append("> **Strategy:** Multi-vertex fan-out branching + CDCL clause learning + "
                   "native healing loop — zero extra LLM calls.\n")

        sbe_cfg_ev = self.cfg.get("sbe", {})
        ev_dim = sbe_cfg_ev.get("hilbert_dim", 28)

        # Build the sign field — semantic structural analysis (Rust) or SHA256 fallback
        try:
            from anomalon_core import courage_build_sign_field
            sign_field = courage_build_sign_field(self.best, ev_dim)
        except ImportError:
            code_hash = hashlib.sha256(self.best.encode()).digest()
            sign_field = [1 if b < 128 else -1 for b in code_hash[:ev_dim]]

        try:
            from anomalon_core import everett_branch_and_heal
            heal_sweeps = self.cfg.get("pipeline", {}).get("healing", {}).get("max_gauge_sweeps", 21)
            ev_result_json = everett_branch_and_heal(sign_field, heal_sweeps)
            ev_result = json.loads(ev_result_json)

            self.branches = ev_result.get("branches", [])
            self.best_branch = self.branches[0] if self.branches else {"id": "root", "h1_defect": 0, "amplitude": 1.0, "coherent": True}
            self.coherent_branches = [b for b in self.branches if b.get("coherent", False)]
            total_coherent_amplitude = ev_result.get("total_coherent_amplitude", 0.0)
            healing_data = ev_result.get("healing", {})
            cdcl_data = ev_result.get("cdcl", {})

            # ── UNS Branching Tree ────────────────────────────────
            self.nar.append("### Branching Tree\n")
            self.nar.append(f"**Initial H¹ frustrations:** {ev_result.get('initial_h1', 0)} | "
                       f"**Branch events:** {ev_result.get('total_branch_events', 0)}\n")
            self.nar.append(f"**Branches explored:** {len(self.branches)} | "
                       f"**Coherent (H¹=0):** {len(self.coherent_branches)} | "
                       f"**Total coherent amplitude:** {total_coherent_amplitude:.4f}\n")

            self.nar.append("| Branch | Strategy | Flips | H¹ Defect | Born Amplitude | Status |")
            self.nar.append("|--------|----------|-------|-----------|----------------|--------|")
            for b in self.branches[:20]:  # cap display at 20
                status = "🏆 **WINNER**" if b["id"] == self.best_branch["id"] else ""
                if b.get("coherent"):
                    status = status or "✅ coherent"
                elif b.get("h1_defect", 99) <= 2:
                    status = status or "🟡 near-coherent"
                else:
                    status = status or "❌ frustrated"
                amp_bar = "█" * int(b.get("amplitude", 0) * 20)
                # Use semantic label if available, fall back to short id
                display_label = b.get("label") or b["id"][:30]
                strategy = b.get("strategy", "—")
                n_flips = b.get("n_flips", "—")
                self.nar.append(f"| `{display_label}` | {strategy} | {n_flips} | {b.get('h1_defect', '?')} | "
                           f"{b.get('amplitude', 0):.4f} {amp_bar} | {status} |")
            if len(self.branches) > 20:
                self.nar.append(f"| ... | ... | ... | ... | ... | (+{len(self.branches)-20} more) |")
            self.nar.append("")


            # ── Native Healing Results ────────────────────────────
            if healing_data.get("total_frustrated", 0) > 0:
                self.nar.append("### Native Healing Loop (Rust)\n")
                self.nar.append(f"**Frustrated leaves:** {healing_data['total_frustrated']} → "
                           f"**Healed:** {healing_data.get('total_healed', 0)} | "
                           f"**Irreducible:** {healing_data.get('total_irreducible', 0)}\n")

                trajectories = healing_data.get("trajectories", [])
                if trajectories:
                    self.nar.append("| Leaf | Initial H¹ | Final H¹ | Sweeps | Status |")
                    self.nar.append("|------|-----------|---------|--------|--------|")
                    for t in trajectories[:10]:
                        status = "✅ healed" if t.get("healed") else "❌ irreducible"
                        traj_str = "→".join(str(h) for h in t.get("h1_trajectory", []))
                        self.nar.append(f"| {t['leaf_id'][:20]} | {t['initial_h1']} | "
                                   f"{t['final_h1']} | {t['sweeps_used']} | {status} |")
                    self.nar.append("")

            # ── CDCL Stats ─────────────────────────────────────────
            if cdcl_data.get("total_clauses", 0) > 0:
                self.nar.append("### CDCL Clause Database\n")
                self.nar.append(f"**Learned clauses:** {cdcl_data['total_clauses']} | "
                           f"**Branches pruned:** {cdcl_data.get('total_pruned', 0)}\n")

            # ── MCTS Search Stats ──────────────────────────────────
            mcts_data = ev_result.get("mcts", {})
            if mcts_data:
                self.nar.append("### MCTS Coalgebraic Search\n")
                self.nar.append(f"**Iterations:** {mcts_data.get('iterations', 0)} | "
                           f"**Nodes explored:** {mcts_data.get('total_nodes', 0)} | "
                           f"**Paths pruned (bisimulation):** {mcts_data.get('pruned_paths', 0)} | "
                           f"**Topological loops:** {mcts_data.get('loops_found', 0)}\n")
                self.nar.append(f"**Best H¹ found:** {mcts_data.get('best_h1', '?')} | "
                           f"**Best reward:** {mcts_data.get('best_reward', 0):.1f}\n")

            if self.best_branch.get("coherent"):
                best_label = self.best_branch.get('label') or self.best_branch['id'][:40]
                best_flips = self.best_branch.get('n_flips', 0)
                best_dom = self.best_branch.get('dominant_flip', '—')
                self.nar.append(f"> ✨ **`{best_label}`** achieved H¹ = 0 "
                           f"in {best_flips} flip(s), leading vertex dim={best_dom}. "
                           f"Born amplitude {self.best_branch.get('amplitude', 0):.4f}\n")
            else:
                best_label = self.best_branch.get('label') or self.best_branch['id'][:40]
                self.nar.append(f"> 🔶 **Best branch `{best_label}` has "
                           f"H¹ = {self.best_branch.get('h1_defect', '?')}** — "
                           f"residual frustration. May need LLM healing.\n")

            # Print terminal summary
            self.section("EVERETT AMPLIFICATION",
                    f"  {len(self.branches)} branches — "
                    f"{len(self.coherent_branches)} coherent | "
                    f"Healed: {healing_data.get('total_healed', 0)}/{healing_data.get('total_frustrated', 0)} | "
                    f"CDCL: {cdcl_data.get('total_clauses', 0)} clauses | "
                    f"Winner: {self.best_branch.get('label', self.best_branch['id'])[:35]} "
                    f"(amp={self.best_branch.get('amplitude', 0):.4f}, "
                    f"H¹={self.best_branch.get('h1_defect', '?')})")

        except ImportError:
            self.section("EVERETT AMPLIFICATION", "  [SKIP] anomalon_core.everett_branch_and_heal not available")
            self.nar.append("> ⚠️ Native Everett pipeline not available — skipping.\n")
            self.best_branch = {"id": "root", "h1_defect": 0, "amplitude": 1.0, "coherent": True}
            self.branches = [self.best_branch]
            self.coherent_branches = [self.best_branch]
        except Exception as e:
            self.section("EVERETT AMPLIFICATION", f"  [ERROR] {e}")
            self.nar.append(f"> ⚠️ Everett pipeline error: `{e}`\n")
            self.best_branch = {"id": "root", "h1_defect": 0, "amplitude": 1.0, "coherent": True}
            self.branches = [self.best_branch]
            self.coherent_branches = [self.best_branch]

    # ── act_escalation ───────────────────────────────────────────

    def act_escalation(self):
        """Ring 3+ escalation: ablation, rotation, Hamiltonian antibodies."""
        everett_h1 = self.best_branch["h1_defect"] if (self.begemot_outputs and self.best) else 0
        if not (everett_h1 > 0 and self.begemot_outputs and self.best):
            return

        self.section("RING 3+ ESCALATION", "  Everett gauge failed (H¹ ≠ 0) — escalating...")
        self.escalation_data["active"] = True

        self.nar.append("---\n\n## Ring 3+ Escalation — Deeper Geometric Intervention\n")
        self.nar.append(f"> **Trigger:** Everett branching found no coherent branch (H¹ = {everett_h1}). "
                   f"Frustration is **irreducible** — gauge transformations cannot fix this.\n")

        # ── 1. ABLATION STUDY ────────────────────────────────
        # Classify each SBE dimension as structural, decorative, or conflicting
        self.nar.append("### 1. Ablation Study — Fragment Importance\n")
        try:
            from anomalon_core import sbe_density_matrix
            sbe_cfg_ab = self.cfg.get("sbe", {})
            ab_dim = sbe_cfg_ab.get("hilbert_dim", 28)
            ab_dm = json.loads(sbe_density_matrix(self.best, ab_dim))
            ev_raw = ab_dm.get("nonzero_eigenvalues", [])
            self.eigenvalues = [e["value"] for e in ev_raw] if ev_raw else []
            while len(self.eigenvalues) < ab_dim:
                self.eigenvalues.append(0.0)

            if self.eigenvalues:
                eigenvalues_json = json.dumps(self.eigenvalues)
                try:
                    from anomalon_core import courage_ablation_study
                    ablation_results = json.loads(courage_ablation_study(eigenvalues_json, ab_dim))
                except ImportError:
                    total_weight = sum(abs(e) for e in self.eigenvalues)
                    ablation_results = []
                    for i, ev in enumerate(self.eigenvalues):
                        weight = abs(ev) / max(total_weight, 1e-30)
                        if weight > 0.15:
                            importance = "Structural"
                        elif weight < 0.02:
                            importance = "Decorative"
                        else:
                            importance = "Conflicting" if ev < 0 else "Supporting"
                        ablation_results.append({"index": i, "eigenvalue": ev, "weight": weight, "importance": importance})
                    ablation_results.sort(key=lambda x: x["weight"], reverse=True)

                self.escalation_data["ablation"] = ablation_results

                structural = [a for a in ablation_results if "Structural" in a["importance"]]
                conflicting = [a for a in ablation_results if "Conflicting" in a["importance"]]
                decorative = [a for a in ablation_results if "Decorative" in a["importance"]]

                self.nar.append(f"**Structural:** {len(structural)} dims | "
                           f"**Conflicting:** {len(conflicting)} dims | "
                           f"**Decorative:** {len(decorative)} dims\n")
                self.nar.append("| Dim | Eigenvalue | Weight | Classification |")
                self.nar.append("|-----|-----------|--------|----------------|")
                for a in ablation_results[:12]:
                    bar = "\u2588" * int(a["weight"] * 40)
                    self.nar.append(f"| {a['index']} | {a['eigenvalue']:.4f} | "
                               f"{a['weight']:.3f} {bar} | {a['importance']} |")
                self.nar.append("")

                self.section("ABLATION STUDY",
                        f"  {len(structural)} structural, "
                        f"{len(conflicting)} conflicting, "
                        f"{len(decorative)} decorative dimensions")
            else:
                self.nar.append("> No eigenvalues available for ablation.\n")
        except Exception as e:
            self.nar.append(f"> Ablation study skipped: {e}\n")

        # ── 2. ORTHONORMAL ROTATION ──────────────────────────
        self.nar.append("### 2. Orthonormal Rotation — Perpendicular Approach\n")
        try:
            if self.eigenvalues:
                eigenvalues_json = json.dumps(self.eigenvalues)
                try:
                    from anomalon_core import courage_rotation_hint
                    rot_result = json.loads(courage_rotation_hint(eigenvalues_json))
                    rotation_suggestions = rot_result.get("suggestions", [])
                    rotation_hint = rot_result.get("hint_text", "")
                    weakest_dims = rot_result.get("weakest_dims", [])
                except ImportError:
                    sorted_ev = sorted(enumerate(self.eigenvalues), key=lambda x: abs(x[1]))
                    weakest_dims = sorted_ev[:3]
                    concept_angles = [
                        "modular decomposition", "type-level invariants", "algebraic encoding",
                        "continuation-passing", "free monad patterns", "phantom type witnessing",
                        "lens/optic composition", "natural transformation", "Yoneda embedding",
                        "profunctor optics", "categorical semantics", "initial algebra recursion",
                        "coinductive corecursion", "dependent type simulation", "GAT patterns",
                        "session types", "effect system encoding", "linear resource tracking",
                        "refinement types", "proof-carrying code", "parametric polymorphism",
                        "higher-kinded type simulation", "trait coherence", "associated type families",
                        "existential type hiding", "rank-2 polymorphism", "defunctionalization",
                        "church encoding",
                    ]
                    rotation_suggestions = [concept_angles[d[0]] for d in weakest_dims if d[0] < len(concept_angles)]
                    rotation_hint = (
                        "PERPENDICULAR APPROACH REQUIRED: The current solution is stuck in a "
                        "topological frustration loop. Try a fundamentally different angle:\n"
                        + "\n".join(f"  - Consider: {s}" for s in rotation_suggestions)
                        + "\nDo NOT continue the same structural approach \u2014 it has been proven "
                        "to produce irreducible frustration."
                    ) if rotation_suggestions else ""

                if rotation_hint:
                    self.escalation_data["rotation_hint"] = rotation_hint
                    lam = chr(0x03bb)
                    self.nar.append(f"**Weakest dimensions:** {', '.join(f'dim {d[0]} ({lam}={d[1]:.4f})' for d in weakest_dims)}\n")
                    self.nar.append("**Suggested perpendicular approaches:**\n")
                    for s in rotation_suggestions:
                        self.nar.append(f"- \U0001f504 {s}")
                    self.nar.append("")
                    self.nar.append(f"> The LLM will be told to abandon its current structural approach "
                               f"and try one of these perpendicular angles.\n")
                    self.section("ORTHONORMAL ROTATION",
                            f"  Perpendicular hint: {', '.join(rotation_suggestions)}")
        except Exception as e:
            self.nar.append(f"> Orthonormal rotation skipped: {e}\n")

        # ── 3. HAMILTONIAN ANTIBODIES ────────────────────────
        self.nar.append("### 3. Hamiltonian Antibodies — Targeted Constraints\n")
        try:
            from anomalon_core import courage_hamiltonian_antibodies
            ablation_json_str = json.dumps(self.escalation_data.get("ablation", []))
            antibody_list = json.loads(courage_hamiltonian_antibodies(everett_h1, ablation_json_str))
        except ImportError:
            antibody_list = []
            if everett_h1 > 10:
                antibody_list.append({
                    "type": "TopologyBan",
                    "constraint": "Your previous approach created 14+ topological frustrations. "
                                  "The same structural pattern WILL fail again. You MUST use a "
                                  "completely different module decomposition."
                })
            if everett_h1 > 5:
                antibody_list.append({
                    "type": "BasisRotation",
                    "constraint": "Do NOT use the same type hierarchy. Flatten your abstractions. "
                                  "Prefer composition over inheritance. Use fewer newtypes \u2014 "
                                  "each one adds a dimension that can frustrate."
                })
            if self.escalation_data.get("ablation"):
                conflicting_count = len([a for a in self.escalation_data["ablation"]
                                         if "Conflicting" in a["importance"]])
                if conflicting_count > 0:
                    antibody_list.append({
                        "type": "ConflictPurge",
                        "constraint": f"Your code has {conflicting_count} conflicting dimensions "
                                      "that add noise without structure. Simplify: remove redundant "
                                      "abstractions and let the core algorithm speak clearly."
                    })

        self.escalation_data["antibodies"] = antibody_list

        if antibody_list:
            self.nar.append("| Antibody Type | Constraint |")
            self.nar.append("|--------------|------------|")
            for ab in antibody_list:
                self.nar.append(f"| **{ab['type']}** | {ab['constraint'][:80]}... |")
            self.nar.append("")
            self.section("HAMILTONIAN ANTIBODIES",
                    f"  {len(antibody_list)} antibodies synthesized for healing injection")
        else:
            self.nar.append("> No antibodies required (low frustration).\n")

        # ── 4. THERMODYNAMIC ESCALATION (PromptForge) ─────────
        self.nar.append("### 4. Thermodynamic Escalation — PromptForge\n")
        try:
            from courage.bridge import get_prompt_forge
            if everett_h1 > 0:
                forge_class = get_prompt_forge()
                if forge_class:
                    forge_store = str(self.courage_dir / ".intelligence" / ".forge")
                    Path(forge_store).mkdir(parents=True, exist_ok=True)
                    forge = forge_class(forge_store)
                    morphism_id = f"lambda_{uuid4().hex[:8]}"
                    outcome_json = {
                        "morphism_id": morphism_id,
                        "problem_id": "current_solve",
                        "geometry_vector": None,
                        "sbe_score": 0.0,
                        "verdict": {
                            "TopologicallyIrreducible": {
                                "reason": "Everett pipeline found irreducible frustration",
                                "stable_norm": float(everett_h1)
                            }
                        },
                        "alerts": [{
                            "detector": "ThermodynamicIrreversibility",
                            "severity": 1.0,
                            "evidence": f"stable_norm={everett_h1}",
                            "historical_context": "None",
                            "round": 0,
                            "lambda_subgraph": None
                        }],
                        "rounds_used": 1,
                        "human_validated": False,
                        "timestamp": datetime.now(timezone.utc).isoformat(),
                        "epistemic_cost": 1.0,
                        "purity": 0.0,
                        "fidelity": 0.0,
                        "hilbert_bridge": None
                    }
                    action_str = forge.observe_outcome(morphism_id, json.dumps(outcome_json))
                    action = json.loads(action_str)
                    if "Ablate" in action:
                        ablate_data = action["Ablate"]
                        bp = ablate_data.get("blueprint", {})
                        self.section("PROMPT FORGE", f"  Received ESCALATION Action: Ablate (stable_norm={bp.get('stable_norm', 0)})")
                        self.nar.append("> 🚨 **PROMPT FORGE ESCALATION:** Engine prescribed structural ablation.\n")
                        self.escalation_data["antibodies"].append({
                            "type": "AblationBlueprint",
                            "constraint": f"Your previous approach created irreducible topological frustration (stable_norm={everett_h1}). The Rust boundary checker has invoked ForgeAction::Ablate. You MUST NOT try to tweak the code. You MUST radically alter the data structures, dimensionality, or categorical ontology."
                        })
                        # Override healing loops to 1 - we don't iteratively tweak an ablated dead-end.
                        if "pipeline" not in self.cfg:
                            self.cfg["pipeline"] = {}
                        if "healing" not in self.cfg["pipeline"]:
                            self.cfg["pipeline"]["healing"] = {}
                        self.cfg["pipeline"]["healing"]["max_rounds"] = 1
        except Exception as e:
            self.section("PROMPT FORGE", f"  [SKIP/ERROR] {e}")

    # ── act_healing ──────────────────────────────────────────────

    def act_healing(self):
        """Collegial healing loop: iterative Koroviev/Woland refinement."""
        healing_cfg = self.cfg.get("pipeline", {}).get("healing", {})
        max_healing = healing_cfg.get("max_rounds", 0)
        purity_min_improvement = healing_cfg.get("purity_improvement_min", 0.01)
        purity_drop_revert = healing_cfg.get("purity_drop_revert", True)

        if not self.best and self.begemot_outputs:
            self.best = max(self.begemot_outputs, key=len)

        if max_healing > 0 and self.best:
            # Run mini-SBE on Round 0 best to establish baseline purity
            try:
                from anomalon_core import sbe_density_matrix
                self._sbe_fn = sbe_density_matrix
            except ImportError:
                self._sbe_fn = None
                max_healing = 0
                self.section("HEALING LOOP", "  [SKIP] anomalon_core not available — healing requires SBE density matrix")
        if not (max_healing > 0 and self.best and self._sbe_fn is not None):
            return

        sbe_cfg = self.cfg.get("sbe", {})
        heal_sbe_dim = sbe_cfg.get("hilbert_dim", 28)

        r0_dm = json.loads(self._sbe_fn(self.best, heal_sbe_dim))
        r0_purity = r0_dm.get("purity", 0.0)
        purity_history = [r0_purity]
        self.best_code_ever = self.best
        self.best_purity_ever = r0_purity

        self.nar.append("---\n\n## Collegial Healing Loop\n")
        self.nar.append(f"**Strategy:** Iterative refinement via Koroviev/Woland feedback (max {max_healing} rounds)\n")
        self.nar.append(f"**Round 0 baseline purity:** {r0_purity:.6f}\n")
        self.section("HEALING LOOP", f"  Starting collegial healing (max {max_healing} rounds, baseline purity {r0_purity:.6f})")

        api_pause = healing_cfg.get("api_pause_seconds", 30)

        koroviev_system = "You are KOROVIEV — The Critic. Your job is to find topological flaws, violations of invariants, and missing structures in the generated solution compared to the specification. Be specific and concise."
        woland_system = "You are WOLAND — The Validator. Evaluate the solution and Koroviev's critique against the prompt. Give instructions for the generator on exactly what to do to heal the code and fix the invariants."
        self.koroviev_resp = ""
        self.woland_resp = ""
        for healing_round in range(1, max_healing + 1):
            # Rate limit pause to avoid Gemini 429s
            if api_pause > 0:
                print(f"  [RATE LIMIT] Pausing {api_pause}s before healing round {healing_round}...")
                time.sleep(api_pause)

            self.section(f"HEALING ROUND {healing_round}", f"  Building healing prompt...")

            # Spectral Decomposition Synthesis: Extract Minimal Generating Object
            mgo = ""
            try:
                from anomalon_core import courage_extract_mgo
                # We could pass actual eigenvalues json here, but placeholder works for now if not needed by rust
                mgo = courage_extract_mgo(self.best, "[]")
                self.section(f"HEALING R{healing_round} — MGO", "  Extracted Minimal Generating Object for skeleton-first synthesis")
            except Exception as e:
                self.section(f"HEALING R{healing_round} — MGO FAILED", str(e))

            healing_user_prompt = _build_healing_prompt(
                original_prompt=self.prompt,
                previous_code=self.best,
                koroviev_flaws=self.koroviev_resp,
                woland_ruling=self.woland_resp,
                immune_block=self.immune_block,
                round_num=healing_round,
                escalation_data=self.escalation_data,
                mgo=mgo,
            )

            # 2. Single Begemot call with healing context
            self.section(f"HEALING R{healing_round} — BEGEMOT", "  Generating healed solution...")
            try:
                raw_healed = call_gemini(
                    healing_user_prompt, system=self.begemot_system,
                    model=self.model,
                    temperature=max(self.begemot_cfg.get("temperature", 0.9) - 0.1 * healing_round, 0.3),
                    max_tokens=self.begemot_cfg.get("max_tokens", 8192))
                if not raw_healed or raw_healed == "[NO RESPONSE FROM MODEL]":
                    raise ValueError("No response from model")
                healed_code, _ = _extract_code(raw_healed, is_plain=self.plain_mode)
            except Exception as e:
                self.section(f"HEALING R{healing_round} — BEGEMOT FAILED", str(e))
                self.nar.append(f"### Healing Round {healing_round}\n")
                self.nar.append(f"> [!WARNING]\n> Begemot healing call failed: `{e}`\n")
                break

            if not healed_code:
                self.section(f"HEALING R{healing_round} — NO CODE", "  No code extracted")
                self.nar.append(f"### Healing Round {healing_round}\n")
                self.nar.append(f"> [!WARNING]\n> No code extracted from healing response.\n")
                break

            # 3. Mini-SBE purity check
            try:
                healed_dm = json.loads(self._sbe_fn(healed_code, heal_sbe_dim))
                healed_purity = healed_dm.get("purity", 0.0)
            except Exception:
                healed_purity = 0.0
            purity_history.append(healed_purity)
            purity_delta = healed_purity - purity_history[-2]

            self.section(f"HEALING R{healing_round} — SBE",
                    f"  Purity: {healed_purity:.6f} (Δ {purity_delta:+.6f})")

            try:
                from anomalon_core import courage_evaluate_holography
                holo = json.loads(courage_evaluate_holography(
                    0.0,
                    healed_dm.get('entropy_bits', 0.0),
                    healed_dm.get('l1_coherence', 0.0)
                ))
                self.section(f"HEALING R{healing_round} — HOLOGRAPHY",
                        f"  Curvature: {holo['average_curvature']:.4f} | Entanglement: {holo['entanglement_entropy']:.4f}")
            except Exception:
                pass

            # 3b. Zero-trust torsion check (A-003: everyone is adversarial
            #     until proven otherwise)
            try:
                healed_eigenvalues = healed_dm.get("nonzero_eigenvalues", [])
                if isinstance(healed_eigenvalues, list) and healed_eigenvalues:
                    eig_vals = []
                    for ev in healed_eigenvalues:
                        if isinstance(ev, dict):
                            eig_vals.append(ev.get("value", 0.0))
                        else:
                            eig_vals.append(float(ev))
                    try:
                        from anomalon_core import courage_torsion_ratio
                        torsion_ratio = courage_torsion_ratio(json.dumps(eig_vals), healed_purity)
                    except ImportError:
                        sorted_eig = sorted(eig_vals, reverse=True)
                        tail = sum(sorted_eig[2:]) if len(sorted_eig) > 2 else 0.001
                        torsion = max(tail, 0.001)
                        torsion_ratio = healed_purity / torsion
                else:
                    torsion_ratio = 999.0
            except Exception:
                torsion_ratio = 999.0

            self._torsion_history.append(torsion_ratio)

            if torsion_ratio < 3.0:
                self.section(f"HEALING R{healing_round} — \u26a0\ufe0f ADVERSARIAL",
                        f"  Torsion ratio {torsion_ratio:.2f} < 3.0 — adversarial flag")
                self.nar.append(f"> \u26a0\ufe0f **Zero-trust alert:** Torsion ratio "
                           f"{torsion_ratio:.2f} (< 3.0) — adversarial geometry detected.\n")
                # Check for 2 consecutive adversarial rounds
                if (len(self._torsion_history) >= 2 and
                        self._torsion_history[-2] < 3.0):
                    self.section(f"HEALING R{healing_round} — \U0001f6a8 THANATOS ALERT",
                            f"  2 consecutive adversarial rounds — escalating")
                    self.nar.append(f"> \U0001f6a8 **THANATOS ALERT:** 2 consecutive adversarial "
                               f"torsion readings. LLM output may be hostile.\n")
            elif torsion_ratio < 10.0:
                self.section(f"HEALING R{healing_round} — TORSION",
                        f"  Torsion ratio {torsion_ratio:.2f} — ambiguous, proceeding")
            else:
                self.section(f"HEALING R{healing_round} — TORSION",
                        f"  Torsion ratio {torsion_ratio:.2f} — honest")

            # 4. Convergence checks
            should_stop = False
            stop_reason = ""

            if purity_drop_revert and purity_delta < 0:
                # Purity dropped — revert to best-ever but KEEP CYCLING.
                # The next round gets a fresh LLM call with different critique.
                # Only stop if we've had 2+ consecutive drops (stuck in a loop).
                consecutive_drops = 0
                for i in range(len(purity_history) - 1, 0, -1):
                    if purity_history[i] < purity_history[i - 1]:
                        consecutive_drops += 1
                    else:
                        break
                self.best = self.best_code_ever
                if consecutive_drops >= 2:
                    stop_reason = (f"2 consecutive purity drops "
                                   f"({purity_delta:+.6f}), reverted to best — "
                                   f"approach appears exhausted")
                    should_stop = True
                else:
                    # Revert but try again next round
                    self.nar.append(f"### Healing Round {healing_round}\n")
                    self.nar.append(f"**Purity:** {healed_purity:.6f} | **\u0394:** {purity_delta:+.6f}\n")
                    self.nar.append(f"> \U0001f504 Purity dropped — reverted to best ({self.best_purity_ever:.6f}). "
                               f"Continuing with fresh approach.\n")
                    self.section(f"HEALING R{healing_round} — REVERT",
                            f"  Purity dropped ({purity_delta:+.6f}), reverted — trying again")
                    continue
            elif abs(purity_delta) < purity_min_improvement:
                stop_reason = f"plateau (\u0394={purity_delta:+.6f} < {purity_min_improvement})"
                should_stop = True
            else:
                self.best = healed_code
                if healed_purity > self.best_purity_ever:
                    self.best_purity_ever = healed_purity
                    self.best_code_ever = healed_code

            # 5. Narrative for this round
            self.nar.append(f"### Healing Round {healing_round}\n")
            self.nar.append(f"**Purity:** {healed_purity:.6f} | **\u0394:** {purity_delta:+.6f}\n")
            self.nar.append(f"```\n{healed_code[:2000]}")
            if len(healed_code) > 2000:
                self.nar.append(f"\n-- ... ({len(healed_code)} chars total)")
            self.nar.append("\n```\n")

            if should_stop:
                self.section(f"HEALING R{healing_round} — STOP", f"  {stop_reason}")
                self.nar.append(f"> **Healing stopped:** {stop_reason}\n")
                break

            # 6. Koroviev re-critique
            self.section(f"HEALING R{healing_round} — KOROVIEV", "  Re-critiquing...")
            try:
                self.koroviev_resp = call_gemini(
                    f"CRITIQUE THIS CODE:\n\n{self.best}", system=koroviev_system,
                    model=self.koroviev_cfg.get("llm", self.model),
                    temperature=self.koroviev_cfg.get("temperature", 0.7))
                self.section(f"HEALING R{healing_round} — KOROVIEV",
                        self.koroviev_resp[:300] + "...")
                self.nar.append(f"**Koroviev (R{healing_round}):**\n```\n{self.koroviev_resp[:1500]}\n```\n")
            except Exception as e:
                self.koroviev_resp = f"FAILED: {e}"
                self.section(f"HEALING R{healing_round} — KOROVIEV FAILED", str(e))

            # 7. Woland re-validate
            self.section(f"HEALING R{healing_round} — WOLAND", "  Re-validating...")
            try:
                self.woland_resp = call_gemini(
                    f"PROBLEM:\n{self.prompt}\n\nCODE:\n{self.best[:4000]}\n\nCRITIQUE:\n{self.koroviev_resp[:2000]}",
                    system=woland_system,
                    model=self.woland_cfg.get("llm", self.model),
                    temperature=self.woland_cfg.get("temperature", 0.3))
                self.section(f"HEALING R{healing_round} — WOLAND",
                        self.woland_resp[:300] + "...")
                self.nar.append(f"**Woland (R{healing_round}):**\n```\n{self.woland_resp[:1500]}\n```\n")
            except Exception as e:
                self.woland_resp = f"FAILED: {e}"
                self.section(f"HEALING R{healing_round} — WOLAND FAILED", str(e))

        # Purity trajectory table
        self.nar.append("### Purity Trajectory\n")
        self.nar.append("| Round | Purity | \u0394 Purity |")
        self.nar.append("|-------|--------|----------|")
        for i, p in enumerate(purity_history):
            delta = "\u2014" if i == 0 else f"{p - purity_history[i-1]:+.6f}"
            self.nar.append(f"| {i} | {p:.6f} | {delta} |")
        self.nar.append("")
        self.section("HEALING COMPLETE", f"  Final purity: {purity_history[-1]:.6f} (from {purity_history[0]:.6f})")

    # ── act_consecration ─────────────────────────────────────────

    def act_consecration(self):
        """Consecration gate: three-turn evaluation for high-purity solutions."""
        consecration_threshold = 0.85
        if not (self.best and self.best_purity_ever >= consecration_threshold):
            return

        heal_sbe_dim = self.cfg.get("sbe", {}).get("hilbert_dim", 28)

        self.section("CONSECRATION GATE", f"  Purity {self.best_purity_ever:.6f} \u2265 {consecration_threshold} \u2014 evaluating")
        self.nar.append("---\n\n## \u2728 Consecration Gate\n")
        self.nar.append(f"**Best purity:** {self.best_purity_ever:.6f} | **Threshold:** {consecration_threshold}\n")

        # Get SBE data for consecration
        try:
            final_dm = json.loads(self._sbe_fn(self.best_code_ever, heal_sbe_dim))
            final_h1 = final_dm.get("h1_defect", final_dm.get("frustration_count", -1))
            final_entropy = final_dm.get("entropy_bits", 999.0)
            final_eigenvalues = final_dm.get("nonzero_eigenvalues", [])
            eig_vals = []
            for ev in final_eigenvalues:
                if isinstance(ev, dict):
                    eig_vals.append(ev.get("value", 0.0))
                else:
                    eig_vals.append(float(ev))
        except Exception:
            final_h1 = -1
            final_entropy = 999.0
            eig_vals = []

        try:
            from anomalon_core import courage_consecration_gate
            consec_result = json.loads(courage_consecration_gate(
                self.best_code_ever, self.best_purity_ever, final_h1, final_entropy, json.dumps(eig_vals)))
            turn1_pass = consec_result["turn1"]["passed"]
            turn2_pass = consec_result["turn2"]["passed"]
            turn3_pass = consec_result["turn3"]["passed"]
            all_turns_pass = consec_result["all_pass"]

            for turn_key in ("turn1", "turn2", "turn3"):
                turn = consec_result[turn_key]
                self.nar.append(f"### Turn {turn_key[-1]} \u2014 {turn['name']}\n")
                for detail in turn["details"]:
                    self.nar.append(f"- {detail}\n")
                status_icon = chr(0x1F513) + ' OPEN' if turn['passed'] else chr(0x1F512) + ' LOCKED'
                self.nar.append(f"- **Turn {turn_key[-1]}:** {status_icon}\n")
        except ImportError:
            # Python fallback
            turn1_pass = self.best_purity_ever >= consecration_threshold
            turn1_h1 = final_h1 == 0 if final_h1 >= 0 else True
            turn1_entropy = final_entropy <= 1.0 if final_entropy < 999 else True
            sorted_eig = sorted(eig_vals, reverse=True) if eig_vals else []
            top2_concentration = (sum(sorted_eig[:2]) / sum(sorted_eig) * 100) if sorted_eig and sum(sorted_eig) > 0 else 0
            turn1_concentration = top2_concentration >= 80.0 if top2_concentration > 0 else True
            turn1_pass = turn1_pass and turn1_h1 and turn1_entropy and turn1_concentration

            check_mark = chr(0x2705)
            cross_mark = chr(0x274C)
            pass_purity = check_mark if self.best_purity_ever >= consecration_threshold else cross_mark
            pass_h1 = check_mark if turn1_h1 else cross_mark

            self.nar.append(f"### Turn 1 \u2014 Episteme (Structure)\n")
            self.nar.append(f"- Purity \u2265 0.85: {pass_purity} ({self.best_purity_ever:.4f})\n")
            self.nar.append(f"- H\u00b9 = 0: {pass_h1} (H\u00b9={final_h1})\n")
            status_icon = chr(0x1F513) + ' OPEN' if turn1_pass else chr(0x1F512) + ' LOCKED'
            self.nar.append(f"- **Turn 1:** {status_icon}\n")

            turn2_pass = True
            if self.best_code_ever:
                has_sorry = 'sorry' in self.best_code_ever and '// sorry' not in self.best_code_ever
                has_todo = 'todo!()' in self.best_code_ever or 'unimplemented!()' in self.best_code_ever
                if has_sorry or has_todo:
                    turn2_pass = False
                if len(self.best_code_ever.splitlines()) < 20:
                    turn2_pass = False
            self.nar.append(f"### Turn 2 \u2014 Aletheia (Truth)\n")
            status_icon2 = chr(0x1F513) + ' OPEN' if turn2_pass else chr(0x1F512) + ' LOCKED'
            self.nar.append(f"- **Turn 2:** {status_icon2}\n")

            turn3_pass = True
            if self.best_code_ever:
                fn_count = self.best_code_ever.count('fn ') + self.best_code_ever.count('def ')
                has_docs = '//!' in self.best_code_ever or '///' in self.best_code_ever or '"""' in self.best_code_ever
                if fn_count < 2 or not has_docs:
                    turn3_pass = False
            self.nar.append(f"### Turn 3 \u2014 Curious (Interesting & Communal)\n")
            status_icon3 = chr(0x1F513) + ' OPEN' if turn3_pass else chr(0x1F512) + ' LOCKED'
            self.nar.append(f"- **Turn 3:** {status_icon3}\n")
            all_turns_pass = turn1_pass and turn2_pass and turn3_pass

        self.nar.append(f"### Woland Veto\n")
        self.nar.append(f"- Deferred to Master verdict (Act V). If CRYSTALLIZED \u2192 no veto.\n")

        if all_turns_pass:
            self.section("CONSECRATION GATE \u2014 ALL TURNS OPEN",
                    f"  Candidate for consecration pending Master verdict")
            self.nar.append(f"\n> \u2728 **All three locks OPEN.** Consecration pending Master verdict (Woland veto check).\n")
            self.consecrated = True
        else:
            self.section("CONSECRATION GATE \u2014 LOCKED",
                    f"  Not eligible for consecration")
            self.nar.append(f"\n> \U0001f512 **Consecration locked.** Solution promoted but not consecrated.\n")

    # ── act_verdict ──────────────────────────────────────────────

    def act_verdict(self):
        """ACT V: Final verdict + write outputs."""
        self.nar.append("---\n\n## Act V: The Final Verdict\n")
        self.verdict_json = {"verdict": "COMPOSTED", "epistemic_value": 0, "quality": 0,
                        "reason": "No begemot output generated", "failure_modes": []}
        self.failure_modes = []

        if self.begemot_outputs:
            curator_system = """You are the MASTER — Final Judge. Binary verdict.
Output JSON: {"verdict":"CRYSTALLIZED"|"COMPOSTED","epistemic_value":float,"quality":float,"reason":"...","failure_modes":["mode1","mode2"]}
If COMPOSTED, failure_modes MUST EXACTLY MATCH one or more of these predefined categories:
[parse_error, incomplete_proof, mathematical_error, incomplete_testing, over_engineering, tautological_lemma, GOO_STATE, HIGH_ENTROPY]
Do NOT invent your own failure modes.
Be HARSH. A proof with a single logical gap is COMPOSTED."""

            self.section("ACT V — MASTER", "  Rendering verdict...")
            try:
                curator_resp = call_gemini(
                    f"PROBLEM:\n{self.prompt}\n\nBEST CODE:\n{self.best[:4000]}\n\nCRITIQUE:\n{self.koroviev_resp[:2000]}\n\nVALIDATION:\n{self.woland_resp[:2000]}",
                    system=curator_system,
                    model=self.cfg.get("characters", {}).get("master", {}).get("llm", self.model),
                    temperature=0.1)
                self.section("ACT V — MASTER VERDICT", curator_resp)
                self.nar.append("### Master's Verdict\n")
                # Strip code fences from LLM response before wrapping
                # (the model often returns ```json...``` which doubles up)
                verdict_display = curator_resp.strip()
                if verdict_display.startswith("```"):
                    verdict_display = verdict_display.split("\n", 1)[1] if "\n" in verdict_display else verdict_display
                if verdict_display.endswith("```"):
                    verdict_display = verdict_display.rsplit("```", 1)[0]
                self.nar.append(f"```json\n{verdict_display.strip()}\n```\n")

                # Parse verdict JSON
                try:
                    clean = curator_resp.strip()
                    if clean.startswith("```"):
                        clean = clean.split("\n", 1)[1]
                    if clean.endswith("```"):
                        clean = clean.rsplit("```", 1)[0]
                    clean = clean.strip()
                    self.verdict_json = json.loads(clean)
                    self.failure_modes = self.verdict_json.get("failure_modes", [])
                except json.JSONDecodeError:
                    self.verdict_json = {"verdict": "COMPOSTED", "epistemic_value": 0,
                                    "quality": 0, "reason": curator_resp[:200],
                                    "failure_modes": ["parse_error"]}
                    self.failure_modes = ["parse_error"]
            except Exception as e:
                self.section("ACT V — MASTER FAILED", str(e))

        # ── Write outputs ────────────────────────────────────────────
        self.verdict_str = self.verdict_json.get("verdict", "COMPOSTED")

        # ── Coal-tier promotion: solutions that pass Aletheia (truth) but fail
        #    Episteme (purity) are not fully composted — they have structural merit.
        #    Promote them as COAL instead of discarding entirely.
        if self.verdict_str == "COMPOSTED" and self.best_code_ever:
            aletheia_ok = True
            if self.best_code_ever:
                has_sorry = 'sorry' in self.best_code_ever and '// sorry' not in self.best_code_ever
                has_todo = 'todo!()' in self.best_code_ever or 'unimplemented!()' in self.best_code_ever
                if has_sorry or has_todo or len(self.best_code_ever.splitlines()) < 20:
                    aletheia_ok = False
            if aletheia_ok and self.best_purity_ever >= 0.60:
                self.verdict_str = "COAL"
                self.verdict_json["verdict"] = "COAL"
                self.verdict_json["reason"] = (self.verdict_json.get("reason", "") +
                                          f" [Coal-promoted: purity={self.best_purity_ever:.4f}, passed Aletheia but not Episteme]")
                self.section("COAL PROMOTION", f"  Purity {self.best_purity_ever:.4f} >= 0.60 + Aletheia pass -> COAL tier")
                self.nar.append(f"\n> **Coal Promotion:** Solution has structural merit (purity {self.best_purity_ever:.4f}, no sorry/todo) "
                           f"but did not reach Episteme threshold. Preserved as Coal for future refinement.\n")

        if self.verdict_str == "COMPOSTED":
            _write_compost(self.courage_dir, self.run_id, self.prompt, self.geo, self.dm, self.verdict_json, self.failure_modes)

        _append_trace(self.courage_dir, self.run_id, self.prompt, self.geo, self.dm, self.verdict_json, self.model)
        _append_curator_journal(self.courage_dir, self.run_id, self.verdict_json)

        # ── Verdict Sync ─────────────────────────────────────────────
        self.is_promoted = self.verdict_str in ("PROMOTED", "CRYSTALLIZED")
        self.nar.append(f"### Verdict Sync\n")
        if self.is_promoted:
            self.nar.append(f"- **Decision:** **{self.verdict_str}** -- all_gates_passed\n")
            self.nar.append("> [!TIP]")
            self.nar.append("> **PROMOTED**: Abadonna will build this into the Tower in Act VII.\n")
        else:
            self.nar.append(f"- **Decision:** **{self.verdict_str}**\n")

    # ── act_intern ────────────────────────────────────────────────

    def act_intern(self):
        """ACT VI: The Intern's Report -- integrity + motif mining."""
        self.nar.append("---\n\n## Act VI: The Intern's Report\n")
        self.section("ACT VI -- INTERN", "  Integrity checks...")

        trace_path = self.courage_dir / ".intelligence" / ".knowledge" / "unified_oe_trace.jsonl"
        compost_dir = self.courage_dir / ".compost"
        intern_checks = 0
        intern_total = 2

        if trace_path.is_file():
            self.nar.append("- \u2705 Trace file exists")
            intern_checks += 1
            print("    \u2705 Trace file exists")
        else:
            self.nar.append("- \u274c Trace file missing")
            print("    \u274c Trace file missing")

        if self.verdict_str == "COMPOSTED":
            compost_files = list(compost_dir.glob(f"solve_{self.run_id[:8]}*")) if compost_dir.is_dir() else []
            if compost_files:
                self.nar.append("- \u2705 Compost file exists")
                intern_checks += 1
                print("    \u2705 Compost file exists")
            else:
                self.nar.append("- \u274c Compost file missing")
                print("    \u274c Compost file missing")
        else:
            self.nar.append("- \u2705 No compost expected (verdict is not COMPOSTED)")
            intern_checks += 1
            print("    \u2705 No compost expected")

        self.nar.append(f"\n**Integrity:** {intern_checks}/{intern_total} checks passed\n")
        self.section("ACT VI -- INTERN", f"  {intern_checks}/{intern_total} checks passed")

        # ── Data Pipeline Audit ──────────────────────────────────────
        self.nar.append("### Data Pipeline Audit\n")
        self.section("ACT VI -- INTERN", "  Auditing data pipelines...")

        knowledge_dir = self.courage_dir / ".intelligence" / ".knowledge"
        ab_dir = self.courage_dir / ".intelligence" / ".antibodies"
        pipeline_files = [
            ("Traces", "unified_oe_trace.jsonl", knowledge_dir / "unified_oe_trace.jsonl"),
            ("Journals", "master_journal.jsonl", knowledge_dir / "master_journal.jsonl"),
            ("Fitness", "prompt_fitness.jsonl", knowledge_dir / "prompt_fitness.jsonl"),
            ("Genealogy", "prompt_genealogy.jsonl", knowledge_dir / "prompt_genealogy.jsonl"),
        ]

        self.nar.append("| Pipeline | File | Records |")
        self.nar.append("|----------|------|---------|")
        for label, fname, fpath in pipeline_files:
            if fpath.is_file():
                try:
                    count = sum(1 for line in fpath.read_text(encoding="utf-8").strip().split("\n") if line.strip())
                except OSError:
                    count = 0
            else:
                count = 0
            self.nar.append(f"| {label} | `{fname}` | {count} |")
            print(f"    {label}: {count} records")

        # Count compost files
        compost_count = len(list(compost_dir.glob("*.json"))) if compost_dir.is_dir() else 0
        self.nar.append(f"| Compost | `.compost/*.json` | {compost_count} |")
        print(f"    Compost: {compost_count} records")

        # Count antibody files
        ab_count = len(list(ab_dir.glob("*.json"))) if ab_dir.is_dir() else 0
        self.nar.append(f"| Antibodies | `.antibodies/*.json` | {ab_count} |")
        print(f"    Antibodies: {ab_count} records")

        self.nar.append("")

        # ── Failure Pattern Accumulation ─────────────────────────────
        self.nar.append("### Failure Pattern Accumulation\n")
        self.section("ACT VI -- INTERN", "  Analyzing failure patterns...")

        if trace_path.is_file():
            try:
                from anomalon_core import courage_motif_mining
                motif_result = json.loads(courage_motif_mining(str(trace_path)))
                total_traces = motif_result["total_traces"]
                total_failures = motif_result["total_failures"]
                motifs = motif_result["motifs"]

                self.nar.append(f"Mined **{total_traces}** traces ({total_failures} failures) from `unified_oe_trace.jsonl`.\n")
                print(f"    Mined {total_traces} traces ({total_failures} failures)")

                if motifs:
                    self.nar.append("| Motif (Failure Pattern) | Frequency | Score | Status |")
                    self.nar.append("|------------------------|-----------|-------|--------|")
                    for m in motifs:
                        status_map = {"antibody_active": "\U0001f6e1\ufe0f **ANTIBODY ACTIVE**",
                                      "near_synthesis": "\u26a0\ufe0f 1 more \u2192 synthesis",
                                      "monitoring": "\U0001f4ca monitoring"}
                        status = status_map.get(m["status"], m["status"])
                        self.nar.append(f"| `{m['name']}` | {m['count']} | {m['score']:.3f} | {status} |")
                        print(f"    {m['name']}: {m['count']}\u00d7 (score {m['score']:.3f})")
                    self.nar.append("")
            except ImportError:
                # Python fallback
                from collections import Counter
                motif_counts = Counter()
                total_traces = 0
                total_failures = 0
                try:
                    for line in trace_path.read_text(encoding="utf-8").strip().split("\n"):
                        if not line.strip():
                            continue
                        try:
                            entry = json.loads(line)
                            total_traces += 1
                            v = entry.get("verdict", {}) if isinstance(entry.get("verdict"), dict) else {"verdict": entry.get("verdict", "")}
                            if v.get("verdict", "") == "COMPOSTED" or entry.get("verdict") == "COMPOSTED":
                                total_failures += 1
                            fmodes = v.get("failure_modes", entry.get("failure_modes", []))
                            if isinstance(fmodes, list):
                                for fm in fmodes:
                                    motif_counts[fm] += 1
                        except json.JSONDecodeError:
                            continue
                except OSError:
                    pass
                self.nar.append(f"Mined **{total_traces}** traces ({total_failures} failures) from `unified_oe_trace.jsonl`.\n")
                print(f"    Mined {total_traces} traces ({total_failures} failures)")
                if motif_counts:
                    self.nar.append("| Motif (Failure Pattern) | Frequency | Score | Status |")
                    self.nar.append("|------------------------|-----------|-------|--------|")
                    for motif, count in motif_counts.most_common(10):
                        score = count / max(total_traces, 1)
                        if count >= 3:
                            status = "\U0001f6e1\ufe0f **ANTIBODY ACTIVE**"
                        elif count == 2:
                            status = "\u26a0\ufe0f 1 more \u2192 synthesis"
                        else:
                            status = "\U0001f4ca monitoring"
                        self.nar.append(f"| `{motif}` | {count} | {score:.3f} | {status} |")
                        print(f"    {motif}: {count}\u00d7 (score {score:.3f})")

                        # ── Godel loop: auto-write mutation antibody for high-freq patterns ──
                        ab_dir_path = self.courage_dir / ".intelligence" / ".antibodies"
                        if ab_dir_path.is_dir():
                            wrote = _auto_write_mutation_antibody(
                                ab_dir_path, motif, count, score,
                                existing_categories=set(motif_counts.keys()),
                                mutation_threshold=5
                            )
                            if wrote:
                                print(f"    \U0001f9ec AUTO-MUTATION: wrote antibody for '{motif}'")
                                self.nar.append(f"\n> \U0001f9ec **Auto-mutation antibody** written for `{motif}` "
                                            f"({count}\u00d7) -- prompt will be auto-evolved next run.\n")

                    self.nar.append("")

        else:
            self.nar.append("No trace file found -- skipping failure pattern analysis.\n")
            print("    No trace file found")

    # ── act_abadonna ─────────────────────────────────────────────

    def act_abadonna(self):
        """ACT VII: Abadonna's Crystallization."""
        if not (self.is_promoted and self.begemot_outputs):
            return

        self.nar.append("---\n\n## Act VII: Abadonna's Crystallization\n")
        self.nar.append('> *"The obstruction is cleared. The structure must be built."* -- Abadonna\n')
        self.section("ACT VII -- ABADONNA", "  Crystallization...")

        # Determine tower address from prompt metadata
        tower_addr = "l999"  # default
        lambda_match = re.search(r'(?:Lambda|lambda|l)(\d+)', self.prompt)
        if lambda_match:
            tower_addr = f"l{lambda_match.group(1).zfill(3)}"

        tower_path = f"omega_core/src/ascent/algebra/lambdas/{tower_addr}/mod.rs"
        self.nar.append(f"**Tower Address:** `{tower_addr}.rs`\n")
        self.nar.append(f"**Rationale:** Tower computation\n")
        self.nar.append(f"**Target:** `{tower_path}`\n")
        self.nar.append("> [!NOTE]")
        self.nar.append("> Auto-write disabled. Use `--auto-promote` flag to enable Abadonna Tower write.\n")

        print(f"    Tower Address: {tower_addr}")
        print(f"    Target: {tower_path}")
        print(f"    Auto-write: DISABLED (use --auto-promote)")

    # ── _write_narrative ─────────────────────────────────────────

    def _write_narrative(self):
        """Write UNS markdown narrative to disk."""
        self.nar.append("---\n")
        self.nar.append("### Trace Summary\n")
        self.nar.append("| Field | Value |")
        self.nar.append("|-------|-------|")
        self.nar.append(f"| Run ID | `{self.run_id}` |")
        self.nar.append(f"| Verdict | **{self.verdict_str}** |")
        self.nar.append(f"| Model | `{self.model}` |")
        if self.geo:
            self.nar.append(f"| Class | `{self.geo.prompt_class}` |")
            self.nar.append(f"| Begemots | {len(self.begemot_outputs)} generated |")
        self.nar.append("")
        self.nar.append(f"*Generated by `courage solve` at {self.ts.isoformat()}*")

        if getattr(self, "immune_narrative", None):
            self.nar.append("\n---\n")
            if isinstance(self.immune_narrative, str):
                self.nar.append(self.immune_narrative)
            else:
                self.nar.extend(self.immune_narrative)

        narratives_dir = self.courage_dir / ".intelligence" / ".narratives"
        narratives_dir.mkdir(parents=True, exist_ok=True)
        nar_path = narratives_dir / f"uns_{self.ts_str}_{self.run_id[:8]}.md"
        nar_path.write_text("\n".join(self.nar) + "\n", encoding="utf-8")

        self.section("PIPELINE COMPLETE", f"""\
  Verdict:   {self.verdict_str}
  Narrative: {nar_path}
  Trace:     courage/.intelligence/.knowledge/unified_oe_trace.jsonl
  Compost:   {'YES -> courage/.compost/' if self.verdict_str == 'COMPOSTED' else 'N/A (CRYSTALLIZED)'}""")


def run(root: Path, flags: list[str]) -> None:
    """Perceive -> QUIP -> SBE -> Antibodies -> Begemot -> Koroviev -> Woland -> Verdict."""
    SolvePipeline(root, flags).execute()

