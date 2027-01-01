"""PreToolUse hook: refuse shell commands this repo never allows.

A backstop for obvious cases, not a sandbox: it pattern-matches one command
string and cannot see inside scripts or other tools. gate.py is what checks
the resulting diff. Unreadable payloads are allowed with a note on stderr:
the hook format is unverified against a real Muse install, and a guard
that bricks every shell call on a format change is worse than one that
fails open while gate.py still judges every diff.
"""

import json
import re
import sys

RULES = [
    (r"\bgit\b[^;&|]*\bworktree\s+add\b", "no git worktrees in this repo"),
    (r"\bgit\b[^;&|]*\bpush\b", "a person pushes, not the agent"),
    (r"\bgit\b[^;&|]*\b(commit|merge|cherry-pick|rebase)\b", "a person commits and merges, not the agent"),
    (r"\bgit\b[^;&|]*\b(reset\s+--hard|clean\s+-\w*f|checkout\s+--\s|restore\b|branch\s+-[dD]\b)", "this discards work"),
    (r"\bgh\b[^;&|]*\bpr\s+(create|merge)\b", "a person opens and merges PRs, not the agent"),
    (r"\brm\s+(-{1,2}\w*\s+)*-{0,2}\w*r\w*\b|\brm\s+--recursive\b|\bRemove-Item\b[^;&|]*-Recurse|\bfind\b[^;&|]*-delete\b", "no recursive deletes"),
]


def _command(payload):
    tool_input = payload.get("tool_input") or payload.get("toolInput") or payload.get("input") or {}
    if isinstance(tool_input, str):
        return tool_input
    command = tool_input.get("command") or tool_input.get("cmd") or tool_input.get("commandLine") or ""
    return " ".join(map(str, command)) if isinstance(command, list) else str(command)


def reason(payload):
    command = _command(payload)
    for pattern, why in RULES:
        if re.search(pattern, command, re.IGNORECASE):
            return why
    return None


if __name__ == "__main__":
    try:
        payload = json.load(sys.stdin)
    except Exception as exc:  # fail open, never crash the session
        print(f"guard: unreadable hook payload ({exc}); allowing", file=sys.stderr)
        sys.exit(0)
    why = reason(payload)
    if why:
        print(json.dumps({"hookSpecificOutput": {"hookEventName": "PreToolUse", "permissionDecision": "deny", "permissionDecisionReason": why}}))
