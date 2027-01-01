"""PreToolUse hook: refuse shell commands this repo never allows.

A backstop for obvious cases. gate.py is what checks the resulting diff.
"""

import json
import re
import sys

RULES = [
    (r"\bgit\b[^;&|]*\bworktree\s+add\b", "no git worktrees in this repo"),
    (r"\bgit\b[^;&|]*\bpush\b", "a person pushes, not the agent"),
    (r"\bgit\b[^;&|]*\b(reset\s+--hard|clean\s+-\w*f)", "this discards work"),
    (r"\brm\s+-\w*r|\bRemove-Item\b[^;&|]*-Recurse", "no recursive deletes"),
]


def reason(payload):
    tool_input = payload.get("tool_input") or {}
    command = tool_input.get("command") or tool_input.get("cmd") or ""
    if isinstance(command, list):
        command = " ".join(map(str, command))
    for pattern, why in RULES:
        if re.search(pattern, command, re.IGNORECASE):
            return why
    return None


if __name__ == "__main__":
    why = reason(json.load(sys.stdin))
    if why:
        print(json.dumps({"hookSpecificOutput": {"hookEventName": "PreToolUse", "permissionDecision": "deny", "permissionDecisionReason": why}}))
