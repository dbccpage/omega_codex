---
name: strategic-compact
description: Suggests manual context compaction at logical intervals to preserve context through task phases rather than arbitrary auto-compaction.
---

# Strategic Compact Skill

Suggests manual `/compact` at strategic points in your workflow rather than relying on arbitrary auto-compaction.

## Why Strategic Compaction?

Auto-compaction triggers at arbitrary points:

- Often mid-task, losing important context
- No awareness of logical task boundaries
- Can interrupt complex multi-step operations

Strategic compaction at logical boundaries:

- **After exploration, before execution** - Compact research context, keep implementation plan
- **After completing a milestone** - Fresh start for next phase
- **Before major context shifts** - Clear exploration context before different task

## How It Works

The `suggest-compact.sh` script runs on PreToolUse (Edit/Write) and:

1. **Tracks tool calls** - Counts tool invocations in session
2. **Threshold detection** - Suggests at configurable threshold (default: 50 calls)
3. **Periodic reminders** - Reminds every 25 calls after threshold

## Hook Setup

Add to your `~/.claude/settings.json`:

```json
{
  "hooks": {
    "PreToolUse": [{
      "matcher": "tool == \"Edit\" || tool == \"Write\"",
      "hooks": [{
        "type": "command",
        "command": "~/.claude/skills/strategic-compact/suggest-compact.sh"
      }]
    }]
  }
}
```

## Configuration

Environment variables:

- `COMPACT_THRESHOLD` - Tool calls before first suggestion (default: 50)

## Best Practices

1. **Compact after planning** - Once plan is finalized, compact to start fresh
2. **Compact after debugging** - Clear error-resolution context before continuing
3. **Don't compact mid-implementation** - Preserve context for related changes
4. **Read the suggestion** - The hook tells you *when*, you decide *if*

## Behavioral Triggers (Hook-Inspired)

These patterns replace external hook scripts with in-agent awareness:

### Session Phase Detection

At these logical boundaries, consider suggesting `/compact`:

| Trigger | When | Why |
|---------|------|-----|
| **Exploration → Execution** | After reading 5+ files, before first edit | Clear research context, keep plan |
| **Debug → Continue** | After fixing an error that required investigation | Clear stack traces and error context |
| **Milestone complete** | After completing a todo item from list | Fresh start for next item |
| **Context shift** | User asks about unrelated topic | Previous context is noise |

### Tool Count Awareness

Mentally track tool invocations:

- **~50 tool calls**: First checkpoint - consider compaction if transitioning phases
- **Every ~25 calls after**: Periodic reminder - is context getting stale?

### Pre-Compact State Preservation

Before suggesting compaction, ensure:

1. Current todo list is written/updated
2. Any in-progress work has clear notes
3. Key decisions are documented in appropriate files
4. Uncommitted changes are either committed or stashed

### Post-Edit Quality Checks

After file edits, before moving on:

- Check for `console.log` / `print()` debug statements in modified files
- Verify imports are sorted
- Confirm no hardcoded secrets or API keys

This replaces the `check-console-log.js` hook with behavioral awareness.

## Related

- [The Longform Guide](https://x.com/affaanmustafa/status/2014040193557471352) - Token optimization section
- Memory persistence hooks - For state that survives compaction
- `autoskill` - Captures these patterns when corrections occur
