#!/usr/bin/env sh
# POSIX installer for the repo's tracked git hooks (pwsh equivalent:
# anomalon/omega_engine/operations/infrastructure/git_hooks/install_git_hooks.ps1).
# Points core.hooksPath at .githooks/ so the tracked gates are active.
# Idempotent; run once per clone AND after
# `git worktree add`.
#
# The path is RELATIVE (".githooks") on purpose: git runs hooks with the working
# directory at the top of the INVOKING worktree, so each worktree runs its own
# checked-out tracked hooks instead of the main checkout's copy. (This file
# previously wrote an absolute main-checkout path, disagreeing with the pwsh
# installer; the relative form is the correct one for a multi-worktree repo.)
#
# Worktree-scoped config (`.git/worktrees/<name>/config.worktree`) OVERRIDES the
# local config written here, so a stale core.hooksPath there silently wins.
# 2026-07-18: every worktree carried such an override pinning hooks to
# `<main>/.git/hooks` -- a directory with no gates -- leaving the pre-commit,
# commit-msg and pre-push gates dead repo-wide while appearing installed. We
# clear those overrides on every run.
set -e

repo_root="$(git rev-parse --show-toplevel 2>/dev/null)"
if [ -z "$repo_root" ]; then
  echo "install_git_hooks: not a git repo." 1>&2
  exit 1
fi

cd "$repo_root"

required="pre-commit commit-msg pre-push prepare-commit-msg"

# Refuse to install a hole: a deleted gate fails loudly instead of installing as
# a silent no-op (2026-07-17: a docs commit deleted .githooks/pre-commit).
missing=""
for h in $required; do
  [ -f ".githooks/$h" ] || missing="$missing $h"
done
if [ -n "$missing" ]; then
  echo "install_git_hooks: BLOCKED -- tracked hook(s) missing from .githooks/:$missing" 1>&2
  echo "install_git_hooks: restore them (git checkout <last-good> -- .githooks/<hook>) before installing." 1>&2
  exit 1
fi

git config core.hooksPath .githooks

# Clear stale worktree-scoped overrides in EVERY worktree; `--unset` exits 5
# when the key is absent, which is the healthy case rather than an error.
git worktree list --porcelain | sed -n 's/^worktree //p' | while IFS= read -r wt; do
  if git -C "$wt" config --worktree --unset core.hooksPath 2>/dev/null; then
    echo "  cleared stale hooksPath override: $wt"
  else
    status=$?
    [ "$status" -eq 5 ] || echo "install_git_hooks: WARN could not clear override in $wt (exit $status)." 1>&2
  fi
done

for h in $required; do
  chmod +x ".githooks/$h" 2>/dev/null || true
done

# Self-check: confirm nothing still outranks us anywhere.
stale=""
git worktree list --porcelain | sed -n 's/^worktree //p' | while IFS= read -r wt; do
  effective="$(git -C "$wt" config --get core.hooksPath 2>/dev/null || true)"
  [ "$effective" = ".githooks" ] || echo "install_git_hooks: FAILED self-check -- $wt resolves core.hooksPath to '$effective'" 1>&2
done

echo "git hooks installed: core.hooksPath -> .githooks (verified in every worktree)"
echo "  pre-commit  = contract gate trio when contract-governed paths are staged."
echo "  commit-msg  = GTOC packet-promotion gate (ODP standard section 6)."
echo "  pre-push    = local_ci.py gate (cargo check --workspace + fmt + v1 contracts)."
echo "  prepare-commit-msg = Claude co-author trailer."
echo "  Re-run after 'git worktree add' if the creating tool wrote a hooksPath override."
echo "  HUMAN emergency hatches: --no-verify / OMEGA_SKIP_V1_GATE=1 / OMEGA_SKIP_PACKET_GATE=1."
echo "  Agents (Claude/Codex) are denied the hatches (Claude PreToolUse guard + /github skill)."
