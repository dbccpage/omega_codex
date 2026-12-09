import os
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path

# Anchor on the script's own location so the invoked copy operates on the tree
# it lives in (worktree-safe); a hardcoded path silently committed the shared
# checkout when run from a worktree.
REPO_ROOT = str(Path(__file__).resolve().parents[3])


def run(args, capture=False):
    return subprocess.run(
        args, cwd=REPO_ROOT, text=True, encoding="utf-8", errors="replace",
        capture_output=capture,
    )


def push(refspec):
    # Auth through gh's keyring credential helper: no token in argv (process
    # listings) and no hang on Git Credential Manager prompts. Pushing to the
    # named remote also keeps origin/main's tracking ref current.
    return run(
        ["git", "-c", "credential.helper=",
         "-c", "credential.helper=!gh auth git-credential",
         "push", "origin", refspec],
        capture=True,
    )


def unlanded_commits():
    """Local commits not patch-contained in origin/main (git cherry '+' lines)."""
    res = run(["git", "cherry", "origin/main", "HEAD"], capture=True)
    return [line[2:] for line in res.stdout.splitlines() if line.startswith("+ ")]


def push_main():
    res = push("HEAD:main")
    print("PUSH STDOUT:", res.stdout)
    print("PUSH STDERR:", res.stderr)
    return res


def _remove_stale_index_lock() -> None:
    lock_path = os.path.join(REPO_ROOT, ".git", "index.lock")
    if os.path.exists(lock_path):
        try:
            os.remove(lock_path)
        except OSError as exc:
            print(f"[!] Could not remove {lock_path}: {exc}", file=sys.stderr)


def _stage_and_commit(msg: str, scope_paths: list[str]) -> None:
    print("\n[2/4] Staging & Committing...")
    _remove_stale_index_lock()
    status = run(["git", "status", "--short"], capture=True)
    if status.stdout.strip():
        print("Working tree before staging:\n" + status.stdout.rstrip())
    run(["git", "add", *(scope_paths if scope_paths else ["."])])
    staged = run(["git", "diff", "--cached", "--name-only"], capture=True)
    if staged.stdout.strip():
        print("Staging for commit:\n" + staged.stdout.rstrip())
    commit_res = run(["git", "commit", "-m", msg])
    if commit_res.returncode != 0:
        print("Nothing newly committed; continuing in case earlier commits are unpushed.")


def _try_direct_push_with_rebase() -> bool:
    push_res = push_main()
    if push_res.returncode != 0:
        # Most push failures are just "main moved": rebase onto fresh main and
        # retry once before considering a fallback PR at all.
        print("\n[!] Direct push failed. Fetching + rebasing onto origin/main and retrying...")
        run(["git", "fetch", "origin", "main"], capture=True)
        rebase_res = run(["git", "rebase", "origin/main"], capture=True)
        if rebase_res.returncode == 0:
            push_res = push_main()
        else:
            run(["git", "rebase", "--abort"], capture=True)
            print("[!] Rebase hit conflicts; aborted rebase (tree left as it was).")
    return push_res.returncode == 0


def _carried_by_open_fallback_pr() -> tuple[str, str] | None:
    pr_list = run(
        ["gh", "pr", "list", "--state", "open",
         "--json", "number,headRefName", "--jq",
         '.[] | select(.headRefName | startswith("cppms-fallback-")) | "\\(.number) \\(.headRefName)"'],
        capture=True,
    )
    for line in (pr_list.stdout or "").splitlines():
        number, branch = line.split(" ", 1)
        run(["git", "fetch", "origin", branch], capture=True)
        contained = run(["git", "cherry", f"origin/{branch}", "HEAD"], capture=True)
        if contained.returncode == 0 and not any(
            line_item.startswith("+ ") for line_item in contained.stdout.splitlines()
        ):
            return number, branch
    return None


def _publish_fallback_pr(msg: str) -> int:
    print("[!] Initiating PR Fallback Mode...")
    timestamp = datetime.now(timezone.utc).strftime("%Y%m%d_%H%M%S")
    branch_name = f"cppms-fallback-{timestamp}"

    # Publish HEAD as the fallback branch WITHOUT switching the checkout: leaving
    # the working tree parked on a fallback branch made the next run stack new
    # commits onto it and open overlapping PRs.
    print(f"Publishing {branch_name} and opening Pull Request...")
    push_branch = push(f"HEAD:refs/heads/{branch_name}")
    if push_branch.returncode != 0:
        print("PUSH STDOUT:", push_branch.stdout)
        print("PUSH STDERR:", push_branch.stderr)
        print("[!] Could not publish the fallback branch. Manual intervention required.")
        return 1

    pr_res = run(
        ["gh", "pr", "create", "--head", branch_name, "--title", msg, "--body",
         "Automated CPPMS PR fallback due to direct push restriction."],
        capture=True,
    )
    print("PR STDOUT:", pr_res.stdout)
    print("PR STDERR:", pr_res.stderr)
    if pr_res.returncode != 0:
        print("[!] gh pr create failed. No Pull Request was created. "
              "Manual intervention required.")
        return 1
    print("\n[ATTENTION USER]: Created Pull Request for manual review/merge: "
          + (pr_res.stdout or "").strip())
    return 0


def main(argv=None) -> int:
    sys.stdout.reconfigure(encoding="utf-8")
    args = sys.argv[1:] if argv is None else list(argv)
    msg = args[0] if len(args) > 0 else "feat(repo): automated cppms commit and sync"
    # Optional paths after the message scope the commit to just those files, so a
    # tree carrying someone else's dirt is not swept wholesale into the commit.
    scope_paths = args[1:]

    # Never let a credential prompt hang a non-interactive run.
    os.environ["GIT_TERMINAL_PROMPT"] = "0"

    print("=== EXECUTION PROTOCOL: CPPMS (Commit, Push, PR, Merge, Sync) ===")
    print("Repo:    " + REPO_ROOT)
    print("Message: " + msg)
    print("Scope:   " + (" ".join(scope_paths) if scope_paths else "(entire tree)"))

    # 1. Local CI
    print("\n[1/4] Running local_ci.py...")
    if run(["python", "anomalon/omega_engine/operations/entrypoints/local_ci.py"]).returncode != 0:
        print("Local CI failed! Aborting cppms.")
        return 1

    # 2. Stage & Commit
    _stage_and_commit(msg, scope_paths)

    # 3. Direct Push to Main
    print("\n[3/4] Pushing to origin/main...")
    os.environ.pop("GITHUB_TOKEN", None)
    run(["git", "fetch", "origin", "main"], capture=True)

    # Duplicate guard 1: if every local commit already landed on main (a parallel
    # or retried run pushed the identical patch), there is nothing to sync and
    # opening a fallback PR would duplicate merged work.
    if not unlanded_commits():
        print("\n[4/4] Nothing to push: every local commit is already patch-contained "
              "in origin/main. No fallback PR needed.")
        return 0

    if _try_direct_push_with_rebase():
        print("\n[4/4] CPPMS SUCCESS! Branch main is synced and clean.")
        return 0

    # Fallback mode. Re-check containment first: the failed push may have raced a
    # successful one carrying the same patch.
    print("\n[!] Direct push to main was unable to complete automatically.")
    run(["git", "fetch", "origin", "main"], capture=True)
    if not unlanded_commits():
        print("[4/4] After re-fetch, all local commits are patch-contained in "
              "origin/main. No fallback PR needed.")
        return 0

    # Duplicate guard 2: an open fallback PR may already carry these commits from
    # a previous run. Point at it instead of stacking another timestamped branch.
    existing = _carried_by_open_fallback_pr()
    if existing is not None:
        number, branch = existing
        print(f"[4/4] Pending commits are already carried by open fallback "
              f"PR #{number} ({branch}). Not opening a duplicate.")
        return 0

    return _publish_fallback_pr(msg)


if __name__ == "__main__":
    sys.exit(main())
