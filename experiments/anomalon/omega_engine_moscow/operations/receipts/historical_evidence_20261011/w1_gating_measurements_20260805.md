# W1 gating measurements — branch protection and review-list anti-ABA

**Date:** 2026-08-05 · **AuthorityEffect:** `None` · **Measured at:** `origin/main` `d8b9300cd1`
**Gates:** EPIC-008 §7.4 (open operator decision 4) and the §W1.10 capability table's `UNVERIFIED` row.
**Method:** read-only GitHub API calls. Every command is reproduced below so the result can be
re-derived rather than trusted.

The spec fails closed on both. This document is what unblocks — or does not unblock — each path.

---

## M1 — What branch protection this repository can actually enforce

### Commands

```bash
gh api repos/dbccpage/anomalon --jq '{private, visibility, permissions}'
gh api repos/dbccpage/anomalon/branches/main/protection
gh api repos/dbccpage/anomalon/rulesets
gh api repos/dbccpage/anomalon/rulesets/13621177
gh api repos/dbccpage/anomalon/actions/permissions
gh api repos/dbccpage/anomalon/collaborators
```

### Results

| Probe | Result |
|---|---|
| repository | **private**, owner type `User`, caller has `admin` |
| classic branch protection on `main` | **404 "Branch not protected"** |
| rulesets | **one, id `13621177`, `enforcement: active`** |
| ruleset target | `branch`, condition `ref_name.include = ["~DEFAULT_BRANCH"]` |
| ruleset rules | `deletion`, `non_fast_forward` |
| ruleset `bypass_actors` | **`[]` — empty. Nobody bypasses, including the admin.** |
| GitHub Actions | `enabled: false` |
| collaborators | **1** (`dbccpage`, `push: true`, `admin: true`) |
| pending invitations | **0** |

**The classic-protection 404 is not the whole story.** `v001`–`v010` of the spec assumed protection
was unavailable because Actions is disabled and the repo is private on a free plan. A *ruleset* is
active and enforcing, which is a different mechanism and was never probed.

### Verdict against §W1.5's six criteria

| # | Criterion | Status |
|---|---|---|
| 1 | `main` protected: no direct push, no force-push, no deletion | **PARTIAL.** Force-push and deletion are **ENFORCED, with zero bypass actors.** Direct push is **NOT** restricted — the ruleset carries no `pull_request` rule. |
| 2 | Exactly one identity may update `main`; agents topic-branch-only | **NOT ENFORCEABLE.** One collaborator exists and it holds `push`. There is no second identity to separate. |
| 3 | Lander identity absent from authoring worktrees | **NOT ENFORCEABLE today**, for the same reason. |
| 4 | Every update attempt recorded with actor, base, candidate, outcome | **Lander-side.** Not dependent on GitHub; W1 implements it. |
| 5 | Reviews and receipts bind `sealed_commit_sha` | **Lander-side.** |
| 6 | Shared checkout read-only to agents | **Lander-side.** |

### The consequence that matters most, and it is an upgrade

§W1.10's capability table justifies the **append-only tip-SHA** revision mechanism by citing §W1.5's
prohibition on force-pushing. In `v010` that was *a rule the specification asserted about itself*.

It is now **measured**: `non_fast_forward` is active on `~DEFAULT_BRANCH` with an empty
`bypass_actors` list. A `git revert` therefore cannot restore an earlier tip SHA, because restoring one
requires a non-fast-forward update that the ruleset refuses for every actor.

> **The tip-SHA anti-ABA mechanism is GUARANTEED by an enforced repository rule, not by a
> self-referential claim.** Policy and council sources stored in git under this ruleset qualify.

That is the strongest single result here, and it was obtained only because the probe went past the
404 instead of stopping at it.

### What W1 must therefore do differently

- **Do not claim criterion 1 in full.** Direct push to `main` is permitted by the repository today. The
  lander's exclusivity is a *convention* until a `pull_request` rule exists, and W1 must say so where
  it currently says "protected".
- **Criteria 2 and 3 are blocked on a second identity**, not on configuration. A GitHub App or machine
  user is the smallest thing that unblocks them.
- **Criterion 5's status-check variant is impossible**: Actions is disabled repository-wide, so no
  check can be required or reported.

---

## M2 — Whether GitHub's review list is an anti-ABA source

The §W1.10 capability table marks this **UNVERIFIED**, and `v010` states that an `UNVERIFIED`
mechanism is treated as absent, fail-closed.

### The question

Across an `approve → dismiss → approve` cycle on one commit, does the observable review state change
in a way that a second collection can detect? If a dismissal-then-re-approval returns the observable
set to a previously-held value, the double collection admits a false cut (EPIC-008 §W1.10, ABA).

### Commands

```bash
for n in $(gh pr list --state merged --limit 30 --json number --jq '.[].number'); do
  gh api "repos/dbccpage/anomalon/pulls/$n/reviews" --jq 'length'
done
gh api repos/dbccpage/anomalon/pulls/1915/reviews
gh api repos/dbccpage/anomalon/collaborators --jq 'length'
gh api repos/dbccpage/anomalon/invitations --jq 'length'
```

### Results

| Probe | Result |
|---|---|
| reviews across the last 30 merged PRs | **zero, on every one** |
| reviews on PR #1915 | `[]` |
| collaborators | **1** |
| pending invitations | **0** |

### Verdict: UNMEASURABLE on this repository, not merely unmeasured

This is a stronger and more useful result than "we did not get to it".

GitHub does not permit a pull request's author to approve it. With exactly one collaborator, **every**
PR in this repository is authored by the only identity that could review it. An
`approve → dismiss → approve` cycle therefore **cannot be produced here at all** — not as a test, not
by accident, and not in production. The repository has in fact never carried a single review.

> **The `GitHubReview` authorization path is refused, and will remain refused until a second
> collaborator identity exists.** This is the fail-closed rule operating exactly as intended: the
> mechanism is absent, so no cut may be admitted over it.

### What W1 must therefore do differently

- **Build the `OperatorSignature` path only.** It is not the fallback; it is the *only* live
  authorization path on this repository. The `GitHubReview` variant is specified and implemented as a
  refusal until M2 can be re-run against a two-identity repository.
- **This is a scope reduction decided by measurement**, and it removes the dependency on the one
  external behaviour the spec could not verify.
- Re-run M2 when a second identity is added. The receipt is dated and names the commands, so the re-run
  is mechanical.

---

## Summary

| Gate | Verdict | Effect on W1 |
|---|---|---|
| §7.4 branch protection | **Partially enforceable.** Force-push and deletion enforced with zero bypass; direct push unrestricted; identity separation blocked on a second account; status checks impossible (Actions disabled) | §W1.5 criterion 1 must be narrowed; 2 and 3 deferred with a named unblocker |
| §W1.10 tip-SHA anti-ABA | **GUARANTEED — upgraded from asserted to measured** | Policy and council git sources qualify; the double collection is sound over them |
| §W1.10 GitHub review list | **UNMEASURABLE here** — one collaborator, self-approval prohibited | `GitHubReview` path implemented as a refusal; `OperatorSignature` is the only live path |

**Net:** W1 proceeds, with a smaller and better-founded surface than `v010` assumed. One assumption
was wrong in the repository's favour (the ruleset), one external dependency is eliminated rather than
assumed (the review path), and the anti-ABA guarantee that the whole cut mechanism rests on is now
measured rather than self-asserted.

`AuthorityEffect: None` — this records measurements. It promotes nothing.
