"""Model-level negative tests for EPIC-OE-CONTROL-002.

These tests pin small decision functions used by the proposed concurrency and
disposal protocol. They do not integration-test Git itself.
"""


def validate_pathspec_allowlist(staged_files: list[str], allowlist: list[str]) -> bool:
    """Return False if a staged file falls outside the declared path prefixes."""
    return all(
        any(path.startswith(prefix) for prefix in allowlist) for path in staged_files
    )


def validate_head_agreement(inspected_head_sha: str, expected_head_sha: str) -> bool:
    """Require an exact 40-hex-character head binding."""
    if len(inspected_head_sha) != 40 or len(expected_head_sha) != 40:
        return False
    try:
        int(inspected_head_sha, 16)
        int(expected_head_sha, 16)
    except ValueError:
        return False
    return inspected_head_sha == expected_head_sha


def validate_no_unique_patch(cherry_lines: list[str]) -> bool:
    """Require `git cherry` to report no '+' patch absent from origin/main."""
    return not any(line.lstrip().startswith("+") for line in cherry_lines)


def validate_worktree_clean_before_removal(has_untracked_or_dirty: bool) -> bool:
    """Dirty state fails the non-force worktree-removal precondition."""
    return not has_untracked_or_dirty


def test_refuse_unexpected_staged_file_contamination():
    allowlist = ["omega_engine/omega_engine_product_planning_office/_master_documents/"]
    staged = [
        "omega_engine/omega_engine_product_planning_office/_master_documents/epic_oe_control_002_concurrency_isolation_plan.md",
        "omega_engine_operations/infrastructure/cicd/local_ci_host.py",
    ]
    assert validate_pathspec_allowlist(staged, allowlist) is False


def test_allow_valid_staged_pathspec():
    allowlist = ["omega_engine/omega_engine_product_planning_office/_master_documents/"]
    staged = [
        "omega_engine/omega_engine_product_planning_office/_master_documents/epic_oe_control_002_concurrency_isolation_plan.md"
    ]
    assert validate_pathspec_allowlist(staged, allowlist) is True


def test_refuse_stale_head():
    inspected_sha = "1" * 40
    expected_sha = "2" * 40
    assert validate_head_agreement(inspected_sha, expected_sha) is False


def test_refuse_malformed_head():
    assert validate_head_agreement("z" * 40, "z" * 40) is False
    assert validate_head_agreement("a" * 39, "a" * 39) is False


def test_allow_matching_head():
    sha = "45de0f1b3e280dd9d7df177c4c671f2e74223d32"
    assert validate_head_agreement(sha, sha) is True


def test_refuse_branch_with_unique_patch():
    assert (
        validate_no_unique_patch(["- aaaaa old-equivalent", "+ bbbbb still-unique"])
        is False
    )


def test_allow_branch_with_only_upstream_equivalent_patches():
    assert (
        validate_no_unique_patch(
            ["- aaaaa squash-equivalent", "- bbbbb already-upstream"]
        )
        is True
    )


def test_allow_empty_branch_delta():
    assert validate_no_unique_patch([]) is True


def test_refuse_dirty_worktree_removal():
    assert validate_worktree_clean_before_removal(has_untracked_or_dirty=True) is False


def test_allow_clean_worktree_removal():
    assert validate_worktree_clean_before_removal(has_untracked_or_dirty=False) is True
