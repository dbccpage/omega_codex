"""Structural and parity tests for CircleCI, Docker, and executive brief files."""

from __future__ import annotations

import re
from pathlib import Path

import yaml

REPO_ROOT = Path(__file__).resolve().parents[5]


def test_circleci_config_structure_and_canonical_gates() -> None:
    cfg_path = REPO_ROOT / ".circleci" / "config.yml"
    assert cfg_path.is_file(), ".circleci/config.yml is missing"
    raw = cfg_path.read_text(encoding="utf-8")
    data = yaml.safe_load(raw)
    assert isinstance(data, dict)
    assert data.get("version") == 2.1

    expected_jobs = {
        "governance-and-anti-slop",
        "web-product-gate",
        "engine-rust-gate",
        "docker-build-and-smoke",
        "executive-release-packet",
        "record-human-promotion-receipt",
    }
    jobs = data.get("jobs", {})
    assert expected_jobs.issubset(set(jobs)), f"missing jobs: {expected_jobs - set(jobs)}"

    gov_steps = jobs["governance-and-anti-slop"]["steps"]
    assert not any(isinstance(step, dict) and "store_test_results" in step for step in gov_steps), (
        "governance-and-anti-slop must not duplicate store_test_results when test-suites.yml enables options.store-test-results"
    )

    smoke_steps = jobs["docker-build-and-smoke"]["steps"]
    assert any(
        isinstance(step, dict)
        and step.get("setup_remote_docker", {}).get("docker_layer_caching") is False
        for step in smoke_steps
    ), "setup_remote_docker must disable DLC to stay compatible with free-tier plans"

    wf = data["workflows"]["anomalon-ci-cd"]["jobs"]
    approval_entries = [
        entry["human-prod-approval"]
        for entry in wf
        if isinstance(entry, dict) and "human-prod-approval" in entry
    ]
    assert len(approval_entries) == 1
    assert approval_entries[0]["type"] == "approval"
    assert approval_entries[0]["filters"]["branches"]["only"] == ["main"]

    assert 'circleci testsuite run "governance-cicd-tests"' in raw
    assert "mkdir -p artifacts/junit scratch" in raw
    assert "cargo fmt --manifest-path omega_engine/crates_rs/Cargo.toml --all --check" not in raw
    assert "rustfmt --check --edition 2021" in raw
    assert "sprint_gate_verifier" in raw
    assert "pr_fast_gate" in raw
    assert "check_host_parity.py" in raw
    assert "validate_operad.py" in raw
    assert "rule_gate.py" in raw
    assert re.search(r"(?<!\\)<<(?!\s*(?:parameters|pipeline|matrix)\.)", raw) is None, (
        "CircleCI config v2.1+ forbids unescaped '<<' heredoc tokens"
    )


def test_circleci_smarter_testing_suite_config(tmp_path: Path) -> None:
    import shlex
    import subprocess
    import sys

    suites_path = REPO_ROOT / ".circleci" / "test-suites.yml"
    assert suites_path.is_file(), ".circleci/test-suites.yml is missing"
    suite = yaml.safe_load(suites_path.read_text(encoding="utf-8"))
    assert isinstance(suite, dict)
    assert suite.get("name") == "governance-cicd-tests"

    discover = suite.get("discover")
    run_cmd = suite.get("run")
    assert isinstance(discover, str) and discover.strip()
    assert isinstance(run_cmd, str) and run_cmd.strip()
    assert "Path('scratch').mkdir(parents=True, exist_ok=True)" in run_cmd
    assert "<< outputs.junit >>" in run_cmd
    assert "<< test.atoms >>" in run_cmd
    assert "--override-ini=junit_family=xunit1" in run_cmd

    pre_cmd = shlex.split(run_cmd.split("&&", 1)[0])
    if pre_cmd[0] == "python":
        pre_cmd[0] = sys.executable
    subprocess.run(pre_cmd, cwd=tmp_path, check=True)
    assert (tmp_path / "scratch").is_dir()

    outputs = suite.get("outputs", {})
    assert isinstance(outputs, dict)
    junit_path = outputs.get("junit", "")
    assert isinstance(junit_path, str)
    assert junit_path.startswith("artifacts/") and junit_path.endswith(".xml")

    options = suite.get("options", {})
    assert options.get("store-test-results") is True
    for credit_opt in ("test-impact-analysis", "dynamic-test-splitting", "max-auto-rerun"):
        assert credit_opt not in options, f"{credit_opt} must remain opt-in, not speculatively enabled"

    argv = shlex.split(discover)
    if argv[0] == "python":
        argv[0] = sys.executable
    proc = subprocess.run(argv, cwd=REPO_ROOT, capture_output=True, text=True, check=True)
    discovered = [line.strip() for line in proc.stdout.splitlines() if line.strip()]
    assert len(discovered) >= 2
    for rel_path in discovered:
        assert (REPO_ROOT / rel_path).is_file(), f"discovered test atom missing on disk: {rel_path}"


def test_docker_and_circleci_toolchains_match_repo_pins() -> None:
    rust_pin = (REPO_ROOT / "rust-toolchain.toml").read_text(encoding="utf-8")
    rust_match = re.search(r'channel\s*=\s*"([0-9]+\.[0-9]+\.[0-9]+)"', rust_pin)
    assert rust_match is not None
    rust_ver = rust_match.group(1)

    node_ver = (
        REPO_ROOT / "omega_engine_applications" / "anomalon_web" / ".nvmrc"
    ).read_text(encoding="utf-8").strip()
    assert re.fullmatch(r"[0-9]+\.[0-9]+\.[0-9]+", node_ver)

    circleci_raw = (REPO_ROOT / ".circleci" / "config.yml").read_text(encoding="utf-8")
    engine_df = (REPO_ROOT / "docker" / "Dockerfile.engine").read_text(encoding="utf-8")
    web_df = (REPO_ROOT / "docker" / "Dockerfile.web").read_text(encoding="utf-8")
    ci_df = (REPO_ROOT / "docker" / "Dockerfile.ci").read_text(encoding="utf-8")

    assert f"rust:{rust_ver}" in engine_df
    assert f"cimg/rust:{rust_ver}" in circleci_raw
    assert f"node:{node_ver}" in web_df
    assert f"cimg/node:{node_ver}" in circleci_raw
    assert f"NODE_VERSION={node_ver}" in ci_df


def test_dockerfiles_compose_and_ignore_security_hygiene() -> None:
    for rel in ("docker/Dockerfile.engine", "docker/Dockerfile.web"):
        text = (REPO_ROOT / rel).read_text(encoding="utf-8")
        assert re.search(r"^USER\s+\S+", text, re.M), f"{rel} must drop root with USER"
        assert "HEALTHCHECK " in text, f"{rel} must define HEALTHCHECK"

    engine_df = (REPO_ROOT / "docker" / "Dockerfile.engine").read_text(encoding="utf-8")
    assert "omega_engine_governance/" in engine_df
    assert 'ENTRYPOINT ["/usr/local/bin/omega_symbol_game"]' in engine_df
    assert "pkg-config" in engine_df
    assert "libssl-dev" in engine_df
    assert "libssl3" in engine_df

    web_df = (REPO_ROOT / "docker" / "Dockerfile.web").read_text(encoding="utf-8")
    assert "omega_engine_woland/infrastructure/providers/" in web_df

    compose_raw = (REPO_ROOT / "docker-compose.yml").read_text(encoding="utf-8")
    compose = yaml.safe_load(compose_raw)
    assert {"engine", "web", "postgres"}.issubset(set(compose["services"]))
    assert compose["services"]["postgres"]["profiles"] == ["db"]
    for forbidden in ("sk_live_", "pk_live_", "SUPABASE_SERVICE_ROLE_KEY=eyJ"):
        assert forbidden not in compose_raw

    ignore_lines = {
        line.strip()
        for line in (REPO_ROOT / ".dockerignore").read_text(encoding="utf-8").splitlines()
        if line.strip() and not line.strip().startswith("#")
    }
    for required in (".git", ".env", "**/node_modules", "**/target"):
        assert required in ignore_lines, f".dockerignore missing {required}"


def test_executive_brief_present_and_claim_hygienic() -> None:
    brief = REPO_ROOT / "anomalon/omega_engine/ppo" / "documentation" / "cicd_docker_executive_brief.md"
    assert brief.is_file()
    text = brief.read_text(encoding="utf-8")
    assert "AuthorityEffect:" in text
    assert "``` ext" not in text
    for hype in ("flawless", "perfectly", "mathematically verifies", "true intelligence"):
        assert hype not in text.lower()


def test_repo_mcp_config_portable_and_secret_free() -> None:
    import json

    mcp_path = REPO_ROOT / ".mcp.json"
    assert mcp_path.is_file(), ".mcp.json is missing"
    raw = mcp_path.read_text(encoding="utf-8")
    data = json.loads(raw)
    circleci = data["mcpServers"]["circleci"]
    assert circleci["type"] == "http"
    assert circleci["url"] == "https://mcp.circleci.com/v1/mcp"
    assert "headers" not in circleci
    for forbidden in ("Bearer ", "CIRCLE_TOKEN", "CIRCLECI_TOKEN"):
        assert forbidden not in raw


def test_dockerfile_engine_covers_all_rust_include_assets() -> None:
    engine_df = (REPO_ROOT / "docker" / "Dockerfile.engine").read_text(encoding="utf-8")
    copy_prefixes: list[str] = []
    for line in engine_df.splitlines():
        stripped = line.strip()
        if stripped.startswith("COPY ") and not stripped.startswith("COPY --from="):
            parts = stripped.split()
            if len(parts) >= 3:
                copy_prefixes.append(parts[1].rstrip("/") + "/")

    crates_root = REPO_ROOT / "omega_engine" / "crates_rs"
    missing: list[str] = []
    scanned = 0
    for rs_path in crates_root.rglob("*.rs"):
        if "target" in rs_path.parts:
            continue
        text = rs_path.read_text(encoding="utf-8", errors="replace")
        for match in re.finditer(r'include_(?:bytes|str)!\s*\(\s*"([^"]+)"', text):
            resolved = (rs_path.parent / match.group(1)).resolve()
            rel = resolved.relative_to(REPO_ROOT).as_posix()
            if not rel.startswith("omega_engine/"):
                scanned += 1
                if not any(rel.startswith(prefix) for prefix in copy_prefixes):
                    missing.append(rel)

    assert scanned >= 10, f"expected at least 10 external include assets, found {scanned}"
    assert not missing, f"Dockerfile.engine missing COPY directives for Rust include assets: {sorted(set(missing))}"
