"""Host entrypoint for the Woland repository audit census."""

import json

from omega_engine_operating_system.adapters.intelligence_custody.ic_routing import intelligence_path
from omega_engine_woland.runtime import build_repo_wide_auditor


def main() -> int:
    auditor = build_repo_wide_auditor()
    report = auditor.run_full_swarm_audit()
    out_md = (
        auditor.repo_root
        / "omega_engine_atlas"
        / "coda_atlas"
        / "repo_wide_coda_lggr_audit_report.md"
    )
    out_md.parent.mkdir(parents=True, exist_ok=True)
    out_md.write_text(auditor.generate_markdown_report(report), encoding="utf-8")
    out_json = (
        intelligence_path(auditor.repo_root, "_intelligence/_woland/runs/repo_wide_audit/audit_census.json")
    )
    out_json.parent.mkdir(parents=True, exist_ok=True)
    out_json.write_text(json.dumps(report.to_dict(), indent=2), encoding="utf-8")
    print(
        f"Files scanned: {report.total_files_scanned}; findings: {len(report.findings)}; verdict: {report.terminal_verdict}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
