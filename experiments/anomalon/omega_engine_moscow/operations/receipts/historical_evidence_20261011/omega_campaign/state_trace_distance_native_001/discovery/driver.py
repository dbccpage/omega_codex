"""Bounded witness discovery only. AuthorityEffect: None."""
import json, os
from pathlib import Path
from omega_engine_operations.use_cases.verification.windows_campaign_preflight import Recorder, PreflightError, git, digest
root=Path.cwd()
out=Path(r"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-evidence/state-distance-refusal-discovery-f38234-001")
out.mkdir()
env=dict(os.environ,RUSTUP_TOOLCHAIN="stable-x86_64-pc-windows-msvc",CARGO_PROFILE_DEV_DEBUG="0",CARGO_PROFILE_TEST_DEBUG="0",CARGO_TARGET_DIR=r"C:/Users/a343o/.codex/visualizations/2026/09/01/01a05ec1-d080-7fc1-80cc-4ebdac839985/omega-campaign-build",CARGO_TERM_COLOR="never")
rec=Recorder(out,env)
raw=(root/r"omega_engine/crates_rs/omega_functional/src/distinguishability.rs").read_bytes()
try:
    rec.run("discovery",["cargo","test","--offline","--locked","-j","1","-p","omega_functional","--lib","distinguishability::tests::campaign_difference_refusal_discovery","--","--exact","--nocapture"],root/"omega_engine/crates_rs")
finally:
    (out/"receipt.json").write_text(json.dumps({"authority_effect":"None","source_commit":git(root,"rev-parse","HEAD").decode().strip(),"dirty_probe_sha256":digest(raw),"commands":rec.records,"acceptance_credit":False},indent=2)+"\n",encoding="utf-8")
print((out/"discovery.stdout.log").read_text(encoding="utf-8"))
