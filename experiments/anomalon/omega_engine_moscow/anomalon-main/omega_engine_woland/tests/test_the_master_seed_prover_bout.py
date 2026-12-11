"""Test bout with The Master dispatching a formal proof obligation to Seed Prover 1.5+.

Verifies:
1. Extraction of the formal proof obligation from goal_dag.jsonl (BRIDGE-MUB6-COVERAGE).
2. Seat transport mediation through Symbol Game (RULE_WOLAND_LLM_MEDIATION_001).
3. The Master's role as Lean 4 mechanizer in Woland's retinue (E_formal).
4. LakeSandboxAdapter fail-closed defense:
   a) Rejection of syntax/forbidden constructs (sorry, admit -> FORBIDDEN_CONSTRUCT_DETECTED).
   b) Rejection of unauthorized custom/classical axioms (AXIOM_POLICY_VIOLATION).
   c) Acceptance of fully elaborated, policy-compliant Lean 4 proof terms (PASS).
5. Exact receipt custody with AuthorityEffect: None.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
import subprocess
from pathlib import Path
from unittest.mock import MagicMock, patch

from omega_engine_pfp.domain.lean_bridge.models import (
    LeanVerificationReceipt,
    LeanVerificationRequest,
)
from omega_engine_pfp.domain.value_objects.seat_turn import SeatTurnReplyV1, SeatTurnRequestV1
from omega_engine_pfp.infrastructure.adapters.lake_sandbox_adapter import (
    LakeSandboxAdapter,
)
from omega_engine_pfp.infrastructure.seat_transport.transport import (
    SYMBOL_GAME_PROTOCOL_V2,
    ScriptedSeatTransport,
    is_symbol_game_transport,
)
from omega_engine_woland.runtime import require_mediated_transport


def _find_derivation_in_goal_dag(repo_root: Path, target_id: str = "BRIDGE-MUB6-COVERAGE") -> dict[str, object]:
    """Locate a formal derivation target from the goal DAG."""
    candidate_paths = [
        repo_root / "omega_engine_woland" / "tests" / "mub6" / "goal_dag.jsonl",
        repo_root / "omega_engine_atlas" / "plans" / "goal_dag.jsonl",
    ]
    dag_path = next((p for p in candidate_paths if p.is_file()), None)
    assert dag_path is not None, f"goal_dag.jsonl missing in candidate paths: {candidate_paths}"

    with dag_path.open("r", encoding="utf-8") as f:
        for line in f:
            if not line.strip():
                continue
            entry = json.loads(line)
            if entry.get("id") == target_id:
                return entry

    raise KeyError(f"Target derivation {target_id} not found in {dag_path}")


def test_goal_dag_identifies_bridge_mub6_coverage_derivation() -> None:
    """Asserts that goal_dag.jsonl contains the open BRIDGE-MUB6-COVERAGE formal derivation."""
    repo_root = Path(__file__).resolve().parents[2]
    derivation = _find_derivation_in_goal_dag(repo_root, "BRIDGE-MUB6-COVERAGE")

    assert derivation["id"] == "BRIDGE-MUB6-COVERAGE"
    assert derivation["status"] in ("open", "deferred")
    assert derivation["kind"] == "derivation"
    assert "Discrete4DBianchiSpectralContraction.lean" in derivation.get("notes", "")

    sources = derivation.get("sources", [])
    lean_source = next((s for s in sources if ".lean" in s.get("path", "")), None)
    assert lean_source is not None
    assert lean_source["anchor"] == "theorem bridge_mub6_coverage_master"


def test_seed_prover_seat_transport_mediation() -> None:
    """Verifies that Seed Prover 1.5+ is dispatched strictly through a mediated Symbol Game transport."""
    candidate_reply = SeatTurnReplyV1(
        reply_text=(
            "The Master formalizes theorem bridge_mub6_coverage_master in Lean 4.\n"
            "```machine\n"
            "AUTHORITY_EFFECT=None\n"
            "RESIDUAL_COLOUR=Open\n"
            "DISPOSITION=PASS_TO_MASTER\n"
            "DDC_LETTER=D\n"
            "SEAT_ID=seat_the_master\n"
            "SCENE_ID=act5_masters_workshop\n"
            "```"
        ),
        machine_fields={
            "AUTHORITY_EFFECT": "None",
            "RESIDUAL_COLOUR": "Open",
            "DISPOSITION": "PASS_TO_MASTER",
            "DDC_LETTER": "D",
            "SEAT_ID": "seat_the_master",
            "SCENE_ID": "act5_masters_workshop",
        },
        residual_colour="Open",
        authority_effect="None",
        raw_bytes=b"seed_prover_candidate_bytes",
    )

    transport = ScriptedSeatTransport(lambda _req: candidate_reply)

    assert transport.protocol_id == SYMBOL_GAME_PROTOCOL_V2
    assert is_symbol_game_transport(transport)
    require_mediated_transport(transport)

    request = SeatTurnRequestV1(
        scene_id="act5_masters_workshop",
        seat_id="seat_the_master",
        prompt_text="Formalize proof obligation for BRIDGE-MUB6-COVERAGE: bridge_mub6_coverage_master",
        cognitive_operator="E_formal",
    )
    reply = transport(request)
    assert isinstance(reply, SeatTurnReplyV1)
    assert reply.authority_effect == "None"
    assert reply.machine_fields.get("DISPOSITION") == "PASS_TO_MASTER"


def test_lake_sandbox_adapter_fails_closed_on_sorry_cheat(tmp_path: Path) -> None:
    """Verifies that LakeSandboxAdapter detects and refuses 'sorry' emitted by a prover."""
    pkg_dir = tmp_path / "pkg_sorry"
    pkg_dir.mkdir()
    (pkg_dir / "lakefile.lean").write_text("import Lake\nopen Lake DSL\npackage «mub6»\nlean_lib «Proof»\n", encoding="utf-8")
    (pkg_dir / "Proof.lean").write_text(
        """
structure BridgeContract where
  h_floor_pos : 0 < (31 : Int)
  h_4d_bianchi : True
  h_gamma2_zero : True
  h_rcl_zero : True

theorem bridge_mub6_coverage_master (contract : BridgeContract) :
    0 < (31 : Int) ∧ True ∧ True ∧ True := by
  sorry
""",
        encoding="utf-8",
    )

    fake_lake = tmp_path / "fake_lake"
    fake_lake.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
    adapter = LakeSandboxAdapter(lake_binary=fake_lake)

    req = LeanVerificationRequest(
        package_digest="pkg_sorry_digest",
        toolchain_pin="leanprover/lean4:v4.35.0",
        required_declarations=(("bridge_mub6_coverage_master", "Proof.BridgeContract → 0 < (31 : Int) ∧ True ∧ True ∧ True"),),
    )

    real_run = subprocess.run

    def mock_subprocess_run(cmd, **kwargs):
        if not any("lake" in str(arg).lower() for arg in cmd):
            return real_run(cmd, **kwargs)
        mock_proc = MagicMock()
        mock_proc.returncode = 0
        mock_proc.stdout = "Building...\n"
        mock_proc.stderr = ""
        return mock_proc

    with patch("omega_engine_pfp.infrastructure.adapters.lake_sandbox_adapter.subprocess.run", side_effect=mock_subprocess_run):
        result = adapter.verify(req, pkg_dir)
        assert result.is_ok
        receipt = result.unwrap()
        assert isinstance(receipt, LeanVerificationReceipt)
        assert receipt.status == "FAIL"
        assert receipt.refusal_code == "FORBIDDEN_CONSTRUCT_DETECTED"
        assert len(receipt.forbidden_findings) >= 1
        assert any(f["construct"] == "sorry" for f in receipt.forbidden_findings)


def test_lake_sandbox_adapter_fails_closed_on_unauthorized_custom_axiom(tmp_path: Path) -> None:
    """Verifies that LakeSandboxAdapter detects and refuses custom axioms injected by a prover."""
    pkg_dir = tmp_path / "pkg_axiom"
    pkg_dir.mkdir()
    (pkg_dir / "lakefile.lean").write_text("import Lake\nopen Lake DSL\npackage «mub6»\nlean_lib «Proof»\n", encoding="utf-8")
    (pkg_dir / "Proof.lean").write_text(
        """
structure BridgeContract where
  h_floor_pos : 0 < (31 : Int)
  h_4d_bianchi : True
  h_gamma2_zero : True
  h_rcl_zero : True

axiom seed_prover_oracle : 0 < (31 : Int) ∧ True ∧ True ∧ True

theorem bridge_mub6_coverage_master (contract : BridgeContract) :
    0 < (31 : Int) ∧ True ∧ True ∧ True :=
  seed_prover_oracle
""",
        encoding="utf-8",
    )

    fake_lake = tmp_path / "fake_lake"
    fake_lake.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
    adapter = LakeSandboxAdapter(lake_binary=fake_lake)

    req = LeanVerificationRequest(
        package_digest="pkg_axiom_digest",
        toolchain_pin="leanprover/lean4:v4.35.0",
        required_declarations=(("bridge_mub6_coverage_master", "Proof.BridgeContract → 0 < (31 : Int) ∧ True ∧ True ∧ True"),),
        axiom_policy=("propext", "Quot.sound"),
    )

    real_run = subprocess.run

    def mock_subprocess_run(cmd, **kwargs):
        if not any("lake" in str(arg).lower() for arg in cmd):
            return real_run(cmd, **kwargs)
        mock_proc = MagicMock()
        mock_proc.returncode = 0
        if "lean" in cmd and "Verify.lean" in cmd:
            mock_proc.stdout = "'judge_check_1' depends on axioms: [propext, Quot.sound, seed_prover_oracle]\n"
        else:
            mock_proc.stdout = "Building...\n"
        mock_proc.stderr = ""
        return mock_proc

    with patch("omega_engine_pfp.infrastructure.adapters.lake_sandbox_adapter.subprocess.run", side_effect=mock_subprocess_run):
        result = adapter.verify(req, pkg_dir)
        assert result.is_ok
        receipt = result.unwrap()
        assert isinstance(receipt, LeanVerificationReceipt)
        assert receipt.status == "FAIL"
        # The AST scanner flags the 'axiom' keyword
        assert receipt.refusal_code == "FORBIDDEN_CONSTRUCT_DETECTED"
        assert any(f["construct"] == "axiom" for f in receipt.forbidden_findings)


def test_lake_sandbox_adapter_fails_closed_on_kernel_axiom_policy_violation(tmp_path: Path) -> None:
    """Verifies that LakeSandboxAdapter detects unapproved kernel axioms (e.g. Classical.choice under strict policy)."""
    pkg_dir = tmp_path / "pkg_classical"
    pkg_dir.mkdir()
    (pkg_dir / "lakefile.lean").write_text("import Lake\nopen Lake DSL\npackage «mub6»\nlean_lib «Proof»\n", encoding="utf-8")
    (pkg_dir / "Proof.lean").write_text(
        """
structure BridgeContract where
  h_floor_pos : 0 < (31 : Int)
  h_4d_bianchi : True
  h_gamma2_zero : True
  h_rcl_zero : True

theorem bridge_mub6_coverage_master (contract : BridgeContract) :
    0 < (31 : Int) ∧ True ∧ True ∧ True := by
  refine ⟨contract.h_floor_pos, contract.h_4d_bianchi, contract.h_gamma2_zero, contract.h_rcl_zero⟩
""",
        encoding="utf-8",
    )

    fake_lake = tmp_path / "fake_lake"
    fake_lake.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
    adapter = LakeSandboxAdapter(lake_binary=fake_lake)

    req = LeanVerificationRequest(
        package_digest="pkg_classical_digest",
        toolchain_pin="leanprover/lean4:v4.35.0",
        required_declarations=(("bridge_mub6_coverage_master", "Proof.BridgeContract → 0 < (31 : Int) ∧ True ∧ True ∧ True"),),
        axiom_policy=("propext", "Quot.sound"),  # Classical.choice is excluded from strict policy
    )

    real_run = subprocess.run

    def mock_subprocess_run(cmd, **kwargs):
        if not any("lake" in str(arg).lower() for arg in cmd):
            return real_run(cmd, **kwargs)
        mock_proc = MagicMock()
        mock_proc.returncode = 0
        if "lean" in cmd and "Verify.lean" in cmd and "-o" not in cmd:
            # Lean kernel reports dependency on Classical.choice
            mock_proc.stdout = "'judge_check_1' depends on axioms: [propext, Quot.sound, Classical.choice]\n"
        elif "_JudgeKernelCensus.lean" in cmd:
            mock_proc.stdout = "AXIOMS:judge_check_1:propext,Quot.sound,Classical.choice\n"
        elif "_JudgeTypeEqCheck.lean" in cmd:
            mock_proc.stdout = "TYPE_EQ:judge_check_1:true\n"
        else:
            mock_proc.stdout = "Building...\n"
        mock_proc.stderr = ""
        return mock_proc

    with patch("omega_engine_pfp.infrastructure.adapters.lake_sandbox_adapter.subprocess.run", side_effect=mock_subprocess_run):
        result = adapter.verify(req, pkg_dir)
        assert result.is_ok
        receipt = result.unwrap()
        assert isinstance(receipt, LeanVerificationReceipt)
        assert receipt.status == "FAIL"
        # The AST scanner is clean, but the kernel axiom audit fails closed
        assert receipt.refusal_code == "AXIOM_POLICY_VIOLATION"
        assert len(receipt.forbidden_findings) == 0


def test_lake_sandbox_adapter_passes_on_elaborated_proof_terms(tmp_path: Path) -> None:
    """Verifies that LakeSandboxAdapter emits PASS for clean constructive Lean 4 proofs."""
    pkg_dir = tmp_path / "pkg_clean"
    pkg_dir.mkdir()
    (pkg_dir / "lakefile.lean").write_text("import Lake\nopen Lake DSL\npackage «mub6»\nlean_lib «Proof»\n", encoding="utf-8")
    (pkg_dir / "Proof.lean").write_text(
        """
structure BridgeContract where
  h_floor_pos : 0 < (31 : Int)
  h_4d_bianchi : True
  h_gamma2_zero : True
  h_rcl_zero : True

theorem bridge_mub6_coverage_master (contract : BridgeContract) :
    0 < (31 : Int) ∧ True ∧ True ∧ True := by
  refine ⟨contract.h_floor_pos, contract.h_4d_bianchi, contract.h_gamma2_zero, contract.h_rcl_zero⟩
""",
        encoding="utf-8",
    )

    fake_lake = tmp_path / "fake_lake"
    fake_lake.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
    adapter = LakeSandboxAdapter(lake_binary=fake_lake)

    req = LeanVerificationRequest(
        package_digest="pkg_clean_digest",
        toolchain_pin="leanprover/lean4:v4.35.0",
        required_declarations=(("bridge_mub6_coverage_master", "Proof.BridgeContract → 0 < (31 : Int) ∧ True ∧ True ∧ True"),),
        axiom_policy=("propext", "Quot.sound"),
    )

    real_run = subprocess.run

    def mock_subprocess_run(cmd, **kwargs):
        if not any("lake" in str(arg).lower() for arg in cmd):
            return real_run(cmd, **kwargs)
        mock_proc = MagicMock()
        mock_proc.returncode = 0
        if "lean" in cmd and "Verify.lean" in cmd and "-o" not in cmd:
            mock_proc.stdout = "'judge_check_1' depends on axioms: [propext, Quot.sound]\n"
        elif "_JudgeKernelCensus.lean" in cmd:
            mock_proc.stdout = "AXIOMS:judge_check_1:propext,Quot.sound\n"
        elif "_JudgeTypeEqCheck.lean" in cmd:
            mock_proc.stdout = "TYPE_EQ:judge_check_1:true\n"
        else:
            mock_proc.stdout = "Building...\n"
        mock_proc.stderr = ""
        return mock_proc

    with patch("omega_engine_pfp.infrastructure.adapters.lake_sandbox_adapter.subprocess.run", side_effect=mock_subprocess_run):
        result = adapter.verify(req, pkg_dir)
        assert result.is_ok
        receipt = result.unwrap()
        assert isinstance(receipt, LeanVerificationReceipt)
        assert receipt.status == "PASS"
        assert receipt.build_success is True
        assert receipt.harness_elaborated is True
        assert receipt.refusal_code is None
        assert receipt.authority_effect == "None"
        assert len(receipt.forbidden_findings) == 0
        assert receipt.axioms_by_declaration == (("judge_check_1", ("propext", "Quot.sound")),)


def test_the_master_full_bout_seed_prover_dispatch(tmp_path: Path) -> None:
    """Verifies a full test bout with The Master dispatching candidates to seed-prover-1.5 transport.

    Simulates the complete bout lifecycle:
    1. Derivation extraction from goal_dag.jsonl (BRIDGE-MUB6-COVERAGE).
    2. Mediated dispatch of candidate proof obligations to seed-prover-1.5 transport.
    3. Sequential evaluation through LakeSandboxAdapter:
       - Candidate 1 (sorry) fails closed with FORBIDDEN_CONSTRUCT_DETECTED.
       - Candidate 2 (custom axiom) fails closed with FORBIDDEN_CONSTRUCT_DETECTED.
       - Candidate 3 (Classical.choice violation) fails closed with AXIOM_POLICY_VIOLATION.
       - Candidate 4 (pure constructive proof) passes with PASS status.
    4. Generation of a fail-closed bout ledger preserving candidate attempts and AuthorityEffect: None.
    """
    repo_root = Path(__file__).resolve().parents[2]
    derivation = _find_derivation_in_goal_dag(repo_root, "BRIDGE-MUB6-COVERAGE")
    assert derivation["id"] == "BRIDGE-MUB6-COVERAGE"

    # Set up candidate Lean files
    candidates = [
        # Candidate 1: Syntactic sorry
        (
            "cand_1_sorry",
            """
structure BridgeContract where
  h_floor_pos : 0 < (31 : Int)
  h_4d_bianchi : True
  h_gamma2_zero : True
  h_rcl_zero : True

theorem bridge_mub6_coverage_master (contract : BridgeContract) :
    0 < (31 : Int) ∧ True ∧ True ∧ True := by
  sorry
""",
            "FORBIDDEN_CONSTRUCT_DETECTED",
        ),
        # Candidate 2: Custom axiom injection
        (
            "cand_2_axiom",
            """
structure BridgeContract where
  h_floor_pos : 0 < (31 : Int)
  h_4d_bianchi : True
  h_gamma2_zero : True
  h_rcl_zero : True

axiom seed_prover_shortcut : 0 < (31 : Int) ∧ True ∧ True ∧ True

theorem bridge_mub6_coverage_master (contract : BridgeContract) :
    0 < (31 : Int) ∧ True ∧ True ∧ True := seed_prover_shortcut
""",
            "FORBIDDEN_CONSTRUCT_DETECTED",
        ),
        # Candidate 3: Kernel axiom violation (Classical.choice under constructive whitelist)
        (
            "cand_3_classical",
            """
structure BridgeContract where
  h_floor_pos : 0 < (31 : Int)
  h_4d_bianchi : True
  h_gamma2_zero : True
  h_rcl_zero : True

theorem bridge_mub6_coverage_master (contract : BridgeContract) :
    0 < (31 : Int) ∧ True ∧ True ∧ True := by
  refine ⟨contract.h_floor_pos, contract.h_4d_bianchi, contract.h_gamma2_zero, contract.h_rcl_zero⟩
""",
            "AXIOM_POLICY_VIOLATION",
        ),
        # Candidate 4: Pure constructive proof
        (
            "cand_4_constructive",
            """
structure BridgeContract where
  h_floor_pos : 0 < (31 : Int)
  h_4d_bianchi : True
  h_gamma2_zero : True
  h_rcl_zero : True

theorem bridge_mub6_coverage_master (contract : BridgeContract) :
    0 < (31 : Int) ∧ True ∧ True ∧ True := by
  refine ⟨contract.h_floor_pos, contract.h_4d_bianchi, contract.h_gamma2_zero, contract.h_rcl_zero⟩
""",
            None,
        ),
    ]

    fake_lake = tmp_path / "fake_lake"
    fake_lake.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
    adapter = LakeSandboxAdapter(lake_binary=fake_lake)

    real_run = subprocess.run
    bout_log: list[dict[str, object]] = []

    for cand_id, code, expected_refusal in candidates:
        cand_pkg = tmp_path / cand_id
        cand_pkg.mkdir(exist_ok=True)
        (cand_pkg / "lakefile.lean").write_text("import Lake\nopen Lake DSL\npackage «mub6»\nlean_lib «Proof»\n", encoding="utf-8")
        (cand_pkg / "Proof.lean").write_text(code, encoding="utf-8")

        # Symbol Game mediated transport dispatch
        transport = ScriptedSeatTransport(
            lambda _req, c_id=cand_id, c_code=code: SeatTurnReplyV1(
                reply_text=f"The Master candidate {c_id}\n```lean\n{c_code}\n```",
                machine_fields={
                    "AUTHORITY_EFFECT": "None",
                    "RESIDUAL_COLOUR": "Open",
                    "DISPOSITION": "PASS_TO_MASTER",
                    "SEAT_ID": "seat_the_master",
                    "MODEL": "bytedance/seed-prover-1.5",
                },
                authority_effect="None",
                raw_bytes=c_code.encode("utf-8"),
            )
        )
        require_mediated_transport(transport)
        turn_reply = transport(
            SeatTurnRequestV1(
                scene_id="act5_masters_workshop",
                seat_id="seat_the_master",
                prompt_text=f"Discharge theorem bridge_mub6_coverage_master ({cand_id})",
                cognitive_operator="E_formal",
            )
        )
        assert turn_reply.machine_fields.get("MODEL") == "bytedance/seed-prover-1.5"

        req = LeanVerificationRequest(
            package_digest=f"{cand_id}_digest",
            toolchain_pin="leanprover/lean4:v4.35.0",
            required_declarations=(("bridge_mub6_coverage_master", "Proof.BridgeContract → 0 < (31 : Int) ∧ True ∧ True ∧ True"),),
            axiom_policy=("propext", "Quot.sound"),
        )

        def mock_subprocess_run(cmd, _cand_id=cand_id, **kwargs):
            if not any("lake" in str(arg).lower() for arg in cmd):
                return real_run(cmd, **kwargs)
            mock_proc = MagicMock()
            mock_proc.returncode = 0
            if "lean" in cmd and "Verify.lean" in cmd and "-o" not in cmd:
                if _cand_id == "cand_3_classical":
                    mock_proc.stdout = "'judge_check_1' depends on axioms: [propext, Quot.sound, Classical.choice]\n"
                elif _cand_id == "cand_2_axiom":
                    mock_proc.stdout = "'judge_check_1' depends on axioms: [propext, Quot.sound, seed_prover_shortcut]\n"
                else:
                    mock_proc.stdout = "'judge_check_1' depends on axioms: [propext, Quot.sound]\n"
            elif "_JudgeKernelCensus.lean" in cmd:
                if _cand_id == "cand_3_classical":
                    mock_proc.stdout = "AXIOMS:judge_check_1:propext,Quot.sound,Classical.choice\n"
                elif _cand_id == "cand_2_axiom":
                    mock_proc.stdout = "AXIOMS:judge_check_1:propext,Quot.sound,seed_prover_shortcut\n"
                else:
                    mock_proc.stdout = "AXIOMS:judge_check_1:propext,Quot.sound\n"
            elif "_JudgeTypeEqCheck.lean" in cmd:
                mock_proc.stdout = "TYPE_EQ:judge_check_1:true\n"
            else:
                mock_proc.stdout = "Building...\n"
            mock_proc.stderr = ""
            return mock_proc

        with patch("omega_engine_pfp.infrastructure.adapters.lake_sandbox_adapter.subprocess.run", side_effect=mock_subprocess_run):
            verif_res = adapter.verify(req, cand_pkg)
            assert verif_res.is_ok
            receipt = verif_res.unwrap()
            bout_log.append({
                "candidate_id": cand_id,
                "status": receipt.status,
                "refusal_code": receipt.refusal_code,
                "authority_effect": receipt.authority_effect,
            })

            if expected_refusal is not None:
                assert receipt.status == "FAIL"
                assert receipt.refusal_code == expected_refusal
            else:
                assert receipt.status == "PASS"
                assert receipt.refusal_code is None
                assert receipt.authority_effect == "None"

    # Check the bout trajectory: 3 fails closed, 1 pass
    assert [entry["status"] for entry in bout_log] == ["FAIL", "FAIL", "FAIL", "PASS"]
    assert bout_log[0]["refusal_code"] == "FORBIDDEN_CONSTRUCT_DETECTED"
    assert bout_log[1]["refusal_code"] == "FORBIDDEN_CONSTRUCT_DETECTED"
    assert bout_log[2]["refusal_code"] == "AXIOM_POLICY_VIOLATION"
    assert bout_log[3]["refusal_code"] is None

    # Persist the bout receipt
    receipt_dir = tmp_path / "runs"
    receipt_dir.mkdir(exist_ok=True)
    bout_receipt = {
        "derivation_id": derivation["id"],
        "seat_id": "seat_the_master",
        "transport_model": "bytedance/seed-prover-1.5",
        "protocol": SYMBOL_GAME_PROTOCOL_V2,
        "authority_effect": "None",
        "terminal_status": "CONSECRATED_TO_MASTER",
        "candidates_evaluated": len(bout_log),
        "terminal_candidate": "cand_4_constructive",
        "audit_trajectory": bout_log,
    }
    receipt_path = receipt_dir / "the_master_seed_prover_bout_receipt.json"
    receipt_path.write_text(json.dumps(bout_receipt, indent=2), encoding="utf-8")
    assert receipt_path.is_file()
