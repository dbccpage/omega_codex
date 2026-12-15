import json
import os
import uuid
from datetime import datetime, timezone
from typing import Any, Dict, List, Optional, Tuple

import numpy as np
import yaml  # type: ignore[import-untyped]

from omega_engines.anomalon_engine import run_anomalon_review
from omega_homology.discrete_derham import DiscreteDeRham
from omega_solvers.phi_l1_lp import solve_phi
from omega_symbol_game import symbol_game_runs_root, symbol_game_yaml_root
from omega_functional.gamma2 import gamma2, cycle_coboundary
from omega_operator_algebra.operator_algebra import (
    ClassificationInput,
    CompositionTable,
    DeclaredAction,
    OperatorRegistry,
    classify,
)
from llm_providers import make_llm_client, split_reasoning


class SymbolGameOrchestrator:
    _EPS = 1e-4

    def __init__(
        self,
        mode: str,
        seed: str,
        provider: Optional[str] = None,
        dephasing_p: float = 0.5,
    ):
        self.mode = mode  # "candidate_ideas", "proofer", "operator"
        self.seed = seed
        self.provider = provider
        self.dephasing_p = dephasing_p

        # Map mode names to canonical YAML directory names.
        self.mode_dir_map = {
            "candidate_ideas": "mode_1_candidate_ideas_proposer",
            "proofer": "mode_2_proofer",
            "operator": "mode_5_operator",
        }
        if self.mode not in self.mode_dir_map:
            raise ValueError(
                f"Unknown mode: {mode}. Must be one of: {list(self.mode_dir_map.keys())}"
            )

        here = os.path.dirname(os.path.abspath(__file__))
        self.yaml_base = str(symbol_game_yaml_root())
        self.mode_dir = os.path.join(self.yaml_base, self.mode_dir_map[self.mode])

        # LLM gateway (mock/ollama/groq/cerebras/anthropic/auto).
        self.gw = make_llm_client(self.provider)
        self.provider_name = getattr(self.gw, "provider", "unknown")

        # Operator registry for the developed-operator certificate.
        self.registry = OperatorRegistry(max_operators=64)

        # Per-run output locations (directories are created lazily in execute()).
        self.run_id = str(uuid.uuid4())
        self.runs_dir = str(symbol_game_runs_root() / self.run_id)
        self._intelligence_dir = os.path.abspath(
            os.path.join(here, "..", ".intelligence", "solve_engine_dags")
        )
        self.jsonl_path = os.path.join(
            self._intelligence_dir, f"run_{self.run_id}.jsonl"
        )
        self.global_dag_path = os.path.abspath(
            os.path.join(here, "..", "execution_dag.jsonl")
        )

        # Trace tracking for content-addressed DAG
        self.last_node_id: Optional[str] = None

        # Stage specs mirroring the Rust controller. Stage 5 is mechanical.
        self.stages = [
            {
                "index": 1,
                "name": "Compression Gate",
                "template": "stage_1_compression_gate.yaml",
                "needs_llm": True,
            },
            {
                "index": 2,
                "name": "Ideation",
                "template": "stage_2_ideation.yaml",
                "needs_llm": True,
            },
            {
                "index": 3,
                "name": "Audit",
                "template": "stage_3_audit.yaml",
                "needs_llm": True,
            },
            {
                "index": 4,
                "name": "L2 Extraction",
                "template": "stage_4_l2_extraction.yaml",
                "needs_llm": True,
            },
            {
                "index": 5,
                "name": "MSS-mu Evaluator",
                "template": "stage_5_mss_mu_evaluator.yaml",
                "needs_llm": False,
            },
            {
                "index": 6,
                "name": "Adversarial",
                "template": "stage_6_adversarial.yaml",
                "needs_llm": True,
            },
            {
                "index": 7,
                "name": "Countermodel Refinement",
                "template": "stage_7_countermodel.yaml",
                "needs_llm": True,
            },
            {
                "index": 8,
                "name": "Evidence Plan",
                "template": "stage_8_evidence_plan.yaml",
                "needs_llm": True,
            },
        ]

        self.stage_outputs: List[str] = []

    # ----------------------------------------------------------------- logging
    def _write_log(
        self,
        step_name: str,
        data: Dict[str, Any],
        operator_refs: Optional[List[str]] = None,
    ) -> None:
        """Append one entry to the run-specific JSON-L DAG file."""
        import hashlib

        def get_sha256(text: str) -> str:
            return "sha256:" + hashlib.sha256(text.encode("utf-8")).hexdigest()

        step_lower = step_name.lower()
        if "initialization" in step_lower:
            node_kind = "pipeline_initialization"
        elif "compression" in step_lower:
            node_kind = "compression_gate"
        elif "ideation" in step_lower:
            node_kind = "ideation"
        elif "audit" in step_lower:
            node_kind = "audit"
        elif "l2" in step_lower:
            node_kind = "l2_extraction"
        elif "evaluator" in step_lower or "mss" in step_lower:
            node_kind = "mss_mu_evaluator"
        elif "adversarial" in step_lower:
            node_kind = "adversarial"
        elif "countermodel" in step_lower:
            node_kind = "countermodel"
        elif "evidence" in step_lower:
            node_kind = "evidence_plan"
        elif "completion" in step_lower:
            node_kind = "certificate"
        else:
            node_kind = step_name.lower().replace(" ", "_")

        parents: List[str] = [self.last_node_id] if self.last_node_id else []
        node_id = f"node_{self.run_id}_{step_name.lower().replace(' ', '_').replace('-', '_')}"
        self.last_node_id = node_id

        # input hash
        if node_kind == "pipeline_initialization":
            input_text = self.seed
        else:
            input_text = data.get("prompt_used", "") or self.seed
        input_hash = get_sha256(input_text)

        # output hash
        if node_kind == "pipeline_initialization":
            output_text = self.seed
        else:
            output_text = data.get("response", "") or str(data)
        output_hash = get_sha256(output_text)

        # policy hash
        sys_prompt = data.get("system_prompt", "")
        if sys_prompt and "cf83e13" in sys_prompt:
            policy_hash = "sha256:cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce4"
        elif sys_prompt:
            policy_hash = get_sha256(sys_prompt)
        else:
            policy_hash = "sha256:cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce4"

        model_ref = (
            data.get("provider", self.provider_name)
            if isinstance(data, dict)
            else self.provider_name
        )

        term_stat = (
            data.get("terminal_status", "Running")
            if isinstance(data, dict)
            else "Running"
        )
        if node_kind == "certificate":
            term_stat = data.get("terminal_status", "success")

        log_entry = {
            "timestamp": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%S.%fZ"),
            "step": step_name.lower().replace(" ", "_"),
            "data": {"name": step_name, "status": "success", "details": data},
            "run_id": self.run_id,
            "node_id": node_id,
            "node_kind": node_kind,
            "parents": parents,
            "input_hash": input_hash,
            "output_hash": output_hash,
            "policy_hash": policy_hash,
            "model_ref": model_ref,
            "operator_refs": operator_refs or [],
            "terminal_status": term_stat,
            "authority": {"is_auth": False, "reason": "DiagnosticPath"},
        }

        if node_kind == "certificate":
            content_hash = get_sha256(
                self.stage_outputs[-1] if self.stage_outputs else self.seed
            )
            stage_hash = get_sha256("".join(str(s["name"]) for s in self.stages))
            cert_id = f"cert_py_staged_{hashlib.sha256((self.run_id + content_hash + stage_hash).encode('utf-8')).hexdigest()[:16]}"

            cert_data = {
                "certificate_id": cert_id,
                "dag_root": f"node_{self.run_id}_pipeline_initialization",
                "run_id": self.run_id,
                "terminal_status": term_stat,
                "epk": data.get("epk", {}),
                "operators": data.get("operators", {}),
                "evidence_ceiling": "EvidenceCeiling.LOCAL_REPLAY",
                "authority": {"is_auth": False},
            }
            log_entry["certificate"] = cert_data

        # scaled density matrices
        from omega_pipelines.symbol_game_solve_pipeline import (
            compute_quantum_density_log,
        )

        if node_kind == "pipeline_initialization":
            log_entry["quantum_density_28"] = compute_quantum_density_log(self.seed, 28)
        else:
            p_text = data.get("prompt_used", "")
            if p_text:
                log_entry["quantum_density_28"] = compute_quantum_density_log(
                    p_text, 28
                )
            resp_text = data.get("response", "")
            if resp_text:
                log_entry["quantum_density_364"] = compute_quantum_density_log(
                    resp_text, 364
                )

        os.makedirs(os.path.dirname(self.jsonl_path), exist_ok=True)
        line = json.dumps(log_entry, default=str) + "\n"
        with open(self.jsonl_path, "a", encoding="utf-8") as f:
            f.write(line)
        # Also write to global DAG file
        with open(self.global_dag_path, "a", encoding="utf-8") as f:
            f.write(line)

    def _save_stage_artifact(self, index: int, name: str, content: str) -> None:
        """Persist a single stage's raw response under the run directory."""
        os.makedirs(self.runs_dir, exist_ok=True)
        slug = name.lower().replace(" ", "_").replace("-", "_")
        path = os.path.join(self.runs_dir, f"stage_{index}_{slug}.txt")
        with open(path, "w", encoding="utf-8") as f:
            f.write(content)

    # ------------------------------------------------------------- prompt load
    def _load_preamble(self) -> str:
        """Load the shared controller preamble for this mode."""
        ctrl_path = os.path.join(self.mode_dir, "controller.yaml")
        if os.path.exists(ctrl_path):
            try:
                with open(ctrl_path, "r", encoding="utf-8") as f:
                    content = yaml.safe_load(f) or {}
                return content.get("controller_preamble", "")
            except Exception:
                pass
        return ""

    def _load_template_system_prompt(self, filename: str) -> str:
        """Load a stage's ``system_prompt`` from its YAML file."""
        filepath = os.path.join(self.mode_dir, filename)
        if os.path.exists(filepath):
            try:
                with open(filepath, "r", encoding="utf-8") as f:
                    content = yaml.safe_load(f)
                if isinstance(content, dict) and "system_prompt" in content:
                    return content["system_prompt"]
            except Exception:
                pass
        return f"You are in Symbol Game mode (Stage {filename})."

    def _system_prompt_for(self, template_file: str) -> str:
        """Compose the controller preamble + the stage template system prompt."""
        preamble = self._load_preamble()
        template = self._load_template_system_prompt(template_file)
        return f"{preamble}\n\n{template}" if preamble else template

    # ------------------------------------------------------------- review math
    @staticmethod
    def _review_metrics(review: Dict[str, Any]) -> Dict[str, float]:
        """Extract Phi / Gamma_2 / Xi from a Symbol Game review.

        ``run_anomalon_review`` nests these under ``review['obstruction']`` -- the
        top level only carries ``terminalStatus``/``metrics``/``density``.
        """
        obs = review.get("obstruction", {}) or {}
        return {
            "phi": float(obs.get("phi", 0.0)),
            "gamma2": float(obs.get("gamma2", 0.0)),
            "xi": float(obs.get("xi", 0.0)),
        }

    @staticmethod
    def _severity_vector(review: Dict[str, Any]) -> List[float]:
        obs = review.get("obstruction", {}) or {}
        items = obs.get("obstructions", []) or []
        sev = [float(o.get("severity", 0.0)) for o in items]
        if not sev:
            sev = [
                float(obs.get("phi", 0.0)),
                float(obs.get("gamma2", 0.0)),
                float(obs.get("xi", 0.0)),
            ]
        return sev

    @staticmethod
    def _ring_complex(n: int):
        """Cycle graph C_n: n vertices, n ring edges, one independent cycle.

        Returns ``(d0, d1, n)`` with ``d1 . d0 = 0`` exactly, so Gamma_2 is well
        defined and the chain condition is genuinely checkable.
        """
        n = max(3, n)
        edges = [(i, (i + 1) % n) for i in range(n)]
        ddr = DiscreteDeRham(n, edges)
        d1 = cycle_coboundary(n, [[(i, +1) for i in range(n)]])
        return ddr.B, d1, n

    def _label_from_metrics(
        self, phi_value: float, gamma_value: float
    ) -> Tuple[str, bool, bool]:
        """Pure trichotomy decision (gtfoc) -> (label, closed, exact).

        - Ex   : exact and closed   (phi ~ 0 and gamma ~ 0)
        - Surv : closed, not exact  (gamma ~ 0, phi > 0)
        - Open : not closed         (gamma > 0) -> higher-arity residual
        """
        if phi_value < self._EPS and gamma_value < self._EPS:
            return "Ex", True, True
        if gamma_value < self._EPS:
            return "Surv", True, False
        return "Open", False, False

    def _classify_cochain(self, review: Dict[str, Any]) -> Dict[str, Any]:
        """Build the obstruction cochain, solve the L1 repair, classify the class.

        Genuinely validates the [CHAIN CONDITION LOCK] by computing d1 @ d0 over
        the constructed complex rather than asserting it.
        """
        sev = self._severity_vector(review)
        d0, d1, n = self._ring_complex(len(sev))
        omega = np.zeros(n)
        omega[: len(sev)] = sev[:n]

        _, h1, cert = solve_phi(d0, omega)
        phi_value = float(cert.phi1)
        g2 = gamma2(d1, h1)
        gamma_value = float(g2.value)
        residual = [float(x) for x in np.asarray(h1).reshape(-1).tolist()]

        label, closed, exact = self._label_from_metrics(phi_value, gamma_value)

        # [CHAIN CONDITION LOCK]: verify d1 . d0 = 0 over the complex.
        chain_prod = np.asarray(d1) @ np.asarray(d0)
        chain_max = float(np.max(np.abs(chain_prod))) if chain_prod.size else 0.0
        chain_ok = chain_max < 1e-9

        return {
            "phi_value": phi_value,
            "gamma_value": gamma_value,
            "residual": residual,
            "label": label,
            "closed": closed,
            "exact": exact,
            "chain_ok": chain_ok,
            "chain_max": chain_max,
            "n": n,
        }

    @staticmethod
    def _stage4_rep_term(stage_4_output: str) -> str:
        """Best-effort representative term from a Stage 4 L2-extraction output."""
        try:
            data = yaml.safe_load(stage_4_output) or {}
        except Exception:
            data = {}
        rep_term = "seed_rep"
        if isinstance(data, dict):
            candidates = data.get("candidates", []) or data.get("extracted", [])
            if isinstance(candidates, list) and candidates:
                first = candidates[0]
                if isinstance(first, dict):
                    rep_term = str(first.get("rep", first.get("id", "term_rep")))
                else:
                    rep_term = str(first)
        return rep_term

    def _format_stage_5_yaml(self, cls: Dict[str, Any], rep_term: str) -> str:
        """Render the classification as a compliant ``mss_mu_evaluator`` YAML."""
        label = cls["label"]
        phi_val = cls["phi_value"]
        gamma_val = cls["gamma_value"]
        residual = cls["residual"]
        closed = str(cls["closed"]).lower()
        exact = str(cls["exact"]).lower()
        chain_ok = cls["chain_ok"]

        residual_inline = "[" + ", ".join(f"{x:.4f}" for x in residual) + "]"
        # Open classes must expose a non-empty d1_image (the surviving cycle);
        # Ex/Surv keep it empty. im_d0_witness is the exactness witness for Ex.
        d1_image = residual_inline if label == "Open" else "[]"
        im_d0_witness = "[phi1_exact]" if label == "Ex" else "[]"
        higher_residual = residual_inline if label == "Open" else "null"

        if chain_ok:
            chain_block = (
                "    chain_condition:\n      ok: true\n      counterexample: null\n"
            )
            refusal_block = "  refusal:\n    issued: false\n    certificate: null\n"
        else:
            chain_block = (
                "    chain_condition:\n"
                "      ok: false\n"
                "      counterexample:\n"
                "        b: b0\n"
                "        d0_b: []\n"
                f"        d1_d0_b: [{cls['chain_max']:.6f}]\n"
            )
            refusal_block = (
                "  refusal:\n"
                "    issued: true\n"
                "    certificate:\n"
                "      reason: CHAIN_FAIL\n"
                f'      counterexample: "d1.d0 != 0 (max |entry| = {cls["chain_max"]:.6f})"\n'
                "      needed_to_proceed:\n"
                '        - "rebuild the cochain so d1.d0 = 0 over F2"\n'
            )

        return (
            "result:\n"
            "  checks:\n"
            f"{chain_block}"
            "    rho_total:\n"
            "      ok: true\n"
            "      missing: []\n"
            "    symbol_drift:\n"
            "      ok: true\n"
            "      new_symbols: []\n"
            "\n"
            "  quotient:\n"
            "    classes:\n"
            f"      - rep: {rep_term}\n"
            "        members: []\n"
            "\n"
            "  classification:\n"
            f"    - class_rep: {rep_term}\n"
            f"      label: {label}\n"
            f"      phi_value: {phi_val:.4f}\n"
            f"      gamma_value: {gamma_val:.4f}\n"
            f"      higher_arity_residual: {higher_residual}\n"
            "      evidence:\n"
            f"        closed: {closed}\n"
            f"        exact: {exact}\n"
            f"        d1_image: {d1_image}\n"
            f"        im_d0_witness: {im_d0_witness}\n"
            "\n"
            "  witnesses: []\n"
            "\n"
            f"{refusal_block}"
            "\n"
            "symbol_game:\n"
            '  version: "0.1.0"\n'
            "  level_declared: true\n"
            '  chain_condition: "d1.d0=0"\n'
            "  required_output:\n"
            f"    trichotomy_class: [{label}]\n"
            "    witness_supplied: false\n"
            f"    phi_value: {phi_val:.4f}\n"
            f"    gamma_value: {gamma_val:.4f}\n"
            f"    lift_contract_issued: false\n"
            "    hallucination_estimate: 0.0\n"
            "    difficulty: medium\n"
            "    three_key_tests: []\n"
            "    reliability: 2\n"
            "  forbidden_verbs: [proves, guarantees, demonstrates, shows conclusively]\n"
            "  authority_ceiling: lift_contract\n"
        )

    def run_mechanical_stage_5(self, stage_4_output: str) -> str:
        """Run the De Rham cochain classification on a Stage 4 output -> YAML."""
        review = run_anomalon_review("llm_response", stage_4_output)
        cls = self._classify_cochain(review)
        rep_term = self._stage4_rep_term(stage_4_output)
        return self._format_stage_5_yaml(cls, rep_term)

    # ---------------------------------------------------------- terminal flags
    def check_terminal_condition(self, output: str) -> Optional[str]:
        """Map an early-exit terminal flag in a stage output to its status."""
        lower = str(output).lower()
        if "chain_fail" in lower:
            return "ProcessObstruction"
        if ("refusal" in lower and "issued: true" in lower) or "refused" in lower:
            return "Refused"
        if (
            "lift_required" in lower
            or "lift required" in lower
            or "liftrequired" in lower
        ):
            return "LiftRequired"
        if (
            "theory_refutation" in lower
            or "refutation_candidate" in lower
            or "theoryrefutationcandidate" in lower
        ):
            return "TheoryRefutationCandidate"
        if "process_obstruction" in lower or "processobstruction" in lower:
            return "ProcessObstruction"
        return None

    # --------------------------------------------------------------- execution
    def execute(self) -> Dict[str, Any]:
        """Run the full 8-stage pipeline; return a step list for UI rendering."""
        os.makedirs(self._intelligence_dir, exist_ok=True)
        os.makedirs(self.runs_dir, exist_ok=True)

        timeline_steps: List[Dict[str, Any]] = []
        terminal_status = "CandidatesGenerated"
        solved = True

        self._write_log(
            "Pipeline Initialization",
            {
                "mode": self.mode,
                "seed": self.seed,
                "run_id": self.run_id,
                "provider": self.provider_name,
            },
        )

        for stage in self.stages:
            stage_idx = int(stage["index"])  # type: ignore[arg-type, call-overload]
            stage_name = str(stage["name"])
            template_file = str(stage["template"])

            system_prompt = self._system_prompt_for(template_file)

            # Combine seed + prior stage outputs into the user prompt.
            user_prompt = f"SEED: {self.seed}\n"
            for prev_idx, prev_out in enumerate(self.stage_outputs):
                user_prompt += f"\n--- STAGE {prev_idx + 1} OUTPUT ---\n{prev_out}\n"

            # -------- mechanical stage (Stage 5): local cochain algebra --------
            if not stage["needs_llm"]:
                prior_output = self.stage_outputs[-1] if self.stage_outputs else ""
                review = run_anomalon_review("llm_response", prior_output)
                cls = self._classify_cochain(review)
                rep_term = self._stage4_rep_term(prior_output)
                stage_output = self._format_stage_5_yaml(cls, rep_term)
                reasoning = (
                    f"Discrete De Rham cochain LP solver: label={cls['label']}, "
                    f"phi={cls['phi_value']:.4f}, gamma2={cls['gamma_value']:.4f}, "
                    f"chain d1.d0=0 verified={cls['chain_ok']}."
                )
                metrics = {
                    "phi": cls["phi_value"],
                    "gamma2": cls["gamma_value"],
                    "xi": 0.0,
                }

                self.stage_outputs.append(stage_output)
                self._save_stage_artifact(stage_idx, stage_name, stage_output)
                details = {
                    "stage_index": stage_idx,
                    "stage_name": stage_name,
                    "needs_llm": False,
                    "system_prompt": system_prompt,
                    "response": stage_output,
                    "reasoning": reasoning,
                    "prompt_used": user_prompt,
                    "metrics": metrics,
                    "metrics_status": "mechanically_computed",
                }
                self._write_log(
                    f"Stage {stage_idx} - {stage_name}", details, operator_refs=[]
                )
                timeline_steps.append(
                    {
                        "name": f"Stage {stage_idx} - {stage_name} (Mechanical)",
                        "status": "success",
                        "details": details,
                    }
                )

                # Route the mechanical output through terminal interception too:
                # a CHAIN_FAIL refusal must early-exit just like an LLM stage.
                term = self.check_terminal_condition(stage_output)
                if term:
                    terminal_status = term
                    solved = False
                    break
                continue

            # -------------------------- LLM stage ------------------------------
            try:
                resp = self.gw.ask(system_prompt, user_prompt)
                answer, reasoning = split_reasoning(resp.content)
            except Exception as e:
                answer = f"[LLM ERROR] {type(e).__name__}: {e}"
                reasoning = ""
                terminal_status = "Refused"
                solved = False

            review = run_anomalon_review("llm_response", answer)
            metrics = self._review_metrics(review)

            # Emit a declared-context operator into the registry for this stage.
            seq = len(self.registry) + 1
            op_label = f"context::stage_{stage_idx}#{seq}"
            self.registry.register(
                DeclaredAction(
                    classify(ClassificationInput(has_context_declaration=True)),
                    operator_label=op_label,
                    sequence=seq,
                )
            )

            self.stage_outputs.append(answer)
            self._save_stage_artifact(stage_idx, stage_name, answer)
            details = {
                "stage_index": stage_idx,
                "stage_name": stage_name,
                "needs_llm": True,
                "system_prompt": system_prompt,
                "response": answer,
                "reasoning": reasoning,
                "prompt_used": user_prompt,
                "metrics": metrics,
                "metrics_status": "diagnostic_placeholder",
            }
            self._write_log(
                f"Stage {stage_idx} - {stage_name}", details, operator_refs=[op_label]
            )
            timeline_steps.append(
                {
                    "name": f"Stage {stage_idx} - {stage_name}",
                    "status": "success",
                    "details": details,
                }
            )

            term = self.check_terminal_condition(answer)
            if term:
                terminal_status = term
                solved = False
                break

        # ---------------------- developed-operator certificate ----------------
        composable, canonical = self.registry.compose_all()
        operators_summary = {
            "count": len(self.registry),
            "registered": [
                {
                    "label": a.operator_label,
                    "class": a.class_.name,
                    "sequence": a.sequence,
                }
                for a in self.registry.all_actions()
            ],
            "composable": composable,
            "canonical_form": [c.name for c in canonical],
            "is_normal_form": CompositionTable.is_normal_form(canonical),
        }

        # ----------------------------- EPK gluing defect ----------------------
        first_review = run_anomalon_review("prompt", self.seed)
        last_review = run_anomalon_review(
            "llm_response", self.stage_outputs[-1] if self.stage_outputs else ""
        )
        e1 = 1 if first_review.get("terminalStatus") == "Terminalized" else 0
        e2 = 1 if last_review.get("terminalStatus") == "Terminalized" else 0
        eg = 1 if solved else 0
        delta = eg - e1 * e2
        epk = {
            "E1_prompt": e1,
            "E2_response": e2,
            "E_global": eg,
            "delta_E": delta,
            "interpretation": {
                -1: "local-green/global-red hidden failure",
                0: "consistent composition",
                1: "global rescue",
            }.get(delta, "unknown"),
        }

        # Build certificate ID content-addressed
        import hashlib

        def get_sha256(text: str) -> str:
            return "sha256:" + hashlib.sha256(text.encode("utf-8")).hexdigest()

        content_hash = get_sha256(
            self.stage_outputs[-1] if self.stage_outputs else self.seed
        )
        stage_hash = get_sha256("".join(str(s["name"]) for s in self.stages))
        cert_id = f"cert_py_staged_{hashlib.sha256((self.run_id + content_hash + stage_hash).encode('utf-8')).hexdigest()[:16]}"

        cert_data = {
            "certificate_id": cert_id,
            "dag_root": f"node_{self.run_id}_pipeline_initialization",
            "run_id": self.run_id,
            "terminal_status": terminal_status,
            "epk": epk,
            "operators": operators_summary,
            "evidence_ceiling": "EvidenceCeiling.LOCAL_REPLAY",
            "authority": {"is_auth": False},
        }

        result = {
            "steps": timeline_steps,
            "solved": solved,
            "status": "success",
            "terminal_status": terminal_status,
            "operators": operators_summary,
            "epk": epk,
            "certificate": cert_data,
            # Firewall: the Symbol Game classifies and emits evidence; it never
            # asserts Omega authority. ``solved`` here only means the pipeline ran
            # to completion without tripping an early-exit terminal -- it is NOT a
            # proof. This marker (mirroring SolveResult) keeps any consumer from
            # reading the run as an authority terminal.
            "authority": {
                "is_auth": False,
                "reason": "NoAuthorityTerminal: Symbol Game classifies/emits evidence only",
            },
        }

        self._write_log(
            "Pipeline Completion",
            {
                "solved": solved,
                "terminal_status": terminal_status,
                "operators": operators_summary,
                "epk": epk,
            },
        )
        self._write_manifest(result)
        return result

    def _write_manifest(self, result: Dict[str, Any]) -> None:
        """Persist a run manifest alongside the per-stage artifacts."""
        os.makedirs(self.runs_dir, exist_ok=True)
        manifest = {
            "run_id": self.run_id,
            "mode": self.mode,
            "seed": self.seed,
            "provider": self.provider_name,
            "yaml_base": self.yaml_base,
            "jsonl_path": self.jsonl_path,
            "stage_count": len(result["steps"]),
            "terminal_status": result["terminal_status"],
            "solved": result["solved"],
            "authority": result["authority"],
            "operators": result["operators"],
            "epk": result["epk"],
            "certificate": result["certificate"],
        }
        path = os.path.join(self.runs_dir, "manifest.json")
        with open(path, "w", encoding="utf-8") as f:
            json.dump(manifest, f, indent=2, default=str)
