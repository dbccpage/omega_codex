"""Prompt Hierarchy preflight policy; PASS is not a theorem or execution permit.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Callable, Mapping, Sequence
from typing import Any

from .default_keyword_patterns import DEFAULT_KEYWORD_PATTERNS
from .operad_dof_evaluator import OperadDofEvaluator
from .prompt_gate_receipt import PromptGateReceipt
from .prompt_tree_node import PromptTreeNode


class PromptGateEvaluator:
    """Evaluates candidate prompt payloads against negative-governance fences and DOF locks."""

    @staticmethod
    def evaluate(
        node: PromptTreeNode,
        payload: Mapping[str, Any],
        *,
        admitted_antibody_ids: Sequence[str] = (),
        host_danger_signals: Sequence[str] = (),
        custom_detectors: Mapping[str, Callable[[Any], bool]] | None = None,
        trusted_slot_pins: Mapping[str, Any] | None = None,
        trusted_witnesses: Mapping[str, Any] | None = None,
    ) -> PromptGateReceipt:
        """Evaluate a candidate prompt execution payload against a PromptTreeNode's bound gates.

        1. Procedural Anti-Ops: Checked on the designated input slot.
        2. Empirical Antibodies: Checked only if ADMITTED, requiring both Signal 1 (Epitope match)
           and Signal 2 (Independent Host Danger Signal).
        3. Operad Degree-of-Freedom Locks: When `node.operad_binding` is attached, enforces
           source slot arity, independent sub-channel pins, cross-layer witness equality, and
           boundary counterexample witnesses so residual degrees of freedom drop to zero.
        """
        detectors = dict(custom_detectors or {})
        anti_ops_eval: list[str] = []
        anti_ops_fired: list[str] = []
        unavailable: list[str] = []
        op_id_str = node.operad_binding.operation_id if node.operad_binding is not None else None

        # 1. Evaluate OEWAS Anti-Ops
        for anti_op in node.anti_ops:
            anti_ops_eval.append(anti_op.op_id)
            slot_value = payload.get(anti_op.inspects_slot)
            if anti_op.inspects_slot not in payload:
                unavailable.append(f"{anti_op.op_id}: missing slot {anti_op.inspects_slot}")
                continue

            # A: Custom detector registered
            if anti_op.op_id in detectors:
                if detectors[anti_op.op_id](slot_value):
                    anti_ops_fired.append(anti_op.op_id)
                    return PromptGateReceipt(
                        prompt_uri=node.uri.raw_uri,
                        status="REFUSED",
                        anti_ops_evaluated=tuple(anti_ops_eval),
                        anti_ops_fired=tuple(anti_ops_fired),
                        operad_operation_id=op_id_str,
                        refusal_code=anti_op.refusal_code,
                        refusal_message=f"Anti-op {anti_op.op_id} fired on slot {anti_op.inspects_slot}: {anti_op.description}",
                    )
                continue

            # B: Built-in keyword anti-op checking on string slots
            if isinstance(slot_value, str) and DEFAULT_KEYWORD_PATTERNS.get(anti_op.op_id):
                lower_text = slot_value.lower()
                for kw in DEFAULT_KEYWORD_PATTERNS[anti_op.op_id]:
                    if kw in lower_text:
                        anti_ops_fired.append(anti_op.op_id)
                        return PromptGateReceipt(
                            prompt_uri=node.uri.raw_uri,
                            status="REFUSED",
                            anti_ops_evaluated=tuple(anti_ops_eval),
                            anti_ops_fired=tuple(anti_ops_fired),
                            operad_operation_id=op_id_str,
                            refusal_code=anti_op.refusal_code,
                            refusal_message=f"Forbidden keyword {kw!r} detected by {anti_op.op_id} in {anti_op.inspects_slot}",
                        )
            else:
                unavailable.append(f"{anti_op.op_id}: no executable detector for slot type")

        if unavailable:
            return PromptGateReceipt(
                prompt_uri=node.uri.raw_uri,
                status="REFUSED",
                anti_ops_evaluated=tuple(anti_ops_eval),
                operad_operation_id=op_id_str,
                refusal_code="NOT_EXECUTABLE",
                refusal_message="; ".join(unavailable),
            )

        # 2. Evaluate OEEIS Antibodies
        antibodies_eval: list[str] = []
        antibodies_fired: list[str] = []

        admitted_set = set(admitted_antibody_ids)

        for binding in node.antibodies:
            antibodies_eval.append(binding.antibody_id)

            # Unadmitted antibodies remain inert by design
            if binding.antibody_id not in admitted_set:
                continue

            # Signal 1: Epitope match in payload text or data
            epitope = binding.signal1_epitope.lower()
            signal1_matched = False
            for val in payload.values():
                if isinstance(val, str) and epitope and epitope in val.lower():
                    signal1_matched = True
                    break

            # Signal 2: Independent Host Danger Signal
            required_danger = binding.signal2_required_danger
            signal2_present = (
                bool(required_danger) and required_danger in host_danger_signals
                or "HOST_EVALUATOR_ALERT" in host_danger_signals
            )

            # Two-Signal Danger Gate: Both must be observed
            if signal1_matched and signal2_present:
                antibodies_fired.append(binding.antibody_id)
                return PromptGateReceipt(
                    prompt_uri=node.uri.raw_uri,
                    status="REFUSED",
                    anti_ops_evaluated=tuple(anti_ops_eval),
                    anti_ops_fired=tuple(anti_ops_fired),
                    antibodies_evaluated=tuple(antibodies_eval),
                    antibodies_fired=tuple(antibodies_fired),
                    operad_operation_id=op_id_str,
                    refusal_code=f"ANTIBODY_ACTIVATION:{binding.antibody_id}",
                    refusal_message=f"Two-Signal Danger Gate tripped by admitted antibody {binding.antibody_id}: epitope '{binding.signal1_epitope}' + host danger '{binding.signal2_required_danger}'",
                )

        # 3. Evaluate Operad Degree-of-Freedom Locks if bound
        residual_dof = 0
        if node.operad_binding is not None:
            residual_dof, dof_code, dof_msg = OperadDofEvaluator.evaluate_dof_locks(
                node.operad_binding, payload, trusted_slot_pins=trusted_slot_pins,
                trusted_witnesses=trusted_witnesses,
            )
            if dof_code is not None:
                return PromptGateReceipt(
                    prompt_uri=node.uri.raw_uri,
                    status="REFUSED",
                    anti_ops_evaluated=tuple(anti_ops_eval),
                    anti_ops_fired=tuple(anti_ops_fired),
                    antibodies_evaluated=tuple(antibodies_eval),
                    antibodies_fired=tuple(antibodies_fired),
                    operad_operation_id=op_id_str,
                    residual_degrees_of_freedom=residual_dof,
                    refusal_code=dof_code,
                    refusal_message=dof_msg,
                )

        return PromptGateReceipt(
            prompt_uri=node.uri.raw_uri,
            status="PASS",
            anti_ops_evaluated=tuple(anti_ops_eval),
            anti_ops_fired=(),
            antibodies_evaluated=tuple(antibodies_eval),
            antibodies_fired=(),
            operad_operation_id=op_id_str,
            residual_degrees_of_freedom=residual_dof,
        )


def evaluate_prompt_gates(
    node: PromptTreeNode,
    payload: Mapping[str, Any],
    *,
    admitted_antibody_ids: Sequence[str] = (),
    host_danger_signals: Sequence[str] = (),
    custom_detectors: Mapping[str, Callable[[Any], bool]] | None = None,
    trusted_slot_pins: Mapping[str, Any] | None = None,
    trusted_witnesses: Mapping[str, Any] | None = None,
) -> PromptGateReceipt:
    return PromptGateEvaluator.evaluate(
        node,
        payload,
        admitted_antibody_ids=admitted_antibody_ids,
        host_danger_signals=host_danger_signals,
        custom_detectors=custom_detectors,
        trusted_slot_pins=trusted_slot_pins,
        trusted_witnesses=trusted_witnesses,
    )


__all__ = ["PromptGateEvaluator", "evaluate_prompt_gates"]
