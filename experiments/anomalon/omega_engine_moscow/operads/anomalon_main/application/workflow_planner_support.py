from __future__ import annotations

from dataclasses import dataclass
from itertools import product
from omega_engine_operations.domain.rop.result import Err, Ok, Result
from ..domain.entities.operation_v3 import OperationV3
from ..domain.entities.skill_document_v3 import SkillDocumentV3
from ..domain.entities.typed_workflow import (
    TypedWorkflowV1,
    WorkflowBindingV1,
    WorkflowInputV1,
    WorkflowNodeV1,
)
from ..domain.value_objects.planning import PlanSearchRequestV1
from .workflow_syntax import syntax_digest
from .commands.compile_catalog import operation_content_digest
from .typed_workflow_compiler import compile_typed_workflow
from .woland_candidate_plan import PlanRefusal, _check_operation, port_contract


def _workflow(tree, sources):
    nodes, edges, inputs = ([], [], [])

    def visit(value):
        node_id = f"n{len(nodes)}"
        doc = sources[value.operation_id]
        op = doc.operations[0]
        nodes.append(
            WorkflowNodeV1(
                node_id, value.operation_id, str(doc.raw_digest), str(operation_content_digest(op))
            )
        )
        for slot, child in enumerate(value.children):
            if child is None:
                inputs.append(WorkflowInputV1(node_id, slot))
            else:
                source = visit(child)
                edges.append(WorkflowBindingV1(source, node_id, slot))
        return node_id

    root = visit(tree)
    return TypedWorkflowV1("planned-workflow", root, tuple(nodes), tuple(edges), tuple(inputs))


def plan_workflow(
    request: PlanSearchRequestV1, catalog: tuple, *, validate_graph
) -> Result[PlanSearchResult, PlanRefusal]:
    """Return a bounded search result or an owned policy refusal."""
    try:
        return Ok(_plan_workflow(request, catalog, validate_graph=validate_graph))
    except PlanRefusal as error:
        return Err(error)


def _plan_workflow(request: PlanSearchRequestV1, catalog: tuple, *, validate_graph):
    """Search without running executors; independently compile every returned tree."""
    from .plan_search_result import PlanSearchResult
    from .planned_workflow import PlannedWorkflow
    from ._exhausted import _Exhausted
    from ._tree import _Tree

    if type(request) is not PlanSearchRequestV1 or type(catalog) is not tuple:
        raise PlanRefusal("PLAN_INPUT_INVALID", "exact request and catalog tuple required")
    request.__post_init__()
    if not 1 <= len(catalog) <= 64:
        raise PlanRefusal("SOURCE_BUDGET_EXCEEDED", "1..64 source documents")
    sources, excluded = ({}, [])
    for doc in catalog:
        if (
            type(doc) is not SkillDocumentV3
            or len(doc.operations) != 1
            or len(doc.operands) != 1
            or (type(doc.operations[0]) is not OperationV3)
        ):
            raise PlanRefusal("SOURCE_SHAPE_INVALID", "one operation per document")
        op = doc.operations[0]
        key = str(op.operation_id)
        if key in sources:
            raise PlanRefusal("DUPLICATE_SOURCE_ID", key)
        sources[key] = doc
    if not request.allowed_operation_ids <= sources.keys():
        raise PlanRefusal("OPERATION_MISSING", "allowed operation absent from catalog")
    eligible = {}
    for key in sorted(request.allowed_operation_ids):
        op = sources[key].operations[0]
        try:
            _check_operation(op)
            if not set(op.effects) <= request.allowed_effects:
                raise PlanRefusal("EFFECT_NOT_LICENSED", key)
            if not set(op.tool_refs) <= request.allowed_tool_refs:
                raise PlanRefusal("TOOL_NOT_LICENSED", key)
        except PlanRefusal as exc:
            excluded.append((key, exc.code))
        else:
            eligible[key] = op
    inputs = tuple((port_contract(p) for p in request.inputs))
    target = port_contract(request.output)
    memo, roots = ({}, [])
    expanded = 0

    def tick():
        from ._exhausted import _Exhausted

        nonlocal expanded
        if expanded >= request.max_expanded_states:
            raise _Exhausted
        expanded += 1

    def allocations(total, count):
        if count == 0:
            if total == 0:
                tick()
                yield ()
        elif count == 1:
            tick()
            yield (total,)
        else:
            for first in range(total + 1):
                for tail in allocations(total - first, count - 1):
                    yield ((first,) + tail)

    def solve(start, stop, output, count, depth):
        from ._tree import _Tree

        key = (start, stop, output, count, depth)
        if key in memo:
            return memo[key]
        tick()
        found = []
        if count == 0:
            if stop == start + 1 and inputs[start] == output:
                found.append(None)
        elif depth > 0:
            for op_id, op in eligible.items():
                if port_contract(op.output) != output:
                    continue
                arity = len(op.inputs)
                for sizes in allocations(stop - start, arity):
                    for counts in allocations(count - 1, arity):
                        branches, cursor = ([], start)
                        for size, n, port in zip(sizes, counts, op.inputs):
                            values = solve(cursor, cursor + size, port_contract(port), n, depth - 1)
                            if not values:
                                break
                            branches.append(values)
                            cursor += size
                        else:
                            for children in product(*branches):
                                tick()
                                tree = _Tree(op_id, tuple(children))
                                found.append(tree)
                                if (start, stop, output, count, depth) == root_key:
                                    roots.append(tree)
        memo[key] = tuple(found)
        return memo[key]

    complete = True
    try:
        for count in range(1, request.max_nodes + 1):
            root_key = (0, len(inputs), target, count, request.max_depth)
            solve(*root_key)
    except _Exhausted:
        complete = False
    ranked, seen = ([], set())
    for tree in roots:
        workflow = _workflow(tree, sources)
        used = {node.operation_id for node in workflow.nodes}
        docs = tuple((sources[key] for key in sorted(used)))
        structural = syntax_digest(workflow, docs)
        if structural in seen:
            continue
        seen.add(structural)
        instruction_bytes = sum(
            (
                len(sources[n.operation_id].operands[0].instruction_body.encode("utf8"))
                for n in workflow.nodes
            )
        )
        if instruction_bytes > 65536:
            continue
        ranked.append((len(workflow.nodes), instruction_bytes, structural, workflow, docs))
    ranked.sort(key=lambda row: row[:3])
    accepted = []
    for _, _, structural, workflow, docs in ranked[: request.max_candidates]:
        compilation = compile_typed_workflow(
            docs,
            workflow,
            validate_graph=validate_graph,
            allowed_effects=request.allowed_effects,
            allowed_tool_refs=request.allowed_tool_refs,
        )
        if compilation.is_err:
            raise compilation.error
        compiled = compilation.value
        if (
            tuple((port_contract(p) for p in compiled.plan.inputs)) != inputs
            or port_contract(compiled.plan.output) != target
        ):
            raise PlanRefusal("ENTRY_BOUNDARY_MISMATCH", "compiled search result changed boundary")
        accepted.append(PlannedWorkflow(workflow, structural, compiled))
    accepted.sort(
        key=lambda c: (
            c.compiled.plan.operation_count,
            c.compiled.plan.instruction_bytes,
            c.syntax_digest,
        )
    )
    status = (
        "SEARCH_BUDGET_EXHAUSTED"
        if not complete
        else "FOUND"
        if accepted
        else "NO_PLAN_WITHIN_BOUNDS"
    )
    return PlanSearchResult(
        status, complete, expanded, tuple(accepted[: request.max_candidates]), tuple(excluded)
    )


from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .plan_search_result import PlanSearchResult
