from __future__ import annotations

import ast
from python_development_office.use_cases.ast_utils import get_decorator_names, has_len_call_in_args
from python_development_office.use_cases.rules.base import AstRule, RuleContext
from .python_pitfalls_support import BUILTIN_SHADOW_NAMES, MUTATING_METHODS


class ListConcatAugAssignRule(AstRule):
    rule_id = 16
    rule_code = "LIST_CONCAT_AUGASSIGN"
    default_message = "List concatenation via `+= [item]` allocates unnecessary intermediate list"
    default_remediation = "Use `.append(item)` or `.extend(...)` instead"

    def check_aug_assign(self, node: ast.AugAssign, context: RuleContext) -> None:
        if isinstance(node.op, ast.Add) and isinstance(node.value, ast.List):
            context.make_finding(node, self)
