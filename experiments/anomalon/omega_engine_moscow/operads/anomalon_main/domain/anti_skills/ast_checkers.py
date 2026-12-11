from __future__ import annotations

"""AST Anti-Skill Checkers for Candidate Prosecution.

Provides sovereign AST visitors scanning candidate Python source code or diffs
for anti-patterns and ungrounded execution traps before passing to verification.

AuthorityEffect: None.
"""
import ast
from dataclasses import dataclass
from typing import Any, List, Sequence, Tuple
from .ast_anti_skill_finding import AstAntiSkillFinding
from .anti_skill_ast_visitor import AntiSkillAstVisitor
from .ast_checkers_support import scan_candidate_ast_for_anti_skills
