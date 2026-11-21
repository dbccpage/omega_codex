"""OWE-6131 correction to the PFP typed_queries contract."""

from dataclasses import replace

from operations.use_cases.level_engine.research_engine.kinds import Total
from pfp.infrastructure.tower_research.level_engine.payload.typed_queries import spec as original

CHALLENGE_ID = original.CHALLENGE_ID
ANSWER_TYPE = original.ANSWER_TYPE
BOUND = original.BOUND
MEASURE = original.MEASURE
LEAN_COMPONENTS = original.LEAN_COMPONENTS
CLAUSES = original.CLAUSES
EXACT = original.EXACT
describe = original.describe


def compile_obligation(e, fx):
    compiled = original.compile_obligation(e, fx)
    typed = ((e.form("typed"), ("c", "t")),)
    variable = Total("variable_column_typed", ((e.form("binds_var"), ("a", "c", "x")),), typed)
    constant = Total("constant_column_typed", ((e.form("binds_const"), ("a", "c", "v")),), typed)
    return replace(compiled, reqs=(*compiled.reqs, variable, constant))
