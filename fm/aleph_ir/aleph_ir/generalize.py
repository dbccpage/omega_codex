"""Narrow first-order anti-unification for statement trees.

A proposed template is a shared statement schema. It is not a proof
generalization and it is not an unconditional symmetric edge.
"""
from __future__ import annotations

RELATION_KINDS = (
    "exact structural agreement",
    "definitional equality",
    "propositional equality",
    "logical equivalence",
    "conditional equivalence",
    "specialization",
    "transport",
    "shared statement schema",
    "shared proof generator",
    "countermodel",
    "unresolved",
)

# Conditional and directional relations stay out of this set.
UNCONDITIONAL_SYMMETRIC = frozenset({
    "exact structural agreement",
    "definitional equality",
    "propositional equality",
    "logical equivalence",
})

_FIRST_ORDER = frozenset({"c", "v", "sort", "nat", "str"})


class _Refuse(Exception):
    def __init__(self, code, detail):
        super().__init__(detail)
        self.code = code
        self.detail = detail


def relation_is_unconditional_symmetric(kind):
    return kind in UNCONDITIONAL_SYMMETRIC


def _tag(tree):
    if isinstance(tree, list) and tree:
        return tree[0]
    return None


def _binder(tree):
    return _tag(tree) in ("pi", "lam")


def _variable_head(tree):
    """An application whose head is a bound variable is higher-order here."""
    node = tree
    if _tag(node) != "@":
        return False
    while _tag(node) == "@":
        node = node[1]
    return _tag(node) == "v"


def _unsupported(left, right):
    if _variable_head(left) or _variable_head(right):
        return "variable in head position"
    left_binder = _binder(left)
    right_binder = _binder(right)
    if left_binder or right_binder:
        if _tag(left) != _tag(right):
            return "incompatible binders"
        if len(left) < 4 or len(right) < 4 or left[1] != right[1]:
            return "incompatible binder telescope"
    return None


def substitute(template, theta):
    """Replace holes. A hole's image is the stored term, not the template."""
    if isinstance(template, list) and template and template[0] == "hole":
        name = template[1]
        if name not in theta:
            raise KeyError(name)
        return theta[name]
    if not isinstance(template, list):
        return template
    return [substitute(part, theta) if isinstance(part, list) else part
            for part in template]


def _reconstructs(template, substitutions, originals):
    if len(substitutions) != len(originals) or not originals:
        return False
    for theta, original in zip(substitutions, originals):
        if substitute(template, theta) != original:
            return False
    return True


def _refused(code, detail, *, discovered):
    return {
        "status": "refused",
        "refusal": code,
        "detail": detail,
        "template": None,
        "substitutions": None,
        "holes": [],
        "relation": "shared statement schema",
        "proof_generalization": False,
        "unconditional_symmetric": False,
        "reconstructs": False,
        "discovered": discovered,
    }


def _hole(left, right, holes, thetas):
    name = f"h{len(holes)}"
    holes.append({
        "name": name,
        "type": None,
        "type_obligation": "unresolved",
    })
    thetas[0][name] = left
    thetas[1][name] = right
    return ["hole", name]


def _walk(left, right, holes, thetas):
    if left == right:
        return left
    reason = _unsupported(left, right)
    if reason is not None:
        raise _Refuse("unsupported-higher-order", reason)
    left_tag = _tag(left)
    right_tag = _tag(right)
    if left_tag == right_tag == "@" and len(left) == 3 and len(right) == 3:
        return ["@",
                _walk(left[1], right[1], holes, thetas),
                _walk(left[2], right[2], holes, thetas)]
    if left_tag == right_tag and left_tag in ("pi", "lam"):
        return [left_tag, left[1],
                _walk(left[2], right[2], holes, thetas),
                _walk(left[3], right[3], holes, thetas)]
    if left_tag not in _FIRST_ORDER or right_tag not in _FIRST_ORDER:
        raise _Refuse("unsupported-fragment",
                      f"tag {left_tag!r}/{right_tag!r} is outside the fragment")
    return _hole(left, right, holes, thetas)


def anti_unify(left, right):
    """Propose one template and two substitutions, or a refusal.

    Every hole carries an unresolved type obligation. Each substitution
    is checked by rebuilding the expression it came from.
    """
    holes = []
    thetas = [{}, {}]
    try:
        template = _walk(left, right, holes, thetas)
    except _Refuse as exc:
        return _refused(exc.code, exc.detail, discovered=True)
    substitutions = [dict(thetas[0]), dict(thetas[1])]
    if not _reconstructs(template, substitutions, [left, right]):
        return _refused(
            "reconstruction-failed",
            "substitution did not reconstruct the original expression",
            discovered=True)
    return {
        "status": "proposed",
        "refusal": None,
        "detail": "",
        "template": template,
        "substitutions": substitutions,
        "holes": holes,
        "relation": "shared statement schema",
        "proof_generalization": False,
        "unconditional_symmetric": relation_is_unconditional_symmetric(
            "shared statement schema"),
        "reconstructs": True,
        "discovered": True,
    }


def supplied_generator_control(template, substitutions, originals):
    """Accept a generator the caller supplied.

    This does not search for a generator. Reconstruction is computed
    from ``substitute``.
    """
    if not _reconstructs(template, substitutions, originals):
        return _refused(
            "reconstruction-failed",
            "supplied substitution did not reconstruct the original",
            discovered=False)
    return {
        "status": "accepted",
        "refusal": None,
        "detail": "",
        "template": template,
        "substitutions": [dict(theta) for theta in substitutions],
        "holes": [],
        "relation": "shared statement schema",
        "proof_generalization": False,
        "unconditional_symmetric": relation_is_unconditional_symmetric(
            "shared statement schema"),
        "reconstructs": True,
        "discovered": False,
    }
