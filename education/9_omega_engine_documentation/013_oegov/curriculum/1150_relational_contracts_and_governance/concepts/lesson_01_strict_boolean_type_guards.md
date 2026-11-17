---
documentation_contract: symbol-game-documentation/v1
title: "Lesson 01: Strict Boolean Type Guards and Dataclass Discipline"
kind: pedagogical-lesson
track: 115_relational_contracts_and_governance
status: active
maturity: production
claim_status: verified
authority_effect: "None"
---

# Lesson 01: Strict Boolean Type Guards and Dataclass Discipline

**AuthorityEffect:** None.  
**Track:** 115_relational_contracts_and_governance  
**Governing Rule:** [`.agents/rules/math/rl_relational_contract_and_exact_math_discipline.md`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/.agents/rules/math/rl_relational_contract_and_exact_math_discipline.md)

---

## 1. Pedagogical Objective

In this lesson, you will master **strict identity boolean validation**, exact-type equality in domain Value Objects, and the elimination of ambiguous truth evaluations in dataclasses holding array fields.

---

## 2. Theoretical Architecture & Anti-Patterns

In standard Python, booleans are a subclass of integers (`bool <= int`), meaning `isinstance(True, int)` evaluates to `True`, and `1 == True` evaluates to `True`. Furthermore, list membership `val in [True, False]` will unintentionally match `1` or `0` when comparing types loosely.

### Anti-Pattern: Implicit Falsy / Truthy Coercion
```python
# DEFECT: Allows 1, 0, or non-boolean sentinels to pass silently!
if val in [True, False]:
    ...
```

### Sovereign Pattern: Exact Identity Validation
```python
# CORRECT: Strictly rejects integer 1 or 0 and non-boolean types
assert type(val) is bool, f"Expected bool, got {type(val).__name__}: {val}"
```

---

## 3. Value Object Exact-Type Equality

For strongly-typed Value Objects governed by `urn:omega:governance:value_object_equality:v2.0.0`:
```python
def __eq__(self, other: object) -> bool:
    # 1. Exact type match (reject subclasses and differing value objects)
    if type(self) is not type(other):
        return False
    # 2. Type narrowing for static linters (mypy)
    assert isinstance(other, self.__class__)
    return self.value == other.value
```

---

## 4. Array Equality and Hashing

When dataclasses hold NumPy arrays, Python's default `__eq__` attempts elementwise comparison, producing an array of booleans (`array([True, False])`) which raises `ValueError: The truth value of an array with more than one element is ambiguous`:
```python
@dataclass(frozen=True)
class StateVector:
    data: np.ndarray

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        assert isinstance(other, StateVector)
        return np.array_equal(self.data, other.data)

    def __hash__(self) -> int:
        return hash(self.data.tobytes())
```

---

## 5. Check for Understanding

1. **Why does `val in [True, False]` fail to enforce strict boolean typing?**  
   *Answer:* In Python, `1 == True` and `0 == False`, so `1 in [True, False]` evaluates to `True`. Only `type(val) is bool` enforces strict boolean identity.
2. **Why must `assert isinstance(other, Class)` follow `type(self) is not type(other)` in `__eq__`?**  
   *Answer:* To allow static type checkers (Mypy) to narrow `other: object` to the concrete class without raising attribute access errors.

---

## 6. Claim Hygiene Summary

1. **What it supports:** Supports type safety invariants preventing silent integer-to-boolean type pollution.
2. **What it does not support:** Does not claim runtime speedups over raw primitive booleans.
3. **Narrowest defensible claim:** Strict `type(val) is bool` and explicit `__eq__` implementations eliminate truth-value ambiguity in Python domain objects.
4. **Next test needed:** Exact rational arithmetic in Lesson 02.
