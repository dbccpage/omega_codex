"""
--- yaml
title: ast_templates
file_name: ast_templates.py
file_location: ~/anomalon/anomalon_kernel/engines/codegen/
status: Mature
invariance_level: Tier 4
logic_system: Functor / Lambda Calculus
substrate: Python
---
"""

from __future__ import annotations

import ast
from typing import Final

# Module-level constants for common AST patterns
FROZEN_DATACLASS_DECORATOR: Final = ast.Name(id="dataclass", ctx=ast.Load())
SLOTS_TRUE: Final = ast.Constant(value=True)
FROZEN_TRUE: Final = ast.Constant(value=True)


def make_import(module: str, names: list[str]) -> ast.ImportFrom:
    """Create an ImportFrom node.

    Example: from dataclasses import dataclass, field
    """
    return ast.ImportFrom(
        module=module,
        names=[ast.alias(name=n, asname=None) for n in names],
        level=0,
    )


def make_frozen_dataclass(
    class_name: str,
    fields: list[tuple[str, str]],
    docstring: str | None = None,
) -> ast.ClassDef:
    """Create a frozen dataclass with typed fields.

    Parameters
    ----------
    class_name:
        Name of the dataclass.
    fields:
        List of (field_name, type_annotation) tuples.
    docstring:
        Optional class docstring.

    Returns
    -------
    ast.ClassDef:
        ClassDef node for a frozen, slotted dataclass.
    """
    field_nodes = []
    for field_name, type_str in fields:
        field_nodes.append(
            ast.AnnAssign(
                target=ast.Name(id=field_name, ctx=ast.Store()),
                annotation=ast.Name(id=type_str, ctx=ast.Load()),
                simple=1,
            )
        )

    body: list[ast.stmt] = []
    if docstring:
        body.append(ast.Expr(value=ast.Constant(value=docstring)))
    body.extend(field_nodes)

    # Add pass if body is empty (shouldn't happen with fields)
    if not body:
        body.append(ast.Pass())

    return ast.ClassDef(
        name=class_name,
        bases=[],
        keywords=[],
        body=body,
        decorator_list=[
            ast.Call(
                func=FROZEN_DATACLASS_DECORATOR,
                args=[],
                keywords=[
                    ast.keyword(arg="frozen", value=FROZEN_TRUE),
                    ast.keyword(arg="slots", value=SLOTS_TRUE),
                ],
            )
        ],
    )


def make_engine_class(
    class_name: str,
    dependencies: list[tuple[str, str]],
    methods: list[ast.FunctionDef],
    docstring: str | None = None,
) -> ast.ClassDef:
    """Create an Engine class with __init__ and methods.

    Parameters
    ----------
    class_name:
        Name of the engine class.
    dependencies:
        List of (param_name, type_annotation) for DI.
    methods:
        List of method FunctionDef nodes.
    docstring:
        Optional class docstring.

    Returns
    -------
    ast.ClassDef:
        ClassDef node for a Sovereign Engine.
    """
    # Build __slots__
    slots_tuple = ast.Tuple(
        elts=[ast.Constant(value=f"_{name}") for name, _ in dependencies],
        ctx=ast.Load(),
    )
    slots_assign = ast.Assign(
        targets=[ast.Name(id="__slots__", ctx=ast.Store())],
        value=slots_tuple,
    )

    # Build __init__
    init_params = [ast.arg(arg="self", annotation=None)]
    init_params.extend(
        [ast.arg(arg=name, annotation=ast.Name(id=type_str, ctx=ast.Load())) for name, type_str in dependencies]
    )

    init_body = [
        ast.Assign(
            targets=[ast.Attribute(value=ast.Name(id="self", ctx=ast.Load()), attr=f"_{name}", ctx=ast.Store())],
            value=ast.Name(id=name, ctx=ast.Load()),
        )
        for name, _ in dependencies
    ]

    init_method = ast.FunctionDef(
        name="__init__",
        args=ast.arguments(
            posonlyargs=[],
            args=init_params,
            kwonlyargs=[],
            kw_defaults=[],
            defaults=[],
        ),
        body=init_body if init_body else [ast.Pass()],
        decorator_list=[],
        returns=ast.Constant(value=None),
    )

    # Build class body
    body: list[ast.stmt] = []
    if docstring:
        body.append(ast.Expr(value=ast.Constant(value=docstring)))
    body.append(slots_assign)
    body.append(init_method)
    body.extend(methods)

    return ast.ClassDef(
        name=class_name,
        bases=[],
        keywords=[],
        body=body,
        decorator_list=[],
    )


def make_test_function(
    test_name: str,
    body: list[ast.stmt],
    docstring: str | None = None,
) -> ast.FunctionDef:
    """Create a pytest test function.

    Parameters
    ----------
    test_name:
        Name of the test function (should start with 'test_').
    body:
        List of statement nodes for the test body.
    docstring:
        Optional test docstring.

    Returns
    -------
    ast.FunctionDef:
        FunctionDef node for a pytest test.
    """
    test_body: list[ast.stmt] = []
    if docstring:
        test_body.append(ast.Expr(value=ast.Constant(value=docstring)))
    test_body.extend(body)

    if not test_body:
        test_body.append(ast.Pass())

    return ast.FunctionDef(
        name=test_name,
        args=ast.arguments(
            posonlyargs=[],
            args=[],
            kwonlyargs=[],
            kw_defaults=[],
            defaults=[],
        ),
        body=test_body,
        decorator_list=[],
        returns=ast.Constant(value=None),
    )


def make_assert_equal(left: ast.expr, right: ast.expr) -> ast.Assert:
    """Create an assert statement: assert left == right"""
    return ast.Assert(
        test=ast.Compare(
            left=left,
            ops=[ast.Eq()],
            comparators=[right],
        ),
        msg=None,
    )


def make_module(
    imports: list[ast.ImportFrom],
    body: list[ast.stmt],
    docstring: str | None = None,
) -> ast.Module:
    """Create a complete module with imports and body.

    Parameters
    ----------
    imports:
        List of ImportFrom nodes.
    body:
        List of statement nodes (classes, functions, constants).
    docstring:
        Optional module docstring.

    Returns
    -------
    ast.Module:
        Complete module ready for ast.unparse().
    """
    module_body: list[ast.stmt] = []

    if docstring:
        module_body.append(ast.Expr(value=ast.Constant(value=docstring)))

    # Add future import first
    module_body.append(
        ast.ImportFrom(
            module="__future__",
            names=[ast.alias(name="annotations", asname=None)],
            level=0,
        )
    )

    module_body.extend(imports)
    module_body.extend(body)

    module = ast.Module(body=module_body, type_ignores=[])
    # Fix missing location info (lineno, col_offset) for unparsing
    ast.fix_missing_locations(module)
    return module


__all__ = [
    "make_import",
    "make_frozen_dataclass",
    "make_engine_class",
    "make_test_function",
    "make_assert_equal",
    "make_module",
]
