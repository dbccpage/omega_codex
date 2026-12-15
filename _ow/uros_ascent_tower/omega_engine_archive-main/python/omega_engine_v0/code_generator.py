"""
--- yaml
title: code_generator
file_name: code_generator.py
file_location: ~/anomalon/anomalon_kernel/engines/codegen/
status: Mature
invariance_level: Tier 4
logic_system: Functor / Lambda Calculus
substrate: Python
---
"""

from __future__ import annotations

import ast
from pathlib import Path
from typing import Final

from anomalon_kernel.omega_py.omega_engine.codegen.ast_templates import (
    make_engine_class,
    make_frozen_dataclass,
    make_import,
    make_module,
    make_test_function,
)
from anomalon_kernel.domain.crystallization import AbstractionCandidate


class CodeGenerator:
    """Generates Sovereign Engine code from Lambda prototypes.

    Responsibilities:
    - Parse prototype files to extract domain concepts
    - Generate Domain VOs (frozen dataclasses)
    - Generate Engine classes with __slots__ and DI
    - Generate pytest tests

    Constraints:
    - All generated code must be AST-based (no string templates)
    - Generated files must pass ruff and mypy
    - Tests must use pytest conventions
    """

    __slots__ = ("_workspace_root", "_output_root")

    def __init__(
        self,
        workspace_root: Path | None = None,
        output_root: Path | None = None,
    ) -> None:
        self._workspace_root: Final = workspace_root or Path.cwd()
        self._output_root: Final = output_root or self._workspace_root

    def parse_prototype(self, candidate: AbstractionCandidate) -> dict[str, str]:
        """Parse prototype file to extract domain concepts.

        Parameters
        ----------
        candidate:
            The Lambda prototype to analyze.

        Returns
        -------
        dict[str, str]:
            Parsed metadata including:
            - lambda_id: Original Lambda ID
            - module_name: Module/class name for the engine
            - vo_name: Value object name
            - description: Extracted from docstring

        Algorithm:
        ----------
        1. Read the prototype file
        2. Parse AST to find classes/functions
        3. Extract docstrings for descriptions
        4. Infer domain concepts from naming patterns
        """
        file_path = Path(candidate.file_path)
        if not file_path.exists():
            msg = f"Prototype file not found: {file_path}"
            raise FileNotFoundError(msg)

        source = file_path.read_text(encoding="utf-8")
        tree = ast.parse(source, filename=str(file_path))

        # Extract module docstring
        description = ast.get_docstring(tree) or f"Generated from {candidate.lambda_id}"

        # Infer module name from Lambda ID (e.g., "Lambda_171" → "Engine171")
        lambda_number = candidate.lambda_id.replace("Lambda_", "")
        module_name = f"Engine{lambda_number}"
        vo_name = f"{module_name}Input"

        return {
            "lambda_id": candidate.lambda_id,
            "module_name": module_name,
            "vo_name": vo_name,
            "description": description,
            "lambda_number": lambda_number,
        }

    def generate_domain(
        self,
        metadata: dict[str, str],
    ) -> str:
        """Generate Domain VO as Python code.

        Parameters
        ----------
        metadata:
            Parsed prototype metadata from parse_prototype().

        Returns
        -------
        str:
            Valid Python code for a frozen dataclass VO.

        Example Output:
        ---------------
        ```python
        from __future__ import annotations

        from dataclasses import dataclass

        @dataclass(frozen=True, slots=True)
        class Engine171Input:
            \"\"\"Input for Engine171.\"\"\"
            query: str
        ```
        """
        vo_name = metadata["vo_name"]
        description = f"Input for {metadata['module_name']}."

        # For now, generate a simple VO with a single field
        # Future: extract actual fields from prototype analysis
        imports = [make_import("dataclasses", ["dataclass"])]

        vo_class = make_frozen_dataclass(
            class_name=vo_name,
            fields=[("query", "str")],
            docstring=description,
        )

        module = make_module(
            imports=imports,
            body=[vo_class],
            docstring=f"Domain for {metadata['module_name']}.",
        )

        return ast.unparse(module)

    def generate_engine(
        self,
        metadata: dict[str, str],
    ) -> str:
        """Generate Sovereign Engine as Python code.

        Parameters
        ----------
        metadata:
            Parsed prototype metadata from parse_prototype().

        Returns
        -------
        str:
            Valid Python code for an Engine class with __slots__.

        Example Output:
        ---------------
        ```python
        from __future__ import annotations

        from anomalon_kernel.domain.metadata import ILogger

        class Engine171:
            \"\"\"Engine lifted from Lambda_171.\"\"\"
            __slots__ = ("_logger",)

            def __init__(self, logger: ILogger) -> None:
                self._logger = logger

            def process(self, query: str) -> str:
                \"\"\"Process query (placeholder).\"\"\"
                self._logger.info("processing", query=query)
                return f"Result for {query}"
        ```
        """
        engine_name = metadata["module_name"]
        description = f"Engine lifted from {metadata['lambda_id']}."

        imports = [make_import("anomalon_kernel.domain.metadata", ["ILogger"])]

        # Create process method
        process_method = ast.FunctionDef(
            name="process",
            args=ast.arguments(
                posonlyargs=[],
                args=[
                    ast.arg(arg="self", annotation=None),
                    ast.arg(arg="query", annotation=ast.Name(id="str", ctx=ast.Load())),
                ],
                kwonlyargs=[],
                kw_defaults=[],
                defaults=[],
            ),
            body=[
                # self._logger.info("processing", query=query)
                ast.Expr(
                    value=ast.Call(
                        func=ast.Attribute(
                            value=ast.Attribute(
                                value=ast.Name(id="self", ctx=ast.Load()),
                                attr="_logger",
                                ctx=ast.Load(),
                            ),
                            attr="info",
                            ctx=ast.Load(),
                        ),
                        args=[ast.Constant(value="processing")],
                        keywords=[
                            ast.keyword(
                                arg="query",
                                value=ast.Name(id="query", ctx=ast.Load()),
                            )
                        ],
                    )
                ),
                # return f"Result for {query}"
                ast.Return(
                    value=ast.JoinedStr(
                        values=[
                            ast.Constant(value="Result for "),
                            ast.FormattedValue(
                                value=ast.Name(id="query", ctx=ast.Load()),
                                conversion=-1,
                                format_spec=None,
                            ),
                        ]
                    )
                ),
            ],
            decorator_list=[],
            returns=ast.Name(id="str", ctx=ast.Load()),
        )
        ast.fix_missing_locations(process_method)

        # Add docstring to method
        process_method.body.insert(
            0,
            ast.Expr(value=ast.Constant(value="Process query (placeholder).")),
        )

        engine_class = make_engine_class(
            class_name=engine_name,
            dependencies=[("logger", "ILogger")],
            methods=[process_method],
            docstring=description,
        )

        module = make_module(
            imports=imports,
            body=[engine_class],
            docstring=f"Sovereign Engine: {engine_name}.",
        )

        return ast.unparse(module)

    def generate_tests(
        self,
        metadata: dict[str, str],
    ) -> str:
        """Generate pytest tests for the generated engine.

        Parameters
        ----------
        metadata:
            Parsed prototype metadata from parse_prototype().

        Returns
        -------
        str:
            Valid Python code for pytest tests.

        Example Output:
        ---------------
        ```python
        from __future__ import annotations

        from anomalon_kernel.omega_py.omega_engine.engine171 import Engine171
        from anomalon_kernel.infrastructure.logging import NullLogService

        def test_engine171_initialization() -> None:
            \"\"\"Engine171 initializes.\"\"\"
            logger = NullLogService()
            engine = Engine171(logger=logger)
            assert engine is not None

        def test_engine171_process() -> None:
            \"\"\"Engine171.process() returns result.\"\"\"
            logger = NullLogService()
            engine = Engine171(logger=logger)
            result = engine.process(query="test")
            assert "test" in result
        ```
        """
        engine_name = metadata["module_name"]
        engine_module = f"anomalon_kernel.engines.{engine_name.lower()}"

        imports = [
            make_import(engine_module, [engine_name]),
            make_import("anomalon_kernel.infrastructure.logging", ["NullLogService"]),
        ]

        # Test 1: Initialization
        init_test_body = [
            # logger = NullLogService()
            ast.Assign(
                targets=[ast.Name(id="logger", ctx=ast.Store())],
                value=ast.Call(
                    func=ast.Name(id="NullLogService", ctx=ast.Load()),
                    args=[],
                    keywords=[],
                ),
            ),
            # engine = Engine171(logger=logger)
            ast.Assign(
                targets=[ast.Name(id="engine", ctx=ast.Store())],
                value=ast.Call(
                    func=ast.Name(id=engine_name, ctx=ast.Load()),
                    args=[],
                    keywords=[
                        ast.keyword(
                            arg="logger",
                            value=ast.Name(id="logger", ctx=ast.Load()),
                        )
                    ],
                ),
            ),
            # assert engine is not None
            ast.Assert(
                test=ast.Compare(
                    left=ast.Name(id="engine", ctx=ast.Load()),
                    ops=[ast.IsNot()],
                    comparators=[ast.Constant(value=None)],
                ),
                msg=None,
            ),
        ]

        init_test = make_test_function(
            test_name=f"test_{engine_name.lower()}_initialization",
            body=init_test_body,
            docstring=f"{engine_name} initializes.",
        )

        # Test 2: Process method
        process_test_body = [
            # logger = NullLogger()
            ast.Assign(
                targets=[ast.Name(id="logger", ctx=ast.Store())],
                value=ast.Call(
                    func=ast.Name(id="NullLogger", ctx=ast.Load()),
                    args=[],
                    keywords=[],
                ),
            ),
            # engine = Engine171(logger=logger)
            ast.Assign(
                targets=[ast.Name(id="engine", ctx=ast.Store())],
                value=ast.Call(
                    func=ast.Name(id=engine_name, ctx=ast.Load()),
                    args=[],
                    keywords=[
                        ast.keyword(
                            arg="logger",
                            value=ast.Name(id="logger", ctx=ast.Load()),
                        )
                    ],
                ),
            ),
            # result = engine.process(query="test")
            ast.Assign(
                targets=[ast.Name(id="result", ctx=ast.Store())],
                value=ast.Call(
                    func=ast.Attribute(
                        value=ast.Name(id="engine", ctx=ast.Load()),
                        attr="process",
                        ctx=ast.Load(),
                    ),
                    args=[],
                    keywords=[
                        ast.keyword(arg="query", value=ast.Constant(value="test"))
                    ],
                ),
            ),
            # assert "test" in result
            ast.Assert(
                test=ast.Compare(
                    left=ast.Constant(value="test"),
                    ops=[ast.In()],
                    comparators=[ast.Name(id="result", ctx=ast.Load())],
                ),
                msg=None,
            ),
        ]

        process_test = make_test_function(
            test_name=f"test_{engine_name.lower()}_process",
            body=process_test_body,
            docstring=f"{engine_name}.process() returns result.",
        )

        module = make_module(
            imports=imports,
            body=[init_test, process_test],
            docstring=f"Tests for {engine_name}.",
        )

        return ast.unparse(module)


__all__ = ["CodeGenerator"]
