"""
--- yaml
id: T003
title: koroviev
file_name: koroviev.py
file_location: anomalon_kernel/application/engines/
status: Kinetic
invariance_level: Tier 3
logic_system: Translation & Interpretation
substrate: Python
sovereign_header:
  agent: Koroviev (The Interpreter)
  mandate: Polyglot Translation (Rust <-> Python)
  tier: 3
  family: retinue
  protocols:
    - FFI Bridge (PyO3)
    - Python AST -> Rust Source
    - Prompt Translation (Text -> DSL)
---

KOROVIEV ENGINE (T003)
======================

The Interpreter: Responsible for the translation layer between the Python "Goo"
and the Rust "Diamond".

Architecture:
    KorovievEngine (Python orchestrator)
        |
        +--> TypeMapper: Python type hints -> Rust types
        +--> FunctionTranslator: Python functions -> Rust fns
        +--> StructTranslator: Python dataclasses -> Rust structs
        +--> BindingGenerator: Rust fns -> #[pyfunction] wrappers
        |
        +--> [FUTURE] crates/koroviev (Rust via PyO3) for heavy lifting

"I am merely an interpreter."
"""

from __future__ import annotations

import ast
import textwrap
from dataclasses import dataclass, field
from enum import Enum
from pathlib import Path

import logging

from anomalon_kernel.domain.primitives.result import Failure, Result, Success

logger = logging.getLogger(__name__)

# ---------------------------------------------------------------------------
# Data Types
# ---------------------------------------------------------------------------

class TranslationMode(Enum):
    """How aggressively to translate."""
    SCAFFOLD = "scaffold"       # Types + signatures only (stubs)
    FAITHFUL = "faithful"       # 1:1 logic translation
    IDIOMATIC = "idiomatic"     # Rust-idiomatic rewrite

@dataclass
class TranslationRequest:
    """Request to translate Python code to Rust."""
    source_code: str
    target_module: str
    mode: TranslationMode = TranslationMode.SCAFFOLD
    create_bindings: bool = True
    include_tests: bool = False

@dataclass
class RustFunction:
    """A translated Rust function."""
    name: str
    signature: str
    body: str
    is_public: bool = True
    is_async: bool = False
    docstring: str = ""

@dataclass
class RustStruct:
    """A translated Rust struct."""
    name: str
    fields: list[tuple[str, str]]  # (name, type)
    derives: list[str] = field(default_factory=lambda: ["Debug", "Clone"])
    is_public: bool = True
    docstring: str = ""

@dataclass
class RustArtifact:
    """Complete generated Rust code artifact."""
    module_name: str
    rust_code: str
    structs: list[RustStruct] = field(default_factory=list)
    functions: list[RustFunction] = field(default_factory=list)
    bindings_code: str | None = None
    cargo_toml_fragment: str | None = None
    warnings: list[str] = field(default_factory=list)

@dataclass
class TranslationReport:
    """Summary of what was translated."""
    source_functions: int = 0
    source_classes: int = 0
    translated_functions: int = 0
    translated_structs: int = 0
    skipped: list[str] = field(default_factory=list)
    warnings: list[str] = field(default_factory=list)

# ---------------------------------------------------------------------------
# Type Mapping: Python -> Rust
# ---------------------------------------------------------------------------

class TypeMapper:
    """
    Maps Python type annotations to Rust types.

    Handles:
        - Primitives: int -> i64, float -> f64, str -> String, bool -> bool
        - Collections: list[T] -> Vec<T>, dict[K,V] -> HashMap<K,V>
        - Optional: T | None -> Option<T>
        - Result: Result[T, E] -> Result<T, E>
        - Custom types: preserved as-is (assumed to exist in Rust)
    """

    PRIMITIVE_MAP: dict[str, str] = {
        "int": "i64",
        "float": "f64",
        "str": "String",
        "bool": "bool",
        "bytes": "Vec<u8>",
        "None": "()",
        "NoneType": "()",
        "Any": "serde_json::Value",
    }

    COLLECTION_MAP: dict[str, str] = {
        "list": "Vec",
        "List": "Vec",
        "dict": "HashMap",
        "Dict": "HashMap",
        "set": "HashSet",
        "Set": "HashSet",
        "tuple": "(",           # special handling
        "Tuple": "(",
        "frozenset": "HashSet",
    }

    def map_type(self, annotation: ast.expr) -> str:
        """Convert a Python type annotation AST node to a Rust type string."""
        if isinstance(annotation, ast.Constant):
            # Literal type like None
            if annotation.value is None:
                return "()"
            return str(annotation.value)

        if isinstance(annotation, ast.Name):
            name = annotation.id
            if name in self.PRIMITIVE_MAP:
                return self.PRIMITIVE_MAP[name]
            # Custom type: assume it exists in Rust
            return name

        if isinstance(annotation, ast.Attribute):
            # e.g., pathlib.Path -> PathBuf
            full_name = ast.unparse(annotation)
            if full_name == "pathlib.Path":
                return "PathBuf"
            return full_name.replace(".", "::")

        if isinstance(annotation, ast.Subscript):
            return self._map_generic(annotation)

        if isinstance(annotation, ast.BinOp) and isinstance(annotation.op, ast.BitOr):
            # X | Y  union type -> translate as enum or first type
            left = self.map_type(annotation.left)
            right = self.map_type(annotation.right)
            if right == "()":
                return f"Option<{left}>"
            return f"/* Union({left}, {right}) */"

        # Fallback
        return f"/* {ast.unparse(annotation)} */"

    def _map_generic(self, node: ast.Subscript) -> str:
        """Map generic types like list[int], dict[str, int], T | None."""
        base = node.value
        if isinstance(base, ast.Name):
            base_name = base.id
        elif isinstance(base, ast.Attribute):
            base_name = ast.unparse(base)
        else:
            return f"/* {ast.unparse(node)} */"

        # T | None -> Option<T>
        if base_name == "Optional":
            inner = self._get_subscript_args(node)
            if inner:
                return f"Option<{self.map_type(inner[0])}>"
            return "Option<()>"

        # Result[T, E] -> Result<T, E>
        if base_name == "Result":
            args = self._get_subscript_args(node)
            if len(args) >= 2:
                ok_type = self.map_type(args[0])
                err_type = self.map_type(args[1])
                return f"Result<{ok_type}, {err_type}>"
            elif len(args) == 1:
                return f"Result<{self.map_type(args[0])}, String>"
            return "Result<(), String>"

        # Collections
        if base_name in self.COLLECTION_MAP:
            rust_base = self.COLLECTION_MAP[base_name]
            args = self._get_subscript_args(node)

            if base_name in ("tuple", "Tuple"):
                mapped = ", ".join(self.map_type(a) for a in args)
                return f"({mapped})"

            mapped = ", ".join(self.map_type(a) for a in args)
            return f"{rust_base}<{mapped}>"

        # Unknown generic
        args = self._get_subscript_args(node)
        mapped = ", ".join(self.map_type(a) for a in args)
        return f"{base_name}<{mapped}>"

    def _get_subscript_args(self, node: ast.Subscript) -> list[ast.expr]:
        """Extract type arguments from a subscript (e.g., list[int] -> [int])."""
        slice_node = node.slice
        if isinstance(slice_node, ast.Tuple):
            return list(slice_node.elts)
        return [slice_node]

# ---------------------------------------------------------------------------
# Function Translator
# ---------------------------------------------------------------------------

class FunctionTranslator:
    """Translates Python function definitions to Rust functions."""

    def __init__(self, type_mapper: TypeMapper, mode: TranslationMode):
        self.type_mapper = type_mapper
        self.mode = mode

    def translate(self, node: ast.FunctionDef | ast.AsyncFunctionDef) -> RustFunction:
        """Translate a Python function to a Rust function."""
        name = self._rust_fn_name(node.name)
        is_async = isinstance(node, ast.AsyncFunctionDef)
        docstring = ast.get_docstring(node) or ""

        # Build parameter list
        params = self._translate_params(node.args)

        # Build return type
        return_type = self._translate_return(node)

        # Build signature
        async_kw = "async " if is_async else ""
        pub_kw = "pub " if not node.name.startswith("_") else ""
        sig = f"{pub_kw}{async_kw}fn {name}({params}) -> {return_type}"

        # Build body
        if self.mode == TranslationMode.SCAFFOLD:
            body = "    todo!()"
        else:
            body = self._translate_body(node)

        return RustFunction(
            name=name,
            signature=sig,
            body=body,
            is_public=not node.name.startswith("_"),
            is_async=is_async,
            docstring=docstring,
        )

    def _rust_fn_name(self, py_name: str) -> str:
        """Python function names are already snake_case, just strip dunder."""
        if py_name.startswith("__") and py_name.endswith("__"):
            # Magic methods -> special handling
            mapping = {
                "__init__": "new",
                "__str__": "to_string",
                "__repr__": "fmt",
                "__len__": "len",
                "__eq__": "eq",
                "__hash__": "hash",
                "__iter__": "iter",
                "__next__": "next",
            }
            return mapping.get(py_name, py_name.strip("_"))
        return py_name.lstrip("_")

    def _translate_params(self, args: ast.arguments) -> str:
        """Translate Python function parameters to Rust."""
        params: list[str] = []
        for arg in args.args:
            if arg.arg == "self":
                params.append("&self")
                continue
            if arg.arg == "cls":
                continue  # class methods -> associated functions

            if arg.annotation:
                rust_type = self.type_mapper.map_type(arg.annotation)
                # Use references for String and Vec to avoid moves
                if rust_type == "String":
                    rust_type = "&str"
                elif rust_type.startswith("Vec<"):
                    rust_type = f"&[{rust_type[4:-1]}]"
                params.append(f"{arg.arg}: {rust_type}")
            else:
                params.append(f"{arg.arg}: /* inferred */")

        return ", ".join(params)

    def _translate_return(self, node: ast.FunctionDef) -> str:
        """Translate Python return type annotation."""
        if node.returns:
            return self.type_mapper.map_type(node.returns)
        # Check if function body has return statements
        for child in ast.walk(node):
            if isinstance(child, ast.Return) and child.value is not None:
                return "/* inferred */"
        return "()"

    def _translate_body(self, node: ast.FunctionDef) -> str:
        """Translate function body (faithful mode)."""
        lines: list[str] = []
        for stmt in node.body:
            # Skip docstrings
            if isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Constant):
                if isinstance(stmt.value.value, str):
                    continue

            translated = self._translate_stmt(stmt)
            lines.append(f"    {translated}")

        return "\n".join(lines) if lines else "    todo!()"

    def _translate_stmt(self, stmt: ast.stmt) -> str:
        """Translate a single Python statement to Rust."""
        if isinstance(stmt, ast.Return):
            if stmt.value:
                return f"return {self._translate_expr(stmt.value)};"
            return "return;"

        if isinstance(stmt, ast.Assign):
            targets = ", ".join(ast.unparse(t) for t in stmt.targets)
            value = self._translate_expr(stmt.value)
            return f"let {targets} = {value};"

        if isinstance(stmt, ast.AnnAssign):
            target = ast.unparse(stmt.target)
            rust_type = self.type_mapper.map_type(stmt.annotation) if stmt.annotation else "/* ? */"
            if stmt.value:
                value = self._translate_expr(stmt.value)
                return f"let {target}: {rust_type} = {value};"
            return f"let {target}: {rust_type};"

        if isinstance(stmt, ast.If):
            test = self._translate_expr(stmt.test)
            return f"if {test} {{ todo!() }}"

        if isinstance(stmt, ast.For):
            target = ast.unparse(stmt.target)
            iter_expr = self._translate_expr(stmt.iter)
            return f"for {target} in {iter_expr} {{ todo!() }}"

        if isinstance(stmt, ast.Raise):
            if stmt.exc:
                return f'return Err("{ast.unparse(stmt.exc)}".into());'
            return 'return Err("raised".into());'

        if isinstance(stmt, ast.Pass):
            return "// pass"

        if isinstance(stmt, ast.Expr):
            return f"{self._translate_expr(stmt.value)};"

        # Fallback: comment out the Python
        return f"// TODO: {ast.unparse(stmt)}"

    def _translate_expr(self, expr: ast.expr) -> str:
        """Translate a Python expression to Rust."""
        if isinstance(expr, ast.Constant):
            if isinstance(expr.value, str):
                escaped = expr.value.replace('"', '\\"')
                return f'"{escaped}".to_string()'
            if isinstance(expr.value, bool):
                return "true" if expr.value else "false"
            if expr.value is None:
                return "None"
            return str(expr.value)

        if isinstance(expr, ast.Name):
            return expr.id

        if isinstance(expr, ast.Call):
            func = self._translate_expr(expr.func)
            args = ", ".join(self._translate_expr(a) for a in expr.args)
            return f"{func}({args})"

        if isinstance(expr, ast.Attribute):
            value = self._translate_expr(expr.value)
            return f"{value}.{expr.attr}"

        if isinstance(expr, ast.List):
            elts = ", ".join(self._translate_expr(e) for e in expr.elts)
            return f"vec![{elts}]"

        if isinstance(expr, ast.Dict):
            pairs: list[str] = []
            for k, v in zip(expr.keys, expr.values):
                if k is not None and v is not None:
                    pairs.append(f"({self._translate_expr(k)}, {self._translate_expr(v)})")
            inner = ", ".join(pairs)
            return f"HashMap::from([{inner}])"

        if isinstance(expr, ast.BoolOp):
            op = " && " if isinstance(expr.op, ast.And) else " || "
            return op.join(self._translate_expr(v) for v in expr.values)

        if isinstance(expr, ast.Compare):
            left = self._translate_expr(expr.left)
            parts = [left]
            for op, comp in zip(expr.ops, expr.comparators):
                rust_op = self._cmp_op(op)
                parts.append(f"{rust_op} {self._translate_expr(comp)}")
            return " ".join(parts)

        if isinstance(expr, ast.BinOp):
            left = self._translate_expr(expr.left)
            right = self._translate_expr(expr.right)
            op = self._bin_op(expr.op)
            return f"{left} {op} {right}"

        if isinstance(expr, ast.UnaryOp):
            operand = self._translate_expr(expr.operand)
            if isinstance(expr.op, ast.Not):
                return f"!{operand}"
            if isinstance(expr.op, ast.USub):
                return f"-{operand}"
            return f"/* unary */ {operand}"

        if isinstance(expr, ast.IfExp):
            test = self._translate_expr(expr.test)
            body = self._translate_expr(expr.body)
            orelse = self._translate_expr(expr.orelse)
            return f"if {test} {{ {body} }} else {{ {orelse} }}"

        if isinstance(expr, ast.JoinedStr):
            # f-string -> format!()
            parts: list[str] = []
            args: list[str] = []
            for value in expr.values:
                if isinstance(value, ast.Constant):
                    parts.append(str(value.value).replace("{", "{{").replace("}", "}}"))
                elif isinstance(value, ast.FormattedValue):
                    parts.append("{}")
                    args.append(self._translate_expr(value.value))
            fmt_str = "".join(parts)
            if args:
                return f'format!("{fmt_str}", {", ".join(args)})'
            return f'"{fmt_str}".to_string()'

        # Fallback
        return f"/* {ast.unparse(expr)} */"

    def _cmp_op(self, op: ast.cmpop) -> str:
        """Map Python comparison operators to Rust."""
        mapping = {
            ast.Eq: "==", ast.NotEq: "!=", ast.Lt: "<", ast.LtE: "<=",
            ast.Gt: ">", ast.GtE: ">=", ast.Is: "==", ast.IsNot: "!=",
            ast.In: "/* in */", ast.NotIn: "/* not in */",
        }
        return mapping.get(type(op), "/* ? */")

    def _bin_op(self, op: ast.operator) -> str:
        """Map Python binary operators to Rust."""
        mapping = {
            ast.Add: "+", ast.Sub: "-", ast.Mult: "*", ast.Div: "/",
            ast.Mod: "%", ast.Pow: ".pow", ast.FloorDiv: "/",
            ast.BitAnd: "&", ast.BitOr: "|", ast.BitXor: "^",
            ast.LShift: "<<", ast.RShift: ">>",
        }
        return mapping.get(type(op), "/* ? */")

# ---------------------------------------------------------------------------
# Struct Translator (dataclass -> struct)
# ---------------------------------------------------------------------------

class StructTranslator:
    """Translates Python dataclasses to Rust structs."""

    def __init__(self, type_mapper: TypeMapper):
        self.type_mapper = type_mapper

    def translate(self, node: ast.ClassDef) -> RustStruct | None:
        """Translate a Python class to a Rust struct if it's a dataclass."""
        # Check for @dataclass decorator
        is_dataclass = any(
            (isinstance(d, ast.Name) and d.id == "dataclass")
            or (isinstance(d, ast.Call) and isinstance(d.func, ast.Name) and d.func.id == "dataclass")
            for d in node.decorator_list
        )

        if not is_dataclass:
            return None

        name = node.name
        docstring = ast.get_docstring(node) or ""

        # Extract fields from class body
        fields: list[tuple[str, str]] = []
        for stmt in node.body:
            if isinstance(stmt, ast.AnnAssign) and isinstance(stmt.target, ast.Name):
                field_name = stmt.target.id
                if stmt.annotation:
                    rust_type = self.type_mapper.map_type(stmt.annotation)
                else:
                    rust_type = "/* unknown */"
                fields.append((field_name, rust_type))

        # Determine derives
        derives = ["Debug", "Clone"]
        # Check for frozen=True -> add PartialEq, Eq
        for d in node.decorator_list:
            if isinstance(d, ast.Call):
                for kw in d.keywords:
                    if kw.arg == "frozen" and isinstance(kw.value, ast.Constant) and kw.value.value:
                        derives.extend(["PartialEq", "Eq", "Hash"])

        return RustStruct(
            name=name,
            fields=fields,
            derives=derives,
            is_public=not name.startswith("_"),
            docstring=docstring,
        )

# ---------------------------------------------------------------------------
# Binding Generator (PyO3)
# ---------------------------------------------------------------------------

class BindingGenerator:
    """Generates PyO3 bindings for translated Rust code."""

    def generate_module(
        self,
        module_name: str,
        functions: list[RustFunction],
        structs: list[RustStruct],
    ) -> str:
        """Generate a complete PyO3 module file."""
        lines: list[str] = [
            "use pyo3::prelude::*;",
            "",
        ]

        # Struct bindings
        for s in structs:
            if s.is_public:
                lines.append("#[pyclass]")
                lines.append(f"#[derive({', '.join(s.derives)})]")
                lines.append(f"pub struct {s.name} {{")
                for fname, ftype in s.fields:
                    lines.append("    #[pyo3(get, set)]")
                    lines.append(f"    pub {fname}: {ftype},")
                lines.append("}")
                lines.append("")

        # Function bindings
        for f in functions:
            if f.is_public:
                lines.append("#[pyfunction]")
                lines.append(f"{f.signature} {{")
                lines.append(f"{f.body}")
                lines.append("}")
                lines.append("")

        # Module registration
        lines.append("#[pymodule]")
        lines.append(f"fn {module_name}(_py: Python, m: &Bound<'_, PyModule>) -> PyResult<()> {{")
        for f in functions:
            if f.is_public:
                lines.append(f"    m.add_function(wrap_pyfunction!({f.name}, m)?)?;")
        for s in structs:
            if s.is_public:
                lines.append(f"    m.add_class::<{s.name}>()?;")
        lines.append("    Ok(())")
        lines.append("}")

        return "\n".join(lines)

# ---------------------------------------------------------------------------
# Koroviev Engine (Orchestrator)
# ---------------------------------------------------------------------------

class KorovievEngine:
    """
    KOROVIEV ENGINE (T003) — The Interpreter
    ==========================================

    Orchestrates the translation of Python source code into Rust,
    including PyO3 bindings for FFI.

    Usage::

        engine = KorovievEngine()
        result = engine.translate(TranslationRequest(
            source_code=open("my_module.py").read(),
            target_module="my_module",
            mode=TranslationMode.SCAFFOLD,
        ))
        if result.is_ok:
            artifact = result.unwrap()
            print(artifact.rust_code)
    """

    def __init__(self) -> None:
        self.type_mapper = TypeMapper()

    def translate(self, request: TranslationRequest) -> Result[RustArtifact, str]:
        """
        Translate Python source code to a Rust module.

        Returns Success[RustArtifact] or Failure[str].
        """
        logger.info("Koroviev: Translation begins",
                    extra={"module": request.target_module, "mode": request.mode.value})

        # Parse Python source
        try:
            tree = ast.parse(request.source_code)
        except SyntaxError as e:
            return Failure(f"Python Syntax Error: {e}")

        fn_translator = FunctionTranslator(self.type_mapper, request.mode)
        struct_translator = StructTranslator(self.type_mapper)

        translated_functions: list[RustFunction] = []
        translated_structs: list[RustStruct] = []
        warnings: list[str] = []

        # Walk the AST
        for node in ast.iter_child_nodes(tree):
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                rust_fn = fn_translator.translate(node)
                translated_functions.append(rust_fn)

            elif isinstance(node, ast.ClassDef):
                rust_struct = struct_translator.translate(node)
                if rust_struct:
                    translated_structs.append(rust_struct)
                else:
                    warnings.append(
                        f"Class '{node.name}' is not a dataclass — skipped. "
                        f"Only @dataclass classes are translated to Rust structs."
                    )

        # Assemble Rust source
        rust_code = self._assemble_rust(
            request.target_module,
            translated_functions,
            translated_structs,
            warnings,
        )

        # Generate bindings if requested
        bindings_code = None
        if request.create_bindings:
            binding_gen = BindingGenerator()
            bindings_code = binding_gen.generate_module(
                request.target_module,
                translated_functions,
                translated_structs,
            )

        # Cargo.toml fragment
        cargo_fragment = self._cargo_fragment(request.target_module)

        artifact = RustArtifact(
            module_name=request.target_module,
            rust_code=rust_code,
            structs=translated_structs,
            functions=translated_functions,
            bindings_code=bindings_code,
            cargo_toml_fragment=cargo_fragment,
            warnings=warnings,
        )

        logger.info("Koroviev: Translation complete",
                    extra={"functions": len(translated_functions), "structs": len(translated_structs), "warnings": len(warnings)})

        return Success(artifact)

    def translate_file(self, source_path: Path, target_module: str | None = None) -> Result[RustArtifact, str]:
        """Convenience: translate a Python file."""
        if not source_path.exists():
            return Failure(f"Source file not found: {source_path}")

        source_code = source_path.read_text(encoding="utf-8")
        module = target_module or source_path.stem

        return self.translate(TranslationRequest(
            source_code=source_code,
            target_module=module,
            mode=TranslationMode.SCAFFOLD,
        ))

    def _assemble_rust(
        self,
        module_name: str,
        functions: list[RustFunction],
        structs: list[RustStruct],
        warnings: list[str],
    ) -> str:
        """Assemble the final Rust source code."""
        lines: list[str] = [
            f"//! Module `{module_name}` — generated by Koroviev (The Interpreter)",
            "//! Source: Python -> Rust translation",
            "//!",
            "//! WARNING: This is auto-generated code. Review before committing.",
            "",
            "use std::collections::HashMap;",
            "",
        ]

        # Warnings as comments
        if warnings:
            lines.append("// --- Translation Warnings ---")
            for w in warnings:
                lines.append(f"// WARN: {w}")
            lines.append("")

        # Structs
        for s in structs:
            if s.docstring:
                for doc_line in s.docstring.splitlines():
                    lines.append(f"/// {doc_line}")
            lines.append(f"#[derive({', '.join(s.derives)})]")
            pub = "pub " if s.is_public else ""
            lines.append(f"{pub}struct {s.name} {{")
            for fname, ftype in s.fields:
                lines.append(f"    pub {fname}: {ftype},")
            lines.append("}")
            lines.append("")

        # Functions
        for f in functions:
            if f.docstring:
                for doc_line in f.docstring.splitlines():
                    lines.append(f"/// {doc_line}")
            lines.append(f"{f.signature} {{")
            lines.append(f"{f.body}")
            lines.append("}")
            lines.append("")

        return "\n".join(lines)

    def _cargo_fragment(self, module_name: str) -> str:
        """Generate a Cargo.toml fragment for the translated module."""
        return textwrap.dedent(f"""\
            [package]
            name = "{module_name}"
            version = "0.1.0"
            edition = "2021"

            [lib]
            name = "{module_name}"
            crate-type = ["cdylib", "rlib"]

            [dependencies]
            pyo3 = {{ version = "0.24.1", features = ["extension-module"] }}
            serde = {{ version = "1.0", features = ["derive"] }}
            serde_json = "1.0"
        """)
