"""Identify an inventoried CPython cache by recompiling its reviewed source."""
import hashlib
import importlib.util
import io
import json
import marshal
from pathlib import Path
import struct
import sys
import types


def constant_key(value):
    if type(value) is tuple:
        return tuple, tuple(map(constant_key, value))
    if type(value) is frozenset:
        return frozenset, frozenset(map(constant_key, value))
    if type(value) is float:
        return float, struct.pack(">d", value)
    if type(value) is complex:
        return complex, struct.pack(">dd", value.real, value.imag)
    return type(value), value


def same_code(old, new):
    fields = ("co_argcount", "co_posonlyargcount", "co_kwonlyargcount", "co_nlocals",
              "co_stacksize", "co_flags", "co_code", "co_names", "co_varnames",
              "co_filename", "co_name", "co_qualname", "co_firstlineno", "co_linetable",
              "co_exceptiontable", "co_freevars", "co_cellvars")
    if any(getattr(old, key) != getattr(new, key) for key in fields):
        raise ValueError(f"different compiled fields in {old.co_qualname}")
    count = 1
    for a, b in zip(old.co_consts, new.co_consts, strict=True):
        if type(a) is not type(b):
            raise ValueError(f"different constant types in {old.co_qualname}")
        if isinstance(a, types.CodeType):
            count += same_code(a, b)
        elif constant_key(a) != constant_key(b):
            raise ValueError(f"different constants in {old.co_qualname}")
    return count


def inspect(record):
    raw = Path(record["cache"]).read_bytes()
    source = Path(record["source"]).read_bytes()
    if hashlib.sha256(raw).hexdigest() != record["cache_sha256"] or hashlib.sha256(source).hexdigest() != record["source_sha256"]:
        raise ValueError("source or cache changed")
    if sys.version_info[:2] != (3, 12) or raw[:4] != importlib.util.MAGIC_NUMBER:
        raise ValueError("wrong bytecode interpreter")
    flags, stamp, size = struct.unpack_from("<III", raw, 4)
    if flags != 0 or size != len(source):
        raise ValueError("cache header differs from supplied source size or expected timestamp format")
    stream = io.BytesIO(raw[16:])
    old = marshal.load(stream)
    if not isinstance(old, types.CodeType) or stream.read(1):
        raise ValueError("cache contains extra or invalid payload")
    if not old.co_filename.replace("\\", "/").endswith("/" + record["module"] + ".py"):
        raise ValueError("wrong embedded module filename")
    level = record["optimization"]
    new = compile(source, old.co_filename, "exec", dont_inherit=True, optimize=level)
    return {"code_objects": same_code(old, new), "optimization": level, "header_source_size": size,
            "header_timestamp": stamp, "embedded_filename": old.co_filename}


if __name__ == "__main__":
    print(json.dumps([inspect(record) for record in json.loads(sys.stdin.buffer.read())]))
