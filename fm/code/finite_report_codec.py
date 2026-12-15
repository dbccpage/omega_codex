"""Byte encodings of ordered aleph.finite-report.v1 rows with unsigned 64-bit fields.

A frame has a version byte (1), a tag byte (4 * task + method), an unsigned
minimal LEB128 row count and all source identifiers. Methods are raw values,
literal labels, packed labels and label runs. Canonical methods carry class
count followed by the value dictionary for the exact task only. Packed labels
use ceil(log2(classes)) bits, least significant first with zero padding.
Runs carry positive count then label. An equality frame answers position
equality and obstruction queries; an exact frame additionally reveals values.
"""

from dataclasses import dataclass
from itertools import groupby

from finite_report_ir import is_nat, normalize


TASKS = ("equality", "exact")
METHODS = ("raw", "literal", "packed", "runs")
U64_LIMIT = 1 << 64


class InvalidInput(ValueError):
    pass


class Unsupported(ValueError):
    pass


def uint(value):
    if not is_nat(value) or value >= U64_LIMIT:
        raise InvalidInput("expected an unsigned 64-bit integer")
    digits = bytearray()
    while value >= 128:
        digits.append(128 | (value & 127))
        value >>= 7
    digits.append(value)
    return digits


class Reader:
    def __init__(self, data):
        if not isinstance(data, bytes):
            raise InvalidInput("expected bytes")
        self.data = data
        self.pos = 0

    def take(self, count):
        end = self.pos + count
        if end > len(self.data):
            raise InvalidInput("truncated frame")
        result = self.data[self.pos:end]
        self.pos = end
        return result

    def uint(self):
        value = 0
        for position in range(10):
            digit = self.take(1)[0]
            value |= (digit & 127) << (7 * position)
            if digit < 128:
                if (position and digit == 0) or value >= U64_LIMIT:
                    raise InvalidInput("non-minimal or overflowing integer")
                return value
        raise InvalidInput("unterminated or overflowing integer")


def canonical(rows):
    try:
        labels = normalize(rows)
    except ValueError as error:
        raise InvalidInput(str(error)) from error
    if labels is None:
        raise InvalidInput("a source reported contradictory values")
    if any(field >= U64_LIMIT for row in rows for field in row):
        raise InvalidInput("row field exceeds the wire fragment")
    return labels


def encode(rows, task, method):
    if task not in TASKS or method not in METHODS:
        raise Unsupported("unknown task or method")
    if not isinstance(rows, list):
        raise InvalidInput("expected a list of rows")
    data = bytearray([1, TASKS.index(task) * len(METHODS) + METHODS.index(method)])
    data.extend(uint(len(rows)))
    if method == "raw":
        reports, values = {}, bytearray()
        for row in rows:
            if not isinstance(row, list) or len(row) != 2:
                raise InvalidInput("expected [source, value]")
            source, value = row
            data.extend(uint(source))
            values.extend(uint(value))
            if source in reports and reports[source] != value:
                raise InvalidInput("a source reported contradictory values")
            reports[source] = value
        return bytes(data + values)

    labels = canonical(rows)
    for source, _ in rows:
        data.extend(uint(source))
    classes = len(set(labels))
    data.extend(uint(classes))
    if task == "exact":
        dictionary = dict(zip(labels, (value for _, value in rows), strict=True))
        for label in range(classes):
            data.extend(uint(dictionary[label]))
    if method == "literal":
        for label in labels:
            data.extend(uint(label))
    elif method == "packed":
        width = max(classes - 1, 0).bit_length()
        packed = sum(label << (i * width) for i, label in enumerate(labels))
        data.extend(packed.to_bytes((len(rows) * width + 7) // 8, "little"))
    else:
        for label, run in groupby(labels):
            data.extend(uint(sum(1 for _ in run)))
            data.extend(uint(label))
    return bytes(data)


@dataclass
class Frame:
    sources: list
    labels: list
    values: list | None

    def index(self, i):
        if not is_nat(i) or i >= len(self.sources):
            raise InvalidInput("position outside the supplied enumeration")
        return i

    def same(self, i, j):
        return self.labels[self.index(i)] == self.labels[self.index(j)]

    def value(self, i):
        self.index(i)
        if self.values is None:
            raise Unsupported("exact value needs an exact frame")
        return self.values[i]


def decode(data):
    reader = Reader(data)
    if reader.take(1)[0] != 1:
        raise Unsupported("unknown version")
    task_id, method_id = divmod(reader.take(1)[0], len(METHODS))
    if task_id >= len(TASKS):
        raise Unsupported("unknown task or method tag")
    task, method = TASKS[task_id], METHODS[method_id]
    n = reader.uint()
    if n > len(data) - reader.pos:
        raise InvalidInput("missing source identifiers")
    sources = [reader.uint() for _ in range(n)]
    values = None
    if method == "raw":
        values = [reader.uint() for _ in range(n)]
        labels = canonical([[s, v] for s, v in zip(sources, values, strict=True)])
    else:
        classes = reader.uint()
        if classes > n or (classes == 0) != (n == 0):
            raise InvalidInput("invalid class count")
        dictionary = []
        if task == "exact":
            dictionary = [reader.uint() for _ in range(classes)]
            if len(set(dictionary)) != classes:
                raise InvalidInput("duplicate dictionary values")
        if method == "literal":
            labels = [reader.uint() for _ in range(n)]
        elif method == "packed":
            width = max(classes - 1, 0).bit_length()
            packed = int.from_bytes(reader.take((n * width + 7) // 8), "little")
            if packed >> (n * width):
                raise InvalidInput("nonzero packed padding")
            mask = (1 << width) - 1
            labels = [(packed >> (i * width)) & mask for i in range(n)]
        else:
            labels = []
            while len(labels) < n:
                count, label = reader.uint(), reader.uint()
                if not 0 < count <= n - len(labels) or labels and labels[-1] == label:
                    raise InvalidInput("invalid label run")
                labels.extend([label] * count)
        if len(set(labels)) != classes or any(label >= classes for label in labels):
            raise InvalidInput("labels do not cover the declared classes")
        if canonical([[s, v] for s, v in zip(sources, labels, strict=True)]) != labels:
            raise InvalidInput("labels are not in canonical last-occurrence order")
        if task == "exact":
            values = [dictionary[label] for label in labels]
    if reader.pos != len(data):
        raise InvalidInput("trailing data")
    return Frame(sources, labels, values if task == "exact" else None)
