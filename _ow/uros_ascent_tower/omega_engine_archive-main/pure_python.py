"""Pure-Python BLAKE3 (unkeyed, 32-byte digest) — portable correctness oracle.

Implements the official BLAKE3 compression and tree hashing for the modes
Omega uses: unkeyed hashing of arbitrary-length byte strings, incremental
updates, and 32-byte output. Based on the BLAKE3 specification and the
portable C reference (Apache 2.0 / CC0 dual license, BLAKE3-team).

This is deliberately independent of the PyPI ``blake3`` package
(that package is a Rust bridge; we do not use it).
"""

from __future__ import annotations

from typing import Final, List, Optional

OUT_LEN: Final[int] = 32
BLOCK_LEN: Final[int] = 64
CHUNK_LEN: Final[int] = 1024

# Flags (from blake3_impl.h)
CHUNK_START: Final[int] = 1 << 0
CHUNK_END: Final[int] = 1 << 1
PARENT: Final[int] = 1 << 2
ROOT: Final[int] = 1 << 3
KEYED_HASH: Final[int] = 1 << 4
DERIVE_KEY_CONTEXT: Final[int] = 1 << 5
DERIVE_KEY_MATERIAL: Final[int] = 1 << 6

IV: Final[List[int]] = [
    0x6A09E667,
    0xBB67AE85,
    0x3C6EF372,
    0xA54FF53A,
    0x510E527F,
    0x9B05688C,
    0x1F83D9AB,
    0x5BE0CD19,
]

MSG_PERMUTATION: Final[List[int]] = [
    2,
    6,
    3,
    10,
    7,
    0,
    4,
    13,
    1,
    11,
    12,
    5,
    9,
    14,
    15,
    8,
]


def _rotr32(x: int, n: int) -> int:
    return ((x >> n) | (x << (32 - n))) & 0xFFFFFFFF


def _g(state: List[int], a: int, b: int, c: int, d: int, mx: int, my: int) -> None:
    state[a] = (state[a] + state[b] + mx) & 0xFFFFFFFF
    state[d] = _rotr32(state[d] ^ state[a], 16)
    state[c] = (state[c] + state[d]) & 0xFFFFFFFF
    state[b] = _rotr32(state[b] ^ state[c], 12)
    state[a] = (state[a] + state[b] + my) & 0xFFFFFFFF
    state[d] = _rotr32(state[d] ^ state[a], 8)
    state[c] = (state[c] + state[d]) & 0xFFFFFFFF
    state[b] = _rotr32(state[b] ^ state[c], 7)


def _round(state: List[int], m: List[int]) -> None:
    # columns
    _g(state, 0, 4, 8, 12, m[0], m[1])
    _g(state, 1, 5, 9, 13, m[2], m[3])
    _g(state, 2, 6, 10, 14, m[4], m[5])
    _g(state, 3, 7, 11, 15, m[6], m[7])
    # diagonals
    _g(state, 0, 5, 10, 15, m[8], m[9])
    _g(state, 1, 6, 11, 12, m[10], m[11])
    _g(state, 2, 7, 8, 13, m[12], m[13])
    _g(state, 3, 4, 9, 14, m[14], m[15])


def _permute(m: List[int]) -> List[int]:
    return [m[i] for i in MSG_PERMUTATION]


def _words_from_le_bytes(block: bytes) -> List[int]:
    words: List[int] = []
    padded = block + b"\x00" * (BLOCK_LEN - len(block))
    for i in range(0, BLOCK_LEN, 4):
        words.append(
            padded[i]
            | (padded[i + 1] << 8)
            | (padded[i + 2] << 16)
            | (padded[i + 3] << 24)
        )
    return words


def compress(
    chaining_value: List[int],
    block_words: List[int],
    counter: int,
    block_len: int,
    flags: int,
) -> List[int]:
    state = [
        chaining_value[0],
        chaining_value[1],
        chaining_value[2],
        chaining_value[3],
        chaining_value[4],
        chaining_value[5],
        chaining_value[6],
        chaining_value[7],
        IV[0],
        IV[1],
        IV[2],
        IV[3],
        counter & 0xFFFFFFFF,
        (counter >> 32) & 0xFFFFFFFF,
        block_len,
        flags,
    ]
    m = list(block_words)
    for _ in range(7):
        _round(state, m)
        m = _permute(m)
    out: List[int] = []
    for i in range(8):
        out.append(state[i] ^ state[i + 8])
    for i in range(8):
        out.append(state[i + 8] ^ chaining_value[i])
    return out


def _words_to_le_bytes(words: List[int], n: int = OUT_LEN) -> bytes:
    out = bytearray()
    for w in words:
        out.append(w & 0xFF)
        out.append((w >> 8) & 0xFF)
        out.append((w >> 16) & 0xFF)
        out.append((w >> 24) & 0xFF)
        if len(out) >= n:
            break
    return bytes(out[:n])


class _Output:
    __slots__ = ("input_chaining_value", "block_words", "counter", "block_len", "flags")

    def __init__(
        self,
        input_chaining_value: List[int],
        block_words: List[int],
        counter: int,
        block_len: int,
        flags: int,
    ) -> None:
        self.input_chaining_value = input_chaining_value
        self.block_words = block_words
        self.counter = counter
        self.block_len = block_len
        self.flags = flags

    def chaining_value(self) -> List[int]:
        return compress(
            self.input_chaining_value,
            self.block_words,
            self.counter,
            self.block_len,
            self.flags,
        )[:8]

    def root_output_bytes(self, length: int = OUT_LEN) -> bytes:
        out = bytearray()
        counter = 0
        while len(out) < length:
            words = compress(
                self.input_chaining_value,
                self.block_words,
                counter,
                self.block_len,
                self.flags | ROOT,
            )
            out.extend(_words_to_le_bytes(words, 64))
            counter += 1
        return bytes(out[:length])


class _ChunkState:
    __slots__ = (
        "chaining_value",
        "chunk_counter",
        "block",
        "blocks_compressed",
        "flags",
    )

    def __init__(self, key: List[int], chunk_counter: int, flags: int) -> None:
        self.chaining_value = list(key)
        self.chunk_counter = chunk_counter
        self.block = bytearray()
        self.blocks_compressed = 0
        self.flags = flags

    def len(self) -> int:
        return BLOCK_LEN * self.blocks_compressed + len(self.block)

    def fill_buf(self, data: memoryview) -> memoryview:
        want = BLOCK_LEN - len(self.block)
        take = min(want, len(data))
        self.block.extend(data[:take])
        return data[take:]

    def start_flag(self) -> int:
        return CHUNK_START if self.blocks_compressed == 0 else 0

    def update(self, data: memoryview) -> None:
        while data:
            if len(self.block) == BLOCK_LEN:
                block_words = _words_from_le_bytes(bytes(self.block))
                self.chaining_value = compress(
                    self.chaining_value,
                    block_words,
                    self.chunk_counter,
                    BLOCK_LEN,
                    self.flags | self.start_flag(),
                )[:8]
                self.blocks_compressed += 1
                self.block = bytearray()
            data = self.fill_buf(data)

    def output(self) -> _Output:
        block_words = _words_from_le_bytes(bytes(self.block))
        return _Output(
            self.chaining_value,
            block_words,
            self.chunk_counter,
            len(self.block),
            self.flags | self.start_flag() | CHUNK_END,
        )


def _parent_output(
    left: List[int], right: List[int], key: List[int], flags: int
) -> _Output:
    block_words = left + right
    return _Output(key, block_words, 0, BLOCK_LEN, PARENT | flags)


def _parent_cv(
    left: List[int], right: List[int], key: List[int], flags: int
) -> List[int]:
    return _parent_output(left, right, key, flags).chaining_value()


class PureBlake3Hasher:
    """Incremental pure-Python BLAKE3 hasher (unkeyed, 32-byte default)."""

    __slots__ = (
        "chunk_state",
        "key",
        "cv_stack",
        "cv_stack_len",
        "flags",
    )

    def __init__(self) -> None:
        self.key = list(IV)
        self.flags = 0
        self.chunk_state = _ChunkState(self.key, 0, self.flags)
        self.cv_stack: List[Optional[List[int]]] = [None] * 54
        self.cv_stack_len = 0

    def _push_stack(self, cv: List[int]) -> None:
        self.cv_stack[self.cv_stack_len] = cv
        self.cv_stack_len += 1

    def _pop_stack(self) -> List[int]:
        self.cv_stack_len -= 1
        cv = self.cv_stack[self.cv_stack_len]
        assert cv is not None
        return cv

    def _add_chunk_cv(self, new_cv: List[int], total_chunks: int) -> None:
        while total_chunks & 1 == 0:
            new_cv = _parent_cv(self._pop_stack(), new_cv, self.key, self.flags)
            total_chunks >>= 1
        self._push_stack(new_cv)

    def update(self, data: bytes | bytearray | memoryview) -> "PureBlake3Hasher":
        if not data:
            return self
        mv = memoryview(data)
        while mv:
            if self.chunk_state.len() == CHUNK_LEN:
                chunk_cv = self.chunk_state.output().chaining_value()
                total_chunks = self.chunk_state.chunk_counter + 1
                self._add_chunk_cv(chunk_cv, total_chunks)
                self.chunk_state = _ChunkState(self.key, total_chunks, self.flags)
            want = CHUNK_LEN - self.chunk_state.len()
            take = min(want, len(mv))
            self.chunk_state.update(mv[:take])
            mv = mv[take:]
        return self

    def digest(self, length: int = OUT_LEN) -> bytes:
        output = self.chunk_state.output()
        parent_nodes_remaining = self.cv_stack_len
        while parent_nodes_remaining > 0:
            parent_nodes_remaining -= 1
            left = self.cv_stack[parent_nodes_remaining]
            assert left is not None
            output = _parent_output(
                left,
                output.chaining_value(),
                self.key,
                self.flags,
            )
        return output.root_output_bytes(length)

    def hexdigest(self, length: int = OUT_LEN) -> str:
        return self.digest(length).hex()


def pure_blake3_digest(
    data: bytes | bytearray | memoryview, length: int = OUT_LEN
) -> bytes:
    return PureBlake3Hasher().update(data).digest(length)


def pure_blake3_hex(data: bytes | bytearray | memoryview, length: int = OUT_LEN) -> str:
    return pure_blake3_digest(data, length).hex()


__all__ = [
    "OUT_LEN",
    "PureBlake3Hasher",
    "pure_blake3_digest",
    "pure_blake3_hex",
]
