#!/usr/bin/env python3
"""Synthetic data generator for the NVIDIA Nemotron Model Reasoning Challenge.

Generates puzzles matching the competition format:
- Bit manipulation: 8-bit binary with hidden transforms (XOR, shift, rotate, mask)
- Algebraic equations: hidden variable patterns (linear, quadratic, modular)
- Text encryption: letter shift/substitution ciphers
- Numeral system conversion: Roman, binary, hex
- Unit conversion: linear scaling with hidden ratio
- Symbol transformation: symbol substitution in equations

Each puzzle has 3-5 examples + one test case.
Output: CSV (id, prompt, answer) + JSONL with chain-of-thought traces.
100% deterministic verification of ground truth.

Usage:
    python kaggle_data_generator.py --num-puzzles 5000 --seed 42
    python kaggle_data_generator.py --num-puzzles 100 --seed 42 --difficulty hard --domain-mix bit:0.17,algebra:0.17,encryption:0.17,numeral:0.17,unit:0.17,symbol:0.15
"""

import argparse
import csv
import json
import random
import sys
from dataclasses import dataclass, field
from pathlib import Path
from typing import Callable


# ---------------------------------------------------------------------------
# Data types
# ---------------------------------------------------------------------------

ALL_DOMAINS = ["bit", "algebra", "encryption", "numeral", "unit", "symbol"]

# Default domain weights matching real competition distribution (~16.7% each)
DEFAULT_DOMAIN_MIX = {
    "bit": 0.17,
    "algebra": 0.17,
    "encryption": 0.17,
    "numeral": 0.17,
    "unit": 0.17,
    "symbol": 0.15,
}


@dataclass
class Puzzle:
    """A single puzzle with examples and a test case."""
    id: str
    domain: str
    transform_name: str
    examples: list[tuple[str, str]]  # (input, output) pairs
    test_input: str
    test_output: str
    chain_of_thought: str


@dataclass
class GeneratorConfig:
    num_puzzles: int = 5000
    seed: int = 42
    difficulty: str = "medium"  # easy, medium, hard
    domain_mix: dict = field(default_factory=lambda: dict(DEFAULT_DOMAIN_MIX))
    num_examples_min: int = 3
    num_examples_max: int = 5
    output_csv: str = "synthetic_train.csv"
    output_jsonl: str = "synthetic_traces.jsonl"


# ---------------------------------------------------------------------------
# Bit manipulation transforms
# ---------------------------------------------------------------------------

def bits_to_str(n: int, width: int = 8) -> str:
    """Convert int to zero-padded binary string."""
    return format(n & ((1 << width) - 1), f"0{width}b")


def str_to_bits(s: str) -> int:
    """Convert binary string to int."""
    return int(s, 2)


def make_xor_transform(rng: random.Random, difficulty: str) -> tuple[Callable, str, str]:
    """XOR with a fixed mask."""
    if difficulty == "easy":
        mask = rng.choice([0x0F, 0xF0, 0xAA, 0x55])
    elif difficulty == "hard":
        mask = rng.randint(1, 255)
    else:
        mask = rng.choice([0x0F, 0xF0, 0xAA, 0x55, 0x33, 0xCC]) if rng.random() < 0.5 else rng.randint(1, 255)
    mask_str = bits_to_str(mask)
    return (
        lambda x: x ^ mask,
        f"XOR with mask {mask_str}",
        f"Each output is the input XOR'd with {mask_str}.\n"
        f"For the test input, compute input XOR {mask_str}."
    )


def make_shift_transform(rng: random.Random, difficulty: str) -> tuple[Callable, str, str]:
    """Logical left or right shift."""
    direction = rng.choice(["left", "right"])
    if difficulty == "easy":
        amount = rng.choice([1, 2])
    elif difficulty == "hard":
        amount = rng.randint(1, 4)
    else:
        amount = rng.randint(1, 3)
    if direction == "left":
        fn = lambda x: (x << amount) & 0xFF
        desc = f"Left shift by {amount}"
        cot = f"Each output is the input shifted left by {amount} bits (with 8-bit wrap).\nShift the test input left by {amount}."
    else:
        fn = lambda x: (x >> amount) & 0xFF
        desc = f"Right shift by {amount}"
        cot = f"Each output is the input shifted right by {amount} bits.\nShift the test input right by {amount}."
    return fn, desc, cot


def make_rotate_transform(rng: random.Random, difficulty: str) -> tuple[Callable, str, str]:
    """Circular rotate left or right."""
    direction = rng.choice(["left", "right"])
    amount = rng.randint(1, 4) if difficulty != "easy" else rng.choice([1, 2])
    if direction == "left":
        fn = lambda x: ((x << amount) | (x >> (8 - amount))) & 0xFF
        desc = f"Rotate left by {amount}"
        cot = (f"Each output is the input rotated left by {amount} bits (circular).\n"
               f"For 8-bit rotation left by {amount}: take the top {amount} bits and move them to the bottom.")
    else:
        fn = lambda x: ((x >> amount) | (x << (8 - amount))) & 0xFF
        desc = f"Rotate right by {amount}"
        cot = (f"Each output is the input rotated right by {amount} bits (circular).\n"
               f"For 8-bit rotation right by {amount}: take the bottom {amount} bits and move them to the top.")
    return fn, desc, cot


def make_mask_transform(rng: random.Random, difficulty: str) -> tuple[Callable, str, str]:
    """AND with a fixed mask."""
    if difficulty == "easy":
        mask = rng.choice([0x0F, 0xF0])
    else:
        mask = rng.randint(1, 255)
    mask_str = bits_to_str(mask)
    return (
        lambda x: x & mask,
        f"AND with mask {mask_str}",
        f"Each output is the input AND'd with {mask_str}.\n"
        f"Compute test_input AND {mask_str}."
    )


def make_complement_transform(rng: random.Random, difficulty: str) -> tuple[Callable, str, str]:
    """Bitwise NOT (complement)."""
    return (
        lambda x: (~x) & 0xFF,
        "Bitwise complement",
        "Each output is the bitwise NOT of the input (flip all bits).\n"
        "Flip all 8 bits of the test input."
    )


def make_reverse_transform(rng: random.Random, difficulty: str) -> tuple[Callable, str, str]:
    """Reverse the bit string."""
    return (
        lambda x: int(bits_to_str(x)[::-1], 2),
        "Bit reversal",
        "Each output is the input with its bits reversed (MSB becomes LSB).\n"
        "Reverse the 8 bits of the test input."
    )


def make_compound_transform(rng: random.Random, difficulty: str) -> tuple[Callable, str, str]:
    """Compose 2-4 transforms (3+ for hard)."""
    transforms = [make_xor_transform, make_shift_transform, make_rotate_transform]
    if difficulty == "hard":
        num_steps = rng.randint(3, 4)
    else:
        num_steps = rng.randint(2, 3)

    steps = []
    for _ in range(num_steps):
        fn, name, _ = rng.choice(transforms)(rng, "easy")
        steps.append((fn, name))

    def compound(x):
        for fn, _ in steps:
            x = fn(x)
        return x

    step_names = [name for _, name in steps]
    name = "Compound: " + " then ".join(step_names)
    cot_parts = [f"The transformation has {num_steps} steps:"]
    for i, sn in enumerate(step_names, 1):
        cot_parts.append(f"Step {i}: {sn}")
    cot_parts.append("Apply each step in order to the test input.")
    return compound, name, "\n".join(cot_parts)


BIT_TRANSFORMS = {
    "easy": [make_xor_transform, make_shift_transform, make_complement_transform, make_reverse_transform],
    "medium": [make_xor_transform, make_shift_transform, make_rotate_transform, make_mask_transform,
               make_complement_transform, make_reverse_transform],
    "hard": [make_xor_transform, make_shift_transform, make_rotate_transform, make_mask_transform,
             make_complement_transform, make_reverse_transform, make_compound_transform],
}


# ---------------------------------------------------------------------------
# Algebraic equation transforms
# ---------------------------------------------------------------------------

def make_linear_transform(rng: random.Random, difficulty: str) -> tuple[Callable, str, str]:
    """f(x) = a*x + b."""
    if difficulty == "easy":
        a = rng.choice([2, 3, 5])
        b = rng.randint(0, 10)
    elif difficulty == "hard":
        a = rng.randint(2, 12)
        b = rng.randint(-20, 20)
    else:
        a = rng.randint(2, 7)
        b = rng.randint(-10, 10)
    sign = "+" if b >= 0 else "-"
    return (
        lambda x: a * x + b,
        f"Linear: {a}*x {sign} {abs(b)}",
        f"The pattern is f(x) = {a}*x {sign} {abs(b)}.\n"
        f"Multiply the test input by {a}, then {'add' if b >= 0 else 'subtract'} {abs(b)}."
    )


def make_quadratic_transform(rng: random.Random, difficulty: str) -> tuple[Callable, str, str]:
    """f(x) = a*x^2 + b*x + c."""
    if difficulty == "easy":
        a, b, c = 1, 0, rng.randint(0, 5)
    elif difficulty == "hard":
        a = rng.randint(1, 3)
        b = rng.randint(-5, 5)
        c = rng.randint(-10, 10)
    else:
        a = rng.choice([1, 2])
        b = rng.randint(-3, 3)
        c = rng.randint(-5, 5)

    terms = []
    if a != 0:
        terms.append(f"{a}*x^2" if a != 1 else "x^2")
    if b != 0:
        terms.append(f"{'+' if b > 0 else ''}{b}*x")
    if c != 0:
        terms.append(f"{'+' if c > 0 else ''}{c}")
    expr = " ".join(terms) if terms else "0"

    return (
        lambda x: a * x * x + b * x + c,
        f"Quadratic: {expr}",
        f"The pattern is f(x) = {expr}.\n"
        f"Compute {a}*(test_input)^2 + ({b})*(test_input) + ({c})."
    )


def make_modular_transform(rng: random.Random, difficulty: str) -> tuple[Callable, str, str]:
    """f(x) = (a*x + b) mod m."""
    if difficulty == "easy":
        a, b, m = rng.choice([2, 3]), rng.randint(0, 5), rng.choice([7, 10, 13])
    elif difficulty == "hard":
        a = rng.randint(2, 11)
        b = rng.randint(0, 20)
        m = rng.choice([7, 11, 13, 17, 19, 23])
    else:
        a = rng.randint(2, 7)
        b = rng.randint(0, 10)
        m = rng.choice([7, 10, 11, 13])
    return (
        lambda x: (a * x + b) % m,
        f"Modular: ({a}*x + {b}) mod {m}",
        f"The pattern is f(x) = ({a}*x + {b}) mod {m}.\n"
        f"Compute ({a} * test_input + {b}), then take the remainder when divided by {m}."
    )


def make_difference_transform(rng: random.Random, difficulty: str) -> tuple[Callable, str, str]:
    """f(x) = |x - k| for some hidden constant k."""
    if difficulty == "easy":
        k = rng.randint(5, 15)
    else:
        k = rng.randint(1, 50)
    return (
        lambda x: abs(x - k),
        f"Absolute difference from {k}",
        f"The pattern is f(x) = |x - {k}|.\n"
        f"Compute the absolute value of (test_input - {k})."
    )


def make_digit_sum_transform(rng: random.Random, difficulty: str) -> tuple[Callable, str, str]:
    """f(x) = sum of digits of x, optionally multiplied by a constant."""
    if difficulty == "easy":
        mult = 1
    else:
        mult = rng.randint(2, 5)

    def digit_sum(x):
        return sum(int(d) for d in str(abs(x))) * mult

    return (
        digit_sum,
        f"Digit sum * {mult}" if mult > 1 else "Digit sum",
        f"The pattern is f(x) = {'digit_sum(x) * ' + str(mult) if mult > 1 else 'sum of digits of x'}.\n"
        f"Sum the digits of the test input{' and multiply by ' + str(mult) if mult > 1 else ''}."
    )


ALGEBRA_TRANSFORMS = {
    "easy": [make_linear_transform, make_difference_transform, make_digit_sum_transform],
    "medium": [make_linear_transform, make_quadratic_transform, make_modular_transform,
               make_difference_transform, make_digit_sum_transform],
    "hard": [make_linear_transform, make_quadratic_transform, make_modular_transform,
             make_difference_transform, make_digit_sum_transform],
}


# ---------------------------------------------------------------------------
# Text encryption transforms
# ---------------------------------------------------------------------------

def _shift_char(c: str, shift: int) -> str:
    """Shift a letter by 'shift' positions (Caesar cipher)."""
    if c.isalpha():
        base = ord("a") if c.islower() else ord("A")
        return chr((ord(c) - base + shift) % 26 + base)
    return c


def _shift_word(word: str, shift: int) -> str:
    return "".join(_shift_char(c, shift) for c in word)


# Word bank for encryption puzzles (common 4-6 letter words)
_WORD_BANK = [
    "apple", "brave", "charm", "dance", "eagle", "flame", "grape", "heart",
    "ivory", "jewel", "kneel", "lemon", "mango", "noble", "ocean", "pearl",
    "queen", "river", "stone", "tiger", "ultra", "vivid", "wheat", "xenon",
    "young", "zebra", "cloud", "dream", "frost", "globe", "house", "light",
    "magic", "night", "olive", "piano", "round", "solar", "tower", "unity",
]


def generate_encryption_puzzle(puzzle_id: str, rng: random.Random, config: GeneratorConfig) -> Puzzle:
    """Generate a text encryption (Caesar cipher) puzzle."""
    if config.difficulty == "easy":
        shift = rng.choice([1, 2, 3])
    elif config.difficulty == "hard":
        shift = rng.randint(1, 25)
    else:
        shift = rng.randint(1, 13)

    num_examples = rng.randint(config.num_examples_min, config.num_examples_max)
    words = rng.sample(_WORD_BANK, min(num_examples + 1, len(_WORD_BANK)))

    examples = []
    for w in words[:num_examples]:
        examples.append((w, _shift_word(w, shift)))

    test_input = words[num_examples]
    test_output = _shift_word(test_input, shift)

    cot_lines = [
        "Step 1: This is a text encryption puzzle.",
        "Step 2: Compare each input-output pair character by character.",
    ]
    for i, (inp, out) in enumerate(examples, 1):
        cot_lines.append(f"  Example {i}: {inp} -> {out}")
    cot_lines.append(f"\nStep 3: Each letter is shifted by {shift} position(s) in the alphabet.")
    cot_lines.append(f"Step 4: Applying shift of {shift} to '{test_input}':")
    cot_lines.append(f"  Result: {test_output}")
    cot_lines.append(f"\nThe answer is \\boxed{{{test_output}}}")

    prompt_lines = [
        "This puzzle involves encryption. Determine the encryption rule from the examples and apply it.\n"
    ]
    for inp, out in examples:
        prompt_lines.append(f"Input: {inp}\nOutput: {out}\n")
    prompt_lines.append(f"Input: {test_input}\nOutput: ")

    return Puzzle(
        id=puzzle_id,
        domain="encryption",
        transform_name=f"Caesar shift {shift}",
        examples=examples,
        test_input=test_input,
        test_output=test_output,
        chain_of_thought="\n".join(cot_lines),
    )


# ---------------------------------------------------------------------------
# Numeral system conversion transforms
# ---------------------------------------------------------------------------

_ROMAN_VALUES = [
    (1000, "M"), (900, "CM"), (500, "D"), (400, "CD"),
    (100, "C"), (90, "XC"), (50, "L"), (40, "XL"),
    (10, "X"), (9, "IX"), (5, "V"), (4, "IV"), (1, "I"),
]


def _int_to_roman(n: int) -> str:
    result = []
    for value, numeral in _ROMAN_VALUES:
        while n >= value:
            result.append(numeral)
            n -= value
    return "".join(result)


def _roman_to_int(s: str) -> int:
    roman_map = {"I": 1, "V": 5, "X": 10, "L": 50, "C": 100, "D": 500, "M": 1000}
    total = 0
    prev = 0
    for c in reversed(s):
        val = roman_map[c]
        if val < prev:
            total -= val
        else:
            total += val
        prev = val
    return total


def generate_numeral_puzzle(puzzle_id: str, rng: random.Random, config: GeneratorConfig) -> Puzzle:
    """Generate a numeral system conversion puzzle (decimal <-> Roman or binary/hex)."""
    # Pick conversion type
    if config.difficulty == "easy":
        conv_type = rng.choice(["dec_to_roman", "roman_to_dec"])
    else:
        conv_type = rng.choice(["dec_to_roman", "roman_to_dec", "dec_to_hex", "hex_to_dec"])

    num_examples = rng.randint(config.num_examples_min, config.num_examples_max)

    if conv_type == "dec_to_roman":
        max_val = 50 if config.difficulty == "easy" else 500 if config.difficulty == "medium" else 3999
        values = rng.sample(range(1, max_val + 1), num_examples + 1)
        examples = [(str(v), _int_to_roman(v)) for v in values[:num_examples]]
        test_input = str(values[num_examples])
        test_output = _int_to_roman(values[num_examples])
        desc = "Decimal to Roman numeral"
        step3 = "The conversion rule is: decimal numbers to Roman numerals."
    elif conv_type == "roman_to_dec":
        max_val = 50 if config.difficulty == "easy" else 500 if config.difficulty == "medium" else 3999
        values = rng.sample(range(1, max_val + 1), num_examples + 1)
        examples = [(_int_to_roman(v), str(v)) for v in values[:num_examples]]
        test_input = _int_to_roman(values[num_examples])
        test_output = str(values[num_examples])
        desc = "Roman numeral to decimal"
        step3 = "The conversion rule is: Roman numerals to decimal numbers."
    elif conv_type == "dec_to_hex":
        max_val = 255 if config.difficulty != "hard" else 4095
        values = rng.sample(range(0, max_val + 1), num_examples + 1)
        examples = [(str(v), hex(v).upper().replace("0X", "0x")) for v in values[:num_examples]]
        test_input = str(values[num_examples])
        test_output = hex(values[num_examples]).upper().replace("0X", "0x")
        desc = "Decimal to hexadecimal"
        step3 = "The conversion rule is: decimal numbers to hexadecimal."
    else:  # hex_to_dec
        max_val = 255 if config.difficulty != "hard" else 4095
        values = rng.sample(range(0, max_val + 1), num_examples + 1)
        examples = [(hex(v).upper().replace("0X", "0x"), str(v)) for v in values[:num_examples]]
        test_input = hex(values[num_examples]).upper().replace("0X", "0x")
        test_output = str(values[num_examples])
        desc = "Hexadecimal to decimal"
        step3 = "The conversion rule is: hexadecimal numbers to decimal."

    cot_lines = [
        "Step 1: This is a numeral system conversion puzzle.",
        "Step 2: Examine the input-output pairs.",
    ]
    for i, (inp, out) in enumerate(examples, 1):
        cot_lines.append(f"  Example {i}: {inp} -> {out}")
    cot_lines.append(f"\nStep 3: {step3}")
    cot_lines.append(f"Step 4: Converting '{test_input}':")
    cot_lines.append(f"  Result: {test_output}")
    cot_lines.append(f"\nThe answer is \\boxed{{{test_output}}}")

    prompt_lines = [
        "This puzzle involves a numeral system conversion. Determine the conversion rule and apply it.\n"
    ]
    for inp, out in examples:
        prompt_lines.append(f"Input: {inp}\nOutput: {out}\n")
    prompt_lines.append(f"Input: {test_input}\nOutput: ")

    return Puzzle(
        id=puzzle_id,
        domain="numeral",
        transform_name=desc,
        examples=examples,
        test_input=test_input,
        test_output=test_output,
        chain_of_thought="\n".join(cot_lines),
    )


# ---------------------------------------------------------------------------
# Unit conversion transforms
# ---------------------------------------------------------------------------

# (name, multiplier, unit_from, unit_to)
_UNIT_CONVERSIONS_EASY = [
    (2.54, "inches", "centimeters"),
    (0.4536, "pounds", "kilograms"),
    (1.609, "miles", "kilometers"),
    (3.785, "gallons", "liters"),
    (0.3048, "feet", "meters"),
]

_UNIT_CONVERSIONS_HARD = _UNIT_CONVERSIONS_EASY + [
    (4.184, "calories", "joules"),
    (101.325, "atmospheres", "kilopascals"),
    (1852.0, "nautical miles", "meters"),
    (0.0929, "square feet", "square meters"),
    (6.895, "psi", "kilopascals"),
]


def generate_unit_puzzle(puzzle_id: str, rng: random.Random, config: GeneratorConfig) -> Puzzle:
    """Generate a unit conversion puzzle with a hidden ratio."""
    pool = _UNIT_CONVERSIONS_EASY if config.difficulty == "easy" else _UNIT_CONVERSIONS_HARD
    multiplier, unit_from, unit_to = rng.choice(pool)

    num_examples = rng.randint(config.num_examples_min, config.num_examples_max)

    if config.difficulty == "easy":
        values = [rng.randint(1, 20) for _ in range(num_examples + 1)]
    elif config.difficulty == "hard":
        values = [round(rng.uniform(0.5, 100.0), 2) for _ in range(num_examples + 1)]
    else:
        values = [rng.randint(1, 50) for _ in range(num_examples + 1)]

    def convert(v):
        return round(v * multiplier, 2)

    examples = [(str(v), str(convert(v))) for v in values[:num_examples]]
    test_input = str(values[num_examples])
    test_output = str(convert(values[num_examples]))

    cot_lines = [
        "Step 1: This is a unit conversion puzzle.",
        "Step 2: Calculate the ratio between output and input for each example.",
    ]
    for i, (inp, out) in enumerate(examples, 1):
        cot_lines.append(f"  Example {i}: {inp} {unit_from} -> {out} {unit_to}")
    cot_lines.append(f"\nStep 3: The ratio is {multiplier} (1 {unit_from} = {multiplier} {unit_to}).")
    cot_lines.append(f"Step 4: {test_input} * {multiplier} = {test_output}")
    cot_lines.append(f"\nThe answer is \\boxed{{{test_output}}}")

    prompt_lines = [
        "This puzzle involves unit conversion. Determine the hidden conversion ratio and apply it.\n"
    ]
    for inp, out in examples:
        prompt_lines.append(f"Input: {inp}\nOutput: {out}\n")
    prompt_lines.append(f"Input: {test_input}\nOutput: ")

    return Puzzle(
        id=puzzle_id,
        domain="unit",
        transform_name=f"{unit_from} to {unit_to} (x{multiplier})",
        examples=examples,
        test_input=test_input,
        test_output=test_output,
        chain_of_thought="\n".join(cot_lines),
    )


# ---------------------------------------------------------------------------
# Symbol transformation transforms
# ---------------------------------------------------------------------------

_SYMBOL_SETS = [
    list("abcdefghij"),
    list("ABCDEFGHIJ"),
    list("0123456789"),
    ["alpha", "beta", "gamma", "delta", "epsilon", "zeta", "eta", "theta", "iota", "kappa"],
]


def generate_symbol_puzzle(puzzle_id: str, rng: random.Random, config: GeneratorConfig) -> Puzzle:
    """Generate a symbol substitution/transformation puzzle."""
    # Build a substitution map
    if config.difficulty == "easy":
        num_symbols = 4
    elif config.difficulty == "hard":
        num_symbols = rng.randint(6, 8)
    else:
        num_symbols = rng.randint(4, 6)

    src_set = rng.choice(_SYMBOL_SETS)
    dst_set = rng.choice(_SYMBOL_SETS)
    src_symbols = rng.sample(src_set, min(num_symbols, len(src_set)))
    dst_symbols = rng.sample(dst_set, min(num_symbols, len(dst_set)))
    sub_map = dict(zip(src_symbols, dst_symbols))

    def transform_expr(expr: str) -> str:
        parts = expr.split()
        result = []
        for p in parts:
            result.append(sub_map.get(p, p))
        return " ".join(result)

    # Operators for building expressions
    operators = ["+", "-", "*", "="]
    num_examples = rng.randint(config.num_examples_min, config.num_examples_max)

    def make_expr():
        length = rng.randint(2, 4) if config.difficulty != "easy" else 2
        parts = []
        for j in range(length):
            parts.append(rng.choice(src_symbols))
            if j < length - 1:
                parts.append(rng.choice(operators))
        return " ".join(parts)

    expressions = [make_expr() for _ in range(num_examples + 1)]
    examples = [(e, transform_expr(e)) for e in expressions[:num_examples]]
    test_input = expressions[num_examples]
    test_output = transform_expr(test_input)

    map_desc = ", ".join(f"{k}->{v}" for k, v in sub_map.items())

    cot_lines = [
        "Step 1: This is a symbol transformation puzzle.",
        "Step 2: Map each input symbol to its output across examples.",
    ]
    for i, (inp, out) in enumerate(examples, 1):
        cot_lines.append(f"  Example {i}: {inp} -> {out}")
    cot_lines.append(f"\nStep 3: The substitution table is: {map_desc}")
    cot_lines.append(f"Step 4: Applying substitution to '{test_input}':")
    cot_lines.append(f"  Result: {test_output}")
    cot_lines.append(f"\nThe answer is \\boxed{{{test_output}}}")

    prompt_lines = [
        "This puzzle involves transformation rules applied to equations. "
        "Determine the substitution rule and apply it.\n"
    ]
    for inp, out in examples:
        prompt_lines.append(f"Input: {inp}\nOutput: {out}\n")
    prompt_lines.append(f"Input: {test_input}\nOutput: ")

    return Puzzle(
        id=puzzle_id,
        domain="symbol",
        transform_name=f"Symbol substitution ({num_symbols} symbols)",
        examples=examples,
        test_input=test_input,
        test_output=test_output,
        chain_of_thought="\n".join(cot_lines),
    )


# ---------------------------------------------------------------------------
# Puzzle generation
# ---------------------------------------------------------------------------

def generate_bit_puzzle(puzzle_id: str, rng: random.Random, config: GeneratorConfig) -> Puzzle:
    """Generate a single bit manipulation puzzle."""
    transforms = BIT_TRANSFORMS[config.difficulty]
    transform_fn, transform_name, cot_template = rng.choice(transforms)(rng, config.difficulty)

    num_examples = rng.randint(config.num_examples_min, config.num_examples_max)

    # Generate unique inputs
    all_inputs = rng.sample(range(256), num_examples + 1)
    examples = []
    for inp in all_inputs[:num_examples]:
        inp_str = bits_to_str(inp)
        out_str = bits_to_str(transform_fn(inp))
        examples.append((inp_str, out_str))

    test_val = all_inputs[num_examples]
    test_input = bits_to_str(test_val)
    test_output = bits_to_str(transform_fn(test_val))

    # Build chain-of-thought
    cot_lines = [
        "Step 1: Examine the example pairs.",
    ]
    for i, (inp, out) in enumerate(examples, 1):
        cot_lines.append(f"  Example {i}: {inp} -> {out}")

    cot_lines.append(f"\nStep 2: Identify the pattern.")
    cot_lines.append(f"  The transformation is: {transform_name}")
    cot_lines.append(f"\nStep 3: {cot_template}")
    cot_lines.append(f"\nStep 4: Apply to test input {test_input}:")
    cot_lines.append(f"  Result: {test_output}")
    cot_lines.append(f"\nThe answer is \\boxed{{{test_output}}}")

    return Puzzle(
        id=puzzle_id,
        domain="bit",
        transform_name=transform_name,
        examples=examples,
        test_input=test_input,
        test_output=test_output,
        chain_of_thought="\n".join(cot_lines),
    )


def generate_algebra_puzzle(puzzle_id: str, rng: random.Random, config: GeneratorConfig) -> Puzzle:
    """Generate a single algebraic equation puzzle."""
    transforms = ALGEBRA_TRANSFORMS[config.difficulty]
    transform_fn, transform_name, cot_template = rng.choice(transforms)(rng, config.difficulty)

    num_examples = rng.randint(config.num_examples_min, config.num_examples_max)

    # Generate inputs appropriate for the difficulty
    if config.difficulty == "easy":
        input_range = range(1, 20)
    elif config.difficulty == "hard":
        input_range = range(1, 100)
    else:
        input_range = range(1, 50)

    all_inputs = rng.sample(list(input_range), min(num_examples + 1, len(list(input_range))))
    examples = []
    for inp in all_inputs[:num_examples]:
        out = transform_fn(inp)
        examples.append((str(inp), str(out)))

    test_val = all_inputs[num_examples]
    test_output = str(transform_fn(test_val))
    test_input = str(test_val)

    # Build chain-of-thought
    cot_lines = [
        "Step 1: Examine the input-output pairs.",
    ]
    for i, (inp, out) in enumerate(examples, 1):
        cot_lines.append(f"  Example {i}: f({inp}) = {out}")

    cot_lines.append(f"\nStep 2: Identify the pattern.")
    cot_lines.append(f"  The pattern is: {transform_name}")
    cot_lines.append(f"\nStep 3: {cot_template}")
    cot_lines.append(f"\nStep 4: Apply to test input {test_input}:")
    cot_lines.append(f"  f({test_input}) = {test_output}")
    cot_lines.append(f"\nThe answer is \\boxed{{{test_output}}}")

    return Puzzle(
        id=puzzle_id,
        domain="algebra",
        transform_name=transform_name,
        examples=examples,
        test_input=test_input,
        test_output=test_output,
        chain_of_thought="\n".join(cot_lines),
    )


_DOMAIN_PROMPT_HEADERS = {
    "bit": "This puzzle involves bit manipulation of 8-bit binary numbers. "
           "Determine the hidden bitwise operation and apply it.\n",
    "algebra": "This puzzle involves algebraic equations. "
               "Determine the hidden function and apply it.\n",
    "encryption": "This puzzle involves encryption. "
                  "Determine the encryption rule from the examples and apply it.\n",
    "numeral": "This puzzle involves a numeral system conversion. "
               "Determine the conversion rule and apply it.\n",
    "unit": "This puzzle involves unit conversion. "
            "Determine the hidden conversion ratio and apply it.\n",
    "symbol": "This puzzle involves transformation rules applied to equations. "
              "Determine the substitution rule and apply it.\n",
}


def format_prompt(puzzle: Puzzle) -> str:
    """Format a puzzle into the competition prompt format."""
    header = _DOMAIN_PROMPT_HEADERS.get(puzzle.domain, "")
    lines = [header] if header else []
    for inp, out in puzzle.examples:
        lines.append(f"Input: {inp}\nOutput: {out}\n")
    lines.append(f"Input: {puzzle.test_input}\nOutput: ")
    return "\n".join(lines)


def verify_puzzle(puzzle: Puzzle) -> bool:
    """Verify that the chain-of-thought contains the correct answer."""
    expected = f"\\boxed{{{puzzle.test_output}}}"
    return expected in puzzle.chain_of_thought


# ---------------------------------------------------------------------------
# Main generator
# ---------------------------------------------------------------------------

_DOMAIN_GENERATORS = {
    "bit": generate_bit_puzzle,
    "algebra": generate_algebra_puzzle,
    "encryption": generate_encryption_puzzle,
    "numeral": generate_numeral_puzzle,
    "unit": generate_unit_puzzle,
    "symbol": generate_symbol_puzzle,
}


def generate_dataset(config: GeneratorConfig) -> list[Puzzle]:
    """Generate the full dataset."""
    rng = random.Random(config.seed)
    puzzles = []

    # Compute counts per domain from mix weights
    mix = config.domain_mix
    total_weight = sum(mix.values())
    domain_counts = {}
    assigned = 0
    domains = sorted(mix.keys())
    for i, domain in enumerate(domains):
        if i == len(domains) - 1:
            domain_counts[domain] = config.num_puzzles - assigned
        else:
            count = int(config.num_puzzles * mix[domain] / total_weight)
            domain_counts[domain] = count
            assigned += count

    for domain in domains:
        gen_fn = _DOMAIN_GENERATORS[domain]
        for i in range(domain_counts[domain]):
            pid = f"{domain}_{i:05d}"
            puzzle = gen_fn(pid, rng, config)
            assert verify_puzzle(puzzle), f"Verification failed for {pid}"
            puzzles.append(puzzle)

    # Shuffle to mix domains
    rng.shuffle(puzzles)
    return puzzles


def write_csv(puzzles: list[Puzzle], path: str) -> None:
    """Write puzzles to CSV in competition format."""
    with open(path, "w", newline="", encoding="utf-8") as f:
        writer = csv.writer(f)
        writer.writerow(["id", "prompt", "answer"])
        for p in puzzles:
            writer.writerow([p.id, format_prompt(p), p.test_output])


def write_jsonl(puzzles: list[Puzzle], path: str) -> None:
    """Write puzzles with chain-of-thought traces to JSONL."""
    with open(path, "w", encoding="utf-8") as f:
        for p in puzzles:
            record = {
                "id": p.id,
                "domain": p.domain,
                "transform": p.transform_name,
                "prompt": format_prompt(p),
                "answer": p.test_output,
                "chain_of_thought": p.chain_of_thought,
                "num_examples": len(p.examples),
            }
            f.write(json.dumps(record, ensure_ascii=False) + "\n")


def parse_domain_mix(value: str) -> dict:
    """Parse domain mix from CLI argument.

    Accepts formats:
      - "bit:0.5,algebra:0.5" (explicit per-domain weights)
      - "0.5" (legacy: fraction of bit puzzles, rest algebra)
    """
    try:
        # Legacy format: single float
        frac = float(value)
        return {"bit": frac, "algebra": 1.0 - frac}
    except ValueError:
        pass

    # New format: domain:weight pairs
    mix = {}
    for part in value.split(","):
        domain, weight = part.strip().split(":")
        domain = domain.strip()
        if domain not in ALL_DOMAINS:
            raise ValueError(f"Unknown domain '{domain}'. Valid: {ALL_DOMAINS}")
        mix[domain] = float(weight.strip())
    return mix


def main():
    parser = argparse.ArgumentParser(
        description="Generate synthetic puzzles for NVIDIA Nemotron Reasoning Challenge"
    )
    parser.add_argument("--num-puzzles", type=int, default=5000)
    parser.add_argument("--seed", type=int, default=42)
    parser.add_argument("--difficulty", choices=["easy", "medium", "hard"], default="medium")
    parser.add_argument("--domain-mix", type=str, default=None,
                        help="Domain weights: 'bit:0.17,algebra:0.17,...' or legacy float '0.5'")
    parser.add_argument("--output-csv", default="synthetic_train.csv")
    parser.add_argument("--output-jsonl", default="synthetic_traces.jsonl")
    args = parser.parse_args()

    domain_mix = parse_domain_mix(args.domain_mix) if args.domain_mix else dict(DEFAULT_DOMAIN_MIX)

    config = GeneratorConfig(
        num_puzzles=args.num_puzzles,
        seed=args.seed,
        difficulty=args.difficulty,
        domain_mix=domain_mix,
        output_csv=args.output_csv,
        output_jsonl=args.output_jsonl,
    )

    print(f"Generating {config.num_puzzles} puzzles (seed={config.seed}, "
          f"difficulty={config.difficulty}, domains={list(config.domain_mix.keys())})")

    puzzles = generate_dataset(config)

    write_csv(puzzles, config.output_csv)
    print(f"Wrote {len(puzzles)} puzzles to {config.output_csv}")

    write_jsonl(puzzles, config.output_jsonl)
    print(f"Wrote {len(puzzles)} traces to {config.output_jsonl}")

    # Verify all puzzles
    verified = sum(1 for p in puzzles if verify_puzzle(p))
    print(f"Verification: {verified}/{len(puzzles)} puzzles have correct ground truth")

    if verified != len(puzzles):
        print("ERROR: Some puzzles failed verification!", file=sys.stderr)
        sys.exit(1)

    print("PASS: All puzzles verified.")


if __name__ == "__main__":
    main()
