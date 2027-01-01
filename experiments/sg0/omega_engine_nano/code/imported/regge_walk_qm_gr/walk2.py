"""Offline prompt and exact response checker. Send only prompt stdout."""
import argparse
import json
import re
import sys
from fractions import Fraction

from .PonzanoRegge import W


def prompt(level, j):
    tasks = {
        "full": (
            f"Use ordinary integer spin j={j}. For every integer x from 0 through 2j "
            "in ascending order compute the Wigner 6j symbol W(x)={j j x; j j j}. "
            "Compute each signed summand T(x)=(-1)^(3j+x)(2x+1)W(x)^3. "
            "Evaluate W(j)^2 and the sum of T independently."
        ),
        "compact": (
            f"j={j}, x=0..2j. W(x)=Wigner6j(j,j,x,j,j,j). "
            "T(x)=(-1)^(3j+x)(2x+1)W(x)^3. Find W,T,W(j)^2,sum(T)."
        ),
        "glyph": f"j={j};x=0…2j;Wₓ={{j j x;j j j}}₆ⱼ;Tₓ=(−1)^(3j+x)(2x+1)Wₓ³",
    }
    return tasks[level] + (
        '\nJSON only [ [W₀,…,W₂ⱼ], [T₀,…,T₂ⱼ], Wⱼ², ΣₓTₓ ]. '
        'Each number a quoted exact integer or fraction p/q.'
    )


def reference(j):
    row = [W(j, x) for x in range(2*j+1)]
    terms = [(-1)**(3*j+x)*(2*x+1)*w**3 for x, w in enumerate(row)]
    lhs, rhs = row[j]**2, sum(terms)
    if lhs != rhs:
        raise ArithmeticError("reference identity failed")
    return [row, terms, lhs, rhs]


def rational(s):
    if type(s) is not str or not re.fullmatch(r"-?[0-9]{1,100}(/[1-9][0-9]{0,99})?", s):
        raise ValueError
    return Fraction(s)


def score(reply, j):
    expected = reference(j)
    try:
        w, t, left, right = json.loads(reply)
        if not isinstance(w, list) or not isinstance(t, list):
            return "format"
        actual = [list(map(rational, w)), list(map(rational, t)), rational(left), rational(right)]
    except (TypeError, ValueError, RecursionError):
        return "format"
    for field, got, want in zip(("W", "T", "left", "right"), actual, expected):
        if got != want:
            return "wrong " + field
    return "pass"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["prompt", "size", "score"])
    parser.add_argument("level", choices=["full", "compact", "glyph"])
    parser.add_argument("--spin", type=int, choices=[2, 3], default=2)
    args = parser.parse_args()
    message = prompt(args.level, args.spin)
    if args.action == "prompt":
        sys.stdout.buffer.write(message.encode("utf-8"))
    else:
        result = dict(level=args.level, spin=args.spin, codepoints=len(message),
                      utf8_bytes=len(message.encode("utf-8")))
        if args.action == "score":
            result["status"] = score(sys.stdin.buffer.read().decode("utf-8", "replace"), args.spin)
        print(json.dumps(result))
        sys.exit(int(result.get("status", "pass") != "pass"))
