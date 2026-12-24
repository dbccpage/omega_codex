"""Exact rational coefficients of log p for the dyadic difference, term by term."""
from collections import defaultdict
from fractions import Fraction
from math import gcd, isqrt


def primes_to(bound):
    sieve = bytearray([1]) * (bound + 1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(bound) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((bound - p*p)//p + 1)
    return [n for n in range(2, bound+1) if sieve[n]]


def cutoff(x, n):
    return max(Fraction(0), Fraction(1, n) - Fraction(1, x))


def check(M, a, x):
    assert M % 8 == 0 and a % 8 == 7 and gcd(a, M) == 1
    actual, expected = defaultdict(Fraction), defaultdict(Fraction)
    counts = [0, 0]
    for p in primes_to(2*x):
        if M % p == 0:
            continue
        n, j, residues = p, 1, None
        while n <= 2*x:
            if n % M == 1:
                if residues is None:
                    # For d=a mod M, reciprocity gives (p/d)=(-d/p).
                    # CRT puts each nonzero class for d mod p in exactly one
                    # reduced class mod M*p lying over a. Their prime densities agree.
                    squares = {t*t % p for t in range(1, (p+1)//2)}
                    residues = [1 if (-d) % p in squares else -1 for d in range(1,p)]
                mean = Fraction(sum(1 - v**j for v in residues), p-1)
                change = cutoff(2*x, n) - cutoff(x, n)
                actual[p] += mean * change
                expected[p] += (j % 2) * change
                counts[j % 2] += 1
            n *= p
            j += 1
    assert actual == expected and all(counts)
    return counts


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the exact arithmetic checks.")
    for M, a, x in [(24, 23, 800), (18480, 9239, 310000)]:
        even, odd = check(M, a, x)
        print(f'M={M}, a={a}, x={x}: all coefficients agree ({odd} odd-power and {even} even-power terms).')
