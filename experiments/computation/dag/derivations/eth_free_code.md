# What a SAT machine can read before the random bits

AuthorityEffect None

## Statement

The ETH archive contains a width-independent formula encoding. Its parser recovers the declared variable count and the ordered clauses even when arbitrary bits follow the formula. Increasing the allowed width from $k$ to $k+1$ then leaves the input word identical. The same machine and time bound apply on the narrower promise. This implication supplies the monotonicity step for the authors’ sequence of SAT exponents. [Claude (Anthropic), formal statement](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/statements/KSatFreeCodeStatement.lean)

## Holds On (Terms)

The word begins with $n$ ones and a zero. A one opens a clause, a one introduces each literal, and zeros terminate first the clause and then the formula. A literal slot is $2i+1$ for a negative occurrence and $2i+2$ for a positive one. Each slot uses $\lfloor\log_2(2n)\rfloor+1$ bits, least significant first, with width one when the declared variable count is zero. For the size bound, each clause has at most $k$ literals and no identical clause occurs twice. A literal may repeat within a clause. Declared variables may be unused. On prefix equality the source proves uniqueness of $n$, the formula and the residual suffix. The parser itself returns $n$ and the formula. [Encoding and reader](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/consequences/FreeCode/Reader.lean)

## Discharges / Extends

| Read in full | What is supplied in the source |
| --- | --- |
| `KSatFreeCodeStatement`, `FreeCode.Defs` | Specifies the encoding, promises, deterministic and randomized exponents, and the named step machines used to establish the conclusions. |
| `Code`, `Reader`, `ReaderCert` | The literal round-trip and list delimiters give an unambiguous parse. The code length plus one is at most $(2^k(k+1)+2)(n+2)^{k+1}$. The four parser states have a polynomial-time step, increasing the encoded state length by at most 12 symbols. This supports the fold certificate. |
| `Behind`, `Brute` | Placing the mathematical reader before a procedure preserves its abstract step bound. Implementing the reader and procedure on finite-alphabet stacks costs additional time. The brute-force core allows $2\cdot2^n$ abstract steps and tests all assignments. The Turing simulation has a polynomial overhead that depends on fixed width. |
| `Tied`, `Main` | For each positive target exponent, `Tied` selects a three-clause solver and, for greater widths, a sparsifier and clause-splitting reduction. It uses half the exponent budget before the Turing simulation. `Main` takes an infimum over eligible bounds. An infimum of zero allows a different machine for each positive exponent. |
| `Order`, `Random` | Inclusion of input promises proves monotonicity independently of the claimed zero exponents. Fixing the random suffix length to zero reuses a deterministic machine exactly. The randomized infimum can therefore only decrease for nonnegative allowed error. |

The randomized contract bounds the time on **every** bit string and the fraction of strings that return the correct bit. It fixes the suffix length function by natural $a$ and nonnegative rational $\beta$ with $r(n)=\lfloor a 2^{\beta n}\rfloor$. Without a restriction, a machine could learn advice solely by counting the supplied bits. For example, allowing $r(n)\in\{0,1\}$ to encode an arbitrary unary language would make an empty versus one-bit suffix reveal its membership bit even though the random bit's value carries no information. Google’s factoring claim instead uses expected running time on a random tape. Moving between the two definitions requires an explicit simulation and bounds. [Randomized SAT contract](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/statements/KSatFreeCodeStatement.lean) · [Google factoring](google_factorization_intake.md)

## Counterexamples / Excluded Scope

With zero variables the empty formula is true and is encoded by `00`. The formula containing one empty clause is false and is encoded by `0100`. The earlier fixed-slot comparison loses this distinction at width zero. The width-independent code preserves it even with trailing bits. For positive widths the source leaves open the general, exponent-preserving translation between the two machine conventions. The authors’ definition also leaves a translation to the usual online-coin model outside the formal claims. [Earlier statement comparison](eth_statement_terms.md)

## Lean / Rust / Receipt Pointers

All eleven files are pinned to Anthropic’s `11b6c7e3` revision under Apache-2.0 and lie outside the recorded import closure of the upstream `Solution` target. This pass read their definitions and proof texts and checked their import records. Native Lean evidence for this archive chain is still owed. The independent Rust reader checks 494 ordered formulas over zero, one or two declared variables, up to two distinct clauses and up to two literals per clause. Each round trip tests all 15 suffixes through length three, for 7,410 words. Its malformed-word behavior has no role in that comparison. [Upstream proof entry](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/consequences/FreeCode/Main.lean) · [Rust](../../rust/src/eth_free_code.rs) · [Scope and source hashes](query_and_sat_evidence.json)
