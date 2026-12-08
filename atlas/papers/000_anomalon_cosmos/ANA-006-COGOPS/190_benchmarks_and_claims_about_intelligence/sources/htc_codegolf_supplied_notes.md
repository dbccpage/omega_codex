Yes. **First item in Hector’s box: what is actually being measured?**

First, the names: **George Hotz—“geohot”—wrote the November 30 blog post. Tim Urban wrote the older *Wait But Why* essay containing that intelligence cartoon.** They are different sources. [GitHub](https://github.com/geohot?utm_source=chatgpt.com)

## 1. What is this benchmark?

It is a **code-golf competition**: produce the shortest source code that passes the specified tests.

The author, **bjin/binjin**, reconstructed problems from an internal Google competition from 2015. The original name was `go/codegolf`; this is not a benchmark specifically for the Go programming language. [bjin.github.io](https://bjin.github.io/go-codegolf-benchmark/?utm_source=chatgpt.com)

The published dataset contains **32 problems across eight languages**, giving **256 problem–language combinations**. Examples include constructing IPv4 addresses, calculating a Game of Life step, and multiplying quaternions. These are small, precisely specified programming puzzles. [Published dataset](https://github.com/bjin/go-codegolf-benchmark/blob/master/data.json).

### The rules worth putting in the box

| Component | What the benchmark does |
|---|---|
| Budget | Gives each model 30 minutes per problem–language combination. |
| Information | Supplies the problem statement **and all test cases**. |
| Tools | Allows execution, experimentation, and repeated submissions. |
| Objective | Minimizes source-code **bytes**, subject to passing the tests. |
| Permitted techniques | Allows hardcoded answers, compiler quirks, and undefined behavior. |
| Human comparison | Uses the best archived human submissions, including later challenges—not a fresh, matched 30-minute human trial. |

These are disclosed contest rules. The task is to understand their consequences. [bjin.github.io](https://bjin.github.io/go-codegolf-benchmark/?utm_source=chatgpt.com)

## 2. What does the percentage mean?

For each problem–language combination:

\[
\text{score}=\left(\frac{\text{best-known accepted byte count}}
{\text{competitor’s accepted byte count}}\right)^2
\]

An unsolved combination receives zero; the summary averages these scores. The reference can include an unranked oracle with additional resources. A new shortest solution changes the reference and therefore other competitors’ scores. [bjin.github.io](https://bjin.github.io/go-codegolf-benchmark/?utm_source=chatgpt.com)

For an illustrative calculation, if the best-known solution is 80 bytes:

| Your solution | Score |
|---|---:|
| 80 bytes | 100% |
| 100 bytes | 64% |
| 160 bytes | 25% |

**These are relative compactness scores. A score of 92% does not mean 92% of problems solved or a measurement of intelligence.**

## 3. What result can we actually verify?

I recalculated the JavaScript/Python/C++ aggregate from the published byte counts:

| Competitor | Recalculated score |
|---|---:|
| GPT-6.2 Astra | **92.265%** |
| Archived human records | **87.533%** |

Those match the displayed figures. Comparing Astra directly with the human record in each of those **96 combinations**, I count:

- **53** where Astra’s code is shorter.
- **17** with equal lengths.
- **26** where the human code is shorter.

Those counts are my calculation from the [published data](https://github.com/bjin/go-codegolf-benchmark/blob/master/data.json). They describe a definite result, with a definite comparison class.

## 4. The first distinction to preserve

**Passing a disclosed test set and implementing a general specification are different claims.**

Here is our own miniature example. Suppose the requested function squares integers, but the supplied tests contain only `1`, `2`, and `3`.

Both of these pass:

```python
def square(n):
    return n * n
```

```python
def square(n):
    return {1: 1, 2: 4, 3: 9}[n]
```

Only the first handles an additional input such as `4`. Unless the tests exhaust the specified domain, passing them alone cannot establish correctness throughout that domain.

This does **not** show that the benchmark’s winning programs merely memorize answers. We would have to inspect them. A shorter program can embody a substantial mathematical insight. It can also exploit something peculiar to the tests or runtime. Those possibilities belong in the box separately.

The benchmark’s author expressly acknowledges the broader limit:

> “A golf score can’t answer that question about intelligence.” [bjin.github.io](https://bjin.github.io/go-codegolf-benchmark/?utm_source=chatgpt.com)

## Our first box entry

**Observed:** A model beats an archival human aggregate on a specified code-length objective.

**Still to examine:** What particular winning programs accomplish, and what further inference Hotz draws from that result.

One final bookkeeping detail: **Hotz’s next sentence about a course assignment and hidden tests describes a separate experiment.** The linked code-golf benchmark supplies its tests to competitors. We should not accidentally transfer the hidden-test claim from one experiment to the other. [geohot.github.io](https://geohot.github.io/blog/jekyll/update/2026/11/30/ai-is-smarter-than-me.html?utm_source=chatgpt.com)