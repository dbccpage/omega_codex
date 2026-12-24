# Classical RH and Dirichlet GRH

**Statement.** For every modulus $q\ge1$ and every complex Dirichlet character $\chi\bmod q$, the main analytic result is

$$
\Re s>\tfrac12,\quad (\chi,s)\ne(\mathbf1,1)
\quad\Longrightarrow\quad L(s,\chi)\ne0 .
$$

It gives the critical-line statement for all characters and hence for primitive characters. The zeta specialization gives both Mathlib’s `RiemannHypothesis` and the explicit conclusion $\Re s=1/2$ for zeros other than $s=1$ and the negative even integers. These are the five named endpoints. [Statement definitions](../lean4/grh-compact/src/Statements.lean) · [Public theorems](../lean4/grh-compact/src/Main.lean)

**Holds on (Terms).** The contest edition and Sernau’s compact edition use Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, and identical `Statements.lean` bytes (SHA-256 `79ef7ca776e42abe1f46caee13ea09bd19f1e2d0b1620d8d5d200258f33b47bf`). The contest judge reports `propext`, `Classical.choice`, and `Quot.sound` for each endpoint. Sutherland published a separate Mathlib-only challenge and Sernau’s elaborated proof, together with an axiom audit. The local comparison trusts its Rust toolchain and the pinned `con-ron` implementation. [Contest judge](https://github.com/open-challenges/shortest-riemann-hypothesis-proof/pull/2#issuecomment-7270723260) · [Sernau’s challenge](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/Challenge.lean) · [MIT verification](https://math.mit.edu/~drew/shortgrh/)

**Discharges / Extends.** The local Rust kernel comparison checks all 204,583 declarations in Sernau’s compact solution and justifies the five theorems against the 52,173-declaration challenge. The contest independently built the imported 49,372-point source and replayed its 51,799 entry-owned constants on its trusted base. The two editions therefore have independent checks of the same five propositions. For these two editions, Sutherland published the full export of Sernau’s compact proof and the contest published its verdict for the winner. [Local Rust receipt](grh-rust-replay.json) · [Source comparison and counts](grh-compression.md)

**Counterexamples / Excluded Scope.** The critical-strip conclusion assumes $0<\Re s<1$. For the principal character modulo 2, $L(s,\chi_0)=(1-2^{-s})\zeta(s)$ vanishes at $s=0$. The zeta function also vanishes at the negative even integers. Both examples obstruct dropping an exception from the statement. GRH for other families of L-functions and the laboratory’s operator route are separate questions. [Mathematical scope](grh-sources.md) · [Laboratory obligations](CURRENT_STATUS.md)

**Lean / Rust / Receipt Pointers.** The Rust integration suite verifies exact primitive descent on finite character tables and the published 139-interval Schoenfeld certificate. The latter establishes its integer inequalities throughout the walk from 73 through 30,000. Lean’s soundness theorem turns them into the bound for real $73.2\le x\le30000$. A separate test passes a valid proof of a different proposition to the Rust kernel. Standalone checking succeeds and comparison with the intended challenge rejects it. The kernel also rejects an ill-typed proof, an unsupported axiom, and a missing endpoint. [Primitive descent](../code/rust/src/dirichlet.rs) · [Schoenfeld arithmetic](../code/rust/src/schoenfeld.rs) · [Real bound](../lean4/schoenfeld-finite/SchoenfeldRH/Small.lean) · [Kernel controls](../code/rust/tests/grh_kernel.rs)

## Reproduce the comparison

Run from `experiments/riemann_hypo` on Linux with Git, Cargo, curl and zstd. The two compressed files total about 711 MB and expand to 5.53 GB. The checksum lines authenticate the downloads. The Rust runner independently hashes the expanded bytes, builds the pinned kernel and checks its exit status and five named justifications. We compared the exports twice, once with a separately built kernel and once with a fresh build from pinned Git objects. Both runs gave the same declaration counts and theorem justifications. The receipt records the fresh kernel’s digest, which can vary with the compiler and build path. [Published checksums](https://math.mit.edu/~drew/shortgrh/SHA256SUMS) · [Rust runner](../code/rust/src/bin/check_grh.rs)

```sh
set -eu
work=$(mktemp -d)
git init -q "$work/con-ron"
git -C "$work/con-ron" fetch --quiet --depth 1 https://github.com/leanprover/con-ron.git 3f22699b8fd370f97fa9a784f7df7c5decf8e100
git -C "$work/con-ron" checkout --quiet --detach FETCH_HEAD
for file in challenge.ndjson.zst compact-solution.ndjson.zst
do
  curl -fL --retry 3 "https://math.mit.edu/~drew/shortgrh/$file" -o "$work/$file"
done
(cd "$work" && sha256sum -c <<'SUMS'
ddc9f046c1f4f60954fad7e903075016488385fdccd3f571495a6250b7a15a05  challenge.ndjson.zst
d558294b0c2c659b76118cc8af8aa24c42464a22e1c0180440fa46997a4518c3  compact-solution.ndjson.zst
SUMS
)
zstd -d --rm "$work/challenge.ndjson.zst" "$work/compact-solution.ndjson.zst"
cargo run --release --locked --manifest-path code/rust/Cargo.toml --bin check_grh -- \
  --kernel-source "$work/con-ron" --challenge "$work/challenge.ndjson" \
  --solution "$work/compact-solution.ndjson" --jobs 4 > "$work/replay.json"
cat "$work/replay.json"
```

For the local source measurement and the unit and integration tests, run the following in the same shell. The last command runs the real-kernel negative controls on a small independent challenge.

```sh
python -B code/python/measure_grh_source.py
cargo test --locked --release --manifest-path code/rust/Cargo.toml
cargo build --locked --release --manifest-path "$work/con-ron/Cargo.toml" --target-dir "$work/test-kernel" -p con-ron
CON_RON="$work/test-kernel/release/con-ron" cargo test --locked --release \
  --manifest-path code/rust/Cargo.toml --test grh_kernel -- --ignored
```

## Where mathematical compression would start

For an admissible datum $D$, two estimates on the same Gram covolume yield the inequality called `star_inequality` in Lean,

$$
m(D)\,\operatorname{remainder}(D)
\;\le\; \operatorname{logB}(D)^2\,\operatorname{budget}(D).
$$

A choice of scale and a window estimate then give $R_{d,M}(x)\le x^{-1/2+8\varepsilon}$ for every sufficiently large $x$, under the parameter conditions and $0<\varepsilon<1/100$. Here $R_{d,M}$ is the normalized weighted prime-sum error defined by `primeError`. The one-sided analytic criterion uses a zero-free quadratic twist and Landau’s theorem to convert these bounds into right-half-plane nonvanishing. The functional equation gives the left half of the open strip. This is a map of the dependencies. The covolume estimates and their hypotheses carry much of the proof. [Source with the inequalities and scales](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Main.lean#L116-L204) · [Analytic criterion](../lean4/grh-compact/src/New/Endgame/OneSidedCriterion.lean) · [Rubinstein’s outline](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/)

A candidate for the next pass is to share the primitive-character descent and reflection lemmas with Omega’s Ostmann library. The existing library represents the principal character separately, and its gamma-factor lemma assumes positive real part. The GRH proof also uses reflection at negative integers in the Stickelberger argument. A replacement would have to cover those callers, preserve all five endpoint types and axiom reports, and reduce the complete reachable proof after counting any extra imports. [Omega descent](../../../fm/lean/Math/NumberTheory/Ostmann/Characters/PrimitiveCharacterReduction.lean) · [Omega functional equation](../../../fm/lean/Math/NumberTheory/Ostmann/Characters/CharacterFunctionalEquation.lean) · [Negative-integer use](../lean4/grh-compact/src/Lib/Cyclotomic/Voronoi/StickelbergerInteger.lean)
