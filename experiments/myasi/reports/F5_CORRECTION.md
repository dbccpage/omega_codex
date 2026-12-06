# F5 correction

`AuthorityEffect: None`.

`counterexamples.md` says slogan F5 is true: retaining `r` never increases the
number of report values above the chromatic number of `G`. The argument there
lets the decoder ignore `r`. That scheme is a side channel. It is not fused
retention.

Fused retention means the new report determines `r`: equal report values lie in
one fibre of `r`.

Counterexample. Two candidates, no task, and an `r` that already separates
them. The conflict graph is edgeless, so its chromatic number is 1. Any report
that determines `r` is injective, so the fused image has size 2. A tag beside
`r` still has image size 1.

A larger split with real edges: two disjoint edges kept as two fibres. The
chromatic number of the union is 2. The tag maximum is 2. The fused sum is 4.
