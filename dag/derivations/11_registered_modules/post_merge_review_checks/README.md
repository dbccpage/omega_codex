# DER-9720: post-merge review checks

Receipt of `Handoffs.InvolutionPrimitive.PostMergeReviewChecks`
([Lean](../../../../lean4/Handoffs/InvolutionPrimitive/PostMergeReviewChecks.lean)): pointwise
negation on Nat → Bool is a fixed-point-free involution defined without a DecidableEq instance,
a counterexample to one sentence of the [involution findings](../../01_pregenesis/involution_primitive/README.md).
Built by the `Handoffs` Lake library. Lean only, no Rust check.
