# D3 author review

This is the implementation author's review; no independent second review is asserted.

The original grouped-list expansion is reused exactly. The new pointwise integer theorem derives the actual defects from Boolean verdicts and global/local weights. The corpus theorem independently reindexes with G1; it does not assume G2 or G3. The generic theorem requires an additive inverse explicitly and reconstructs the actual global weight from the computed discrepancy. Both theorems are applied to the same typed example.

The example has nonzero evaluator, weight and interaction terms; their cancellation does not imply pointwise gluing. Removing the interaction produces 65 instead of 63. Rust validates G1 before sums, retains zero-weight paths and tracks both signs of each discrepancy. The review matrix required signed rational input cases as well as signed residuals. Added an explicit signed checker with 1,000 independent Lean comparisons, kept the nonnegative wrapper, and checked signed multi-path aggregation and refusals. Both executable domains remain bounded, while the integer theorem is unbounded. Seven semantic/statement variants are rejected after compiling the original.

Review repairs: replaced unsupported conv_lhs notation with core Lean conv; used definitional equality through congrArg for the product-of-sums bridge; removed an unused simplifier argument; renamed a reserved Lean oracle identifier. These elaboration fixes did not change the claim. The receipt command was corrected from an unsupported flag before successful source-bound census recording. Historical evidence is retained.

C1 and D2 remain unmerged dependencies. Earlier S3/S4 receipts stay intact; separate D3 integration receipts cover the new Lake configuration. Real-exponential specialization, empirical corpus adequacy and complete remote-main import remain open. No LGGR deletion is eligible.
