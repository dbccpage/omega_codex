# Woland v007 local Symbol Game shell

Send the `symbol` command with `op` equal to `dry_run` and a nonempty `candidate` object. An exact top-level disposition string of `refuse` yields `CANDIDATE_REFUSED`. Every other valid candidate yields a replay id. The Rust enum has one variant per outcome. The candidate may contain nested objects, arrays, Unicode, booleans, nulls, and JSON integers.

For a replay id, hash ASCII `woland-v007-replay\n`, compact UTF-8 JSON for the candidate with all object keys sorted and array order preserved, then LF. Prefix the lowercase hex with `op_`.

The replay observation binds compact UTF-8 stdin with SHA-256. The reply id hashes the ASCII prefix `woland-connect-reply\n`, sorted-key compact UTF-8 JSON for the full reply, and a final LF. The source digest covers repository-relative Cargo.toml, Cargo.lock, then sorted src/**/*.rs. Each path is followed by NUL, LF-normalized content, and NUL.

**Supports** a local refusal or a content-addressed replay of a sealed candidate.

**Does not support** a host judgment on the candidate or a delegated action.

**Narrowest defensible claim** The tested replies each have exactly one outcome and their candidate content is independently checked.

**Next test** bind the five ordered seats in v008.
