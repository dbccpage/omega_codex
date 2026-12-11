//! The client side of MCP, held to the capability registry (ENV-02; N11,
//! N12, N16, N57).
//!
//! A server's `tools/list` is read with the strict JSON screen (no float, no
//! duplicate key, bounded size and depth) and every tool is checked against
//! the signed registry's pinned digest over `{name, description,
//! inputSchema, outputSchema, annotations}`. Three attacks are named:
//!
//! - tool poisoning: a tool the registry has never approved is refused as
//!   `UNREGISTERED`, whatever its description says;
//! - rug pull: an approved tool whose listing changed by one byte is refused
//!   as `RUG_PULL` (`capability_digest_mismatch`) until it is approved again;
//! - shadowing: a bare tool name listed by two servers is refused on both as
//!   `SHADOWED`, and an approved description that names another server's
//!   tool is refused as `CROSS_REFERENCE`.
//!
//! The tier comes from the registry; annotations can only raise it. Nothing
//! here reads `readOnlyHint`, `trustedHint` or server instructions as
//! authority. Admitting a tool is not authorizing a call to it.
//! AuthorityEffect: None.

pub mod listing;
pub mod stdio;

pub use listing::{
    admit_json, check_session, parse_list_result, ListPage, ListedTool, ListingCache,
    ListingRefusal, ServerListing, ServerReport, SessionReport, ToolReport, Verdict, REPORT_SCHEMA,
};
pub use stdio::{StdioServer, SUPPORTED_PROTOCOLS};
