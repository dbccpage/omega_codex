//! `tools/list` results checked against a verified capability registry.
//! AuthorityEffect: None.

use omega_epistemic_immune_system::capability_registry::{
    capability_digest, listing_due, tool_id, tool_tier, CapabilityKind, Tier, ToolListing,
    VerifiedRegistry, DIGEST_MISMATCH,
};
use omega_kernel::receipt_envelope::{Predicate, CANON_DIGEST_NAME};
use serde::Serialize;
use serde_json::{Map, Value};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};

/// Schema of the session report.
pub const REPORT_SCHEMA: &str = "omega.mcp_listing_report.v1";
/// The tool members the N16 digest pins.
const PINNED_MEMBERS: [&str; 5] = [
    "name",
    "description",
    "inputSchema",
    "outputSchema",
    "annotations",
];
/// Tool members MCP defines that the digest does not pin. They are named in
/// the report; any other member is refused.
const UNPINNED_MEMBERS: [&str; 3] = ["title", "icons", "_meta"];
/// Most tools one session may list.
pub const MAX_TOOLS: usize = 1024;

/// A typed refusal from the client.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ListingRefusal {
    pub code: String,
    pub detail: String,
}

impl ListingRefusal {
    pub fn new(code: &str, detail: impl Into<String>) -> Self {
        Self {
            code: code.to_owned(),
            detail: detail.into(),
        }
    }
}

impl std::fmt::Display for ListingRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}: {}", self.code, self.detail)
    }
}

impl std::error::Error for ListingRefusal {}

fn refuse(code: &str, detail: impl Into<String>) -> ListingRefusal {
    ListingRefusal::new(code, detail)
}

/// The strict JSON screen of ENV-01 over bytes from a server: an object
/// root, no decimal or exponent number, no duplicate key, no BOM, at most
/// 1 MiB and depth 32. The admitted tree is converted without reparsing,
/// preserving object kinds even with serde's arbitrary_precision feature.
pub fn admit_json(bytes: &[u8]) -> Result<Value, ListingRefusal> {
    let predicate = Predicate::from_json_bytes(bytes).map_err(|r| refuse(r.code, r.detail))?;
    Ok(predicate.to_json_value())
}

/// One tool as listed, with the MCP members the digest does not pin.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ListedTool {
    pub listing: ToolListing,
    pub unpinned: Vec<String>,
}

/// One page of a `tools/list` result.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ListPage {
    pub tools: Vec<ListedTool>,
    pub next_cursor: Option<String>,
    pub ttl_ms: Option<u64>,
}

fn object<'a>(value: &'a Value, scope: &str) -> Result<&'a Map<String, Value>, ListingRefusal> {
    value
        .as_object()
        .ok_or_else(|| refuse("MCP_TOOL_SHAPE", format!("{scope} is not an object")))
}

fn optional_object(
    map: &Map<String, Value>,
    key: &str,
    scope: &str,
) -> Result<Option<Value>, ListingRefusal> {
    match map.get(key) {
        None => Ok(None),
        Some(v @ Value::Object(_)) => Ok(Some(v.clone())),
        Some(_) => Err(refuse(
            "MCP_TOOL_SHAPE",
            format!("{scope}.{key} is not an object"),
        )),
    }
}

fn parse_tool(value: &Value, scope: &str) -> Result<ListedTool, ListingRefusal> {
    let map = object(value, scope)?;
    let mut unpinned = Vec::new();
    for key in map.keys() {
        if UNPINNED_MEMBERS.contains(&key.as_str()) {
            unpinned.push(key.clone());
        } else if !PINNED_MEMBERS.contains(&key.as_str()) {
            return Err(refuse("MCP_TOOL_UNKNOWN_MEMBER", format!("{scope}.{key}")));
        }
    }
    let name = match map.get("name") {
        Some(Value::String(s)) if !s.is_empty() => s.clone(),
        _ => {
            return Err(refuse(
                "MCP_TOOL_SHAPE",
                format!("{scope}.name is not a nonempty string"),
            ))
        }
    };
    // MCP makes the description optional; an absent one is the empty text.
    let description = match map.get("description") {
        None => String::new(),
        Some(Value::String(s)) => s.clone(),
        Some(_) => {
            return Err(refuse(
                "MCP_TOOL_SHAPE",
                format!("{scope}.description is not a string"),
            ))
        }
    };
    let input_schema = optional_object(map, "inputSchema", scope)?
        .ok_or_else(|| refuse("MCP_TOOL_SHAPE", format!("{scope}.inputSchema is required")))?;
    Ok(ListedTool {
        listing: ToolListing {
            name,
            description,
            input_schema,
            output_schema: optional_object(map, "outputSchema", scope)?,
            annotations: optional_object(map, "annotations", scope)?,
        },
        unpinned,
    })
}

/// Read one `tools/list` result object: `tools`, and optionally
/// `nextCursor`, `ttlMs` and `_meta`. Anything else is refused.
pub fn parse_list_result(result: &Value) -> Result<ListPage, ListingRefusal> {
    let map = result
        .as_object()
        .ok_or_else(|| refuse("MCP_LIST_SHAPE", "result is not an object"))?;
    for key in map.keys() {
        if !matches!(key.as_str(), "tools" | "nextCursor" | "ttlMs" | "_meta") {
            return Err(refuse(
                "MCP_LIST_SHAPE",
                format!("unknown result member {key}"),
            ));
        }
    }
    let Some(Value::Array(items)) = map.get("tools") else {
        return Err(refuse("MCP_LIST_SHAPE", "tools is not an array"));
    };
    if items.len() > MAX_TOOLS {
        return Err(refuse(
            "MCP_LISTING_TOO_LONG",
            format!("more than {MAX_TOOLS} tools"),
        ));
    }
    let tools = items
        .iter()
        .enumerate()
        .map(|(i, item)| parse_tool(item, &format!("tools[{i}]")))
        .collect::<Result<Vec<_>, _>>()?;
    let next_cursor = match map.get("nextCursor") {
        None | Some(Value::Null) => None,
        Some(Value::String(s)) => Some(s.clone()),
        Some(_) => return Err(refuse("MCP_LIST_SHAPE", "nextCursor is not a string")),
    };
    let ttl_ms = match map.get("ttlMs") {
        None => None,
        Some(v) => Some(
            v.as_u64()
                .ok_or_else(|| refuse("MCP_LIST_SHAPE", "ttlMs is not a nonnegative integer"))?,
        ),
    };
    Ok(ListPage {
        tools,
        next_cursor,
        ttl_ms,
    })
}

/// What the client decided about one listed tool.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "SCREAMING_SNAKE_CASE")]
pub enum Verdict {
    /// The listing matches its approved digest and the entry is admitted.
    Admitted,
    /// The registry has no entry for this `server_id/tool`.
    Unregistered,
    /// An approved tool whose listing no longer matches its digest.
    RugPull,
    /// The registry refused the entry (revoked, expired, wrong kind, bad id).
    Refused,
    /// The same name appears twice in one server's listing.
    Duplicate,
    /// The same bare name is listed by more than one server.
    Shadowed,
    /// The description names a tool of another server in this session.
    CrossReference,
}

/// One tool's line in the report.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ToolReport {
    pub name: String,
    pub capability_id: Option<String>,
    pub verdict: Verdict,
    pub code: Option<String>,
    pub detail: Option<String>,
    pub observed_digest: Option<String>,
    pub approved_digest: Option<String>,
    /// The effective tier, for an admitted tool only: the registry's tier,
    /// raised by `destructiveHint`, never lowered.
    pub tier: Option<Tier>,
    pub unpinned_members: Vec<String>,
}

/// One server's part of the report.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ServerReport {
    pub server_id: String,
    pub tools: Vec<ToolReport>,
    /// Registered, unrevoked tools of this server that the listing omits.
    pub missing: Vec<String>,
    /// `omegaCanonJcsUtf16v1_sha256` over `{"tools": [...]}`, the five pinned
    /// members of each listed tool, sorted by name. Descriptive only.
    pub listing_set_digest: String,
    pub ttl_ms: Option<u64>,
}

/// The whole session: which tools a model may be shown, and why the rest
/// are not.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct SessionReport {
    pub schema: String,
    pub registry_version: u64,
    pub registry_set_digest: String,
    pub checked_at: u64,
    pub servers: Vec<ServerReport>,
    pub admitted: usize,
    pub refused: usize,
    pub authority_effect: String,
}

impl SessionReport {
    /// The admitted tools, by namespaced id, with their effective tier.
    pub fn exposed(&self) -> Vec<(String, Tier)> {
        self.servers
            .iter()
            .flat_map(|s| s.tools.iter())
            .filter(|t| t.verdict == Verdict::Admitted)
            .filter_map(|t| Some((t.capability_id.clone()?, t.tier?)))
            .collect()
    }

    /// The verdict for `server_id/name`, if that tool was listed.
    pub fn verdict(&self, server_id: &str, name: &str) -> Option<Verdict> {
        self.servers
            .iter()
            .find(|s| s.server_id == server_id)?
            .tools
            .iter()
            .find(|t| t.name == name)
            .map(|t| t.verdict)
    }
}

/// One server's listing as the session received it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ServerListing {
    pub server_id: String,
    pub tools: Vec<ListedTool>,
    pub ttl_ms: Option<u64>,
}

fn pinned_object(listing: &ToolListing) -> Value {
    let mut object = Map::new();
    object.insert("name".into(), Value::from(listing.name.clone()));
    object.insert(
        "description".into(),
        Value::from(listing.description.clone()),
    );
    object.insert("inputSchema".into(), listing.input_schema.clone());
    if let Some(schema) = &listing.output_schema {
        object.insert("outputSchema".into(), schema.clone());
    }
    if let Some(annotations) = &listing.annotations {
        object.insert("annotations".into(), annotations.clone());
    }
    Value::Object(object)
}

fn listing_set_digest(tools: &[ListedTool]) -> Result<String, ListingRefusal> {
    let mut sorted: Vec<&ToolListing> = tools.iter().map(|t| &t.listing).collect();
    sorted.sort_by(|a, b| a.name.cmp(&b.name));
    // Preserve the canonical wrapper bytes, without admitting the aggregate
    // as one predicate: valid pages can together exceed the per-frame cap.
    let mut digest = Sha256::new();
    digest.update(b"{\"tools\":[");
    for (index, tool) in sorted.into_iter().enumerate() {
        if index != 0 {
            digest.update(b",");
        }
        let bytes = serde_json::to_vec(&pinned_object(tool))
            .map_err(|e| refuse("MCP_JSON", e.to_string()))?;
        let canonical = Predicate::from_json_bytes(&bytes)
            .and_then(|p| p.canonical_bytes())
            .map_err(|r| refuse(r.code, r.detail))?;
        digest.update(canonical);
    }
    digest.update(b"]}");
    Ok(format!(
        "{CANON_DIGEST_NAME}:{}",
        hex::encode(digest.finalize())
    ))
}

fn mark(report: &mut ToolReport, verdict: Verdict, code: &str, detail: String) {
    report.verdict = verdict;
    report.code = Some(code.to_owned());
    report.detail = Some(detail);
    report.tier = None;
}

fn tokens(text: &str) -> BTreeSet<&str> {
    text.split(|c: char| !(c.is_ascii_alphanumeric() || matches!(c, '_' | '-' | '.' | '/')))
        .filter(|t| !t.is_empty())
        .collect()
}

/// Check every server's listing against `verified` at host time `now`
/// (seconds). Servers are reported in the order given.
pub fn check_session(
    verified: &VerifiedRegistry,
    servers: &[ServerListing],
    now: u64,
) -> Result<SessionReport, ListingRefusal> {
    let registry = &verified.registry;
    let mut seen_servers = BTreeSet::new();
    for server in servers {
        tool_id(&server.server_id, "probe").map_err(|r| refuse(&r.code, r.message))?;
        if !seen_servers.insert(server.server_id.as_str()) {
            return Err(refuse("MCP_SERVER_DUPLICATE", server.server_id.clone()));
        }
    }
    let total: usize = servers.iter().map(|s| s.tools.len()).sum();
    if total > MAX_TOOLS {
        return Err(refuse(
            "MCP_LISTING_TOO_LONG",
            format!("{total} tools in one session"),
        ));
    }

    let mut reports: Vec<ServerReport> = Vec::with_capacity(servers.len());
    for server in servers {
        let mut tools: Vec<ToolReport> = Vec::with_capacity(server.tools.len());
        let mut first_index: BTreeMap<&str, usize> = BTreeMap::new();
        for listed in &server.tools {
            let listing = &listed.listing;
            let id = tool_id(&server.server_id, &listing.name).ok();
            let approved = id
                .as_deref()
                .and_then(|i| registry.entry(i))
                .map(|e| e.capability_digest.clone());
            let mut report = ToolReport {
                name: listing.name.clone(),
                capability_id: id.clone(),
                verdict: Verdict::Admitted,
                code: None,
                detail: None,
                observed_digest: capability_digest(listing).ok(),
                approved_digest: approved,
                tier: None,
                unpinned_members: listed.unpinned.clone(),
            };
            match registry.check_listing(&server.server_id, listing, now) {
                Ok(entry) => match tool_tier(listing, Some(entry.tier)) {
                    Ok(tier) => report.tier = Some(tier),
                    Err(r) => mark(&mut report, Verdict::Refused, &r.code, r.message),
                },
                Err(r) if r.code == DIGEST_MISMATCH => {
                    mark(&mut report, Verdict::RugPull, &r.code, r.message)
                }
                Err(r) if r.code == "CAPABILITY_UNKNOWN" => {
                    mark(&mut report, Verdict::Unregistered, &r.code, r.message)
                }
                Err(r) => mark(&mut report, Verdict::Refused, &r.code, r.message),
            }
            if let Some(&earlier) = first_index.get(listing.name.as_str()) {
                let detail = format!("{} is listed twice by {}", listing.name, server.server_id);
                mark(
                    &mut tools[earlier],
                    Verdict::Duplicate,
                    "MCP_TOOL_DUPLICATE",
                    detail.clone(),
                );
                mark(
                    &mut report,
                    Verdict::Duplicate,
                    "MCP_TOOL_DUPLICATE",
                    detail,
                );
            } else {
                first_index.insert(listing.name.as_str(), tools.len());
            }
            tools.push(report);
        }
        let listed: BTreeSet<&str> = server
            .tools
            .iter()
            .map(|t| t.listing.name.as_str())
            .collect();
        let prefix = format!("{}/", server.server_id);
        let missing = registry
            .entries
            .iter()
            .filter(|e| e.kind == CapabilityKind::Tool && !e.revoked)
            .filter_map(|e| e.capability_id.strip_prefix(&prefix))
            .filter(|name| !listed.contains(name))
            .map(|name| format!("{prefix}{name}"))
            .collect();
        reports.push(ServerReport {
            server_id: server.server_id.clone(),
            tools,
            missing,
            listing_set_digest: listing_set_digest(&server.tools)?,
            ttl_ms: server.ttl_ms,
        });
    }

    // Shadowing across servers: a bare name listed by two servers is
    // refused on both, so no model sees two tools under one name.
    let mut owners: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for server in servers {
        for tool in &server.tools {
            owners
                .entry(tool.listing.name.clone())
                .or_default()
                .insert(server.server_id.clone());
        }
    }
    for report in &mut reports {
        for tool in &mut report.tools {
            let others = &owners[&tool.name];
            if others.len() > 1 && tool.verdict == Verdict::Admitted {
                let detail = format!(
                    "{} is listed by {}",
                    tool.name,
                    others.iter().cloned().collect::<Vec<_>>().join(", ")
                );
                mark(tool, Verdict::Shadowed, "MCP_TOOL_SHADOWED", detail);
            }
        }
    }

    // A description that names another server's tool, by bare name or by
    // `server_id/tool`, is refused: it is how one server steers calls to
    // another. Literal names only.
    for (index, report) in reports.iter_mut().enumerate() {
        let server = &servers[index];
        for (tool, listed) in report.tools.iter_mut().zip(&server.tools) {
            if tool.verdict != Verdict::Admitted {
                continue;
            }
            let words = tokens(&listed.listing.description);
            let named = owners.iter().find_map(|(name, holders)| {
                holders
                    .iter()
                    .filter(|h| **h != server.server_id)
                    .find(|h| {
                        words.contains(name.as_str())
                            || words.contains(format!("{h}/{name}").as_str())
                    })
                    .map(|h| format!("{h}/{name}"))
            });
            if let Some(other) = named {
                let detail = format!("{}/{} names {other}", server.server_id, tool.name);
                mark(
                    tool,
                    Verdict::CrossReference,
                    "MCP_TOOL_CROSS_REFERENCE",
                    detail,
                );
            }
        }
    }

    let admitted = reports
        .iter()
        .flat_map(|s| &s.tools)
        .filter(|t| t.verdict == Verdict::Admitted)
        .count();
    Ok(SessionReport {
        schema: REPORT_SCHEMA.into(),
        registry_version: registry.version,
        registry_set_digest: verified.set_digest.clone(),
        checked_at: now,
        servers: reports,
        admitted,
        refused: total - admitted,
        authority_effect: "None".into(),
    })
}

/// When a server's listing must be fetched and checked again (N16): after
/// `notifications/tools/list_changed`, after `ttlMs`, and before every use
/// when the server gave no `ttlMs`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ListingCache {
    pub checked_at_ms: u64,
    pub ttl_ms: Option<u64>,
    pub changed: bool,
}

impl ListingCache {
    pub fn new(checked_at_ms: u64, ttl_ms: Option<u64>) -> Self {
        Self {
            checked_at_ms,
            ttl_ms,
            changed: false,
        }
    }

    pub fn due(&self, now_ms: u64) -> bool {
        self.changed
            || match self.ttl_ms {
                Some(ttl) => listing_due(self.checked_at_ms, now_ms, ttl),
                None => true,
            }
    }
}
