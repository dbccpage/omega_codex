//! A minimal MCP client over stdio: newline-delimited JSON-RPC 2.0 to a
//! child process. It does `initialize`, `notifications/initialized` and
//! paged `tools/list`, nothing else; it never calls a tool. Every line from
//! the server goes through the strict JSON screen ([`admit_json`]).
//!
//! An unknown protocol version in the server's answer is refused, never
//! downgraded to (OWASP ASI07). A server request (sampling, roots,
//! elicitation) is answered with a JSON-RPC error. AuthorityEffect: None.

use crate::listing::{admit_json, parse_list_result, ListedTool, ListingRefusal, MAX_TOOLS};
use serde_json::{json, Value};
use std::collections::BTreeSet;
use std::io::{BufRead, BufReader, Read, Write};
use std::path::Path;
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError, SyncSender, TrySendError};
use std::time::{Duration, Instant};

/// The protocol versions this client speaks, newest first.
pub const SUPPORTED_PROTOCOLS: [&str; 2] = ["2025-11-25", "2025-06-18"];
/// Longest line accepted from a server; the JSON screen caps it again.
pub const MAX_LINE: usize = 1 << 20;
/// Most `tools/list` pages one listing may take.
pub const MAX_PAGES: usize = 64;
/// Most unrelated messages skipped while waiting for one response.
const MAX_SKIPPED: usize = 256;

fn refuse(code: &str, detail: impl Into<String>) -> ListingRefusal {
    ListingRefusal::new(code, detail)
}

/// One spawned MCP server.
pub struct StdioServer {
    child: Child,
    writes: SyncSender<WriteRequest>,
    lines: Receiver<Result<Vec<u8>, ListingRefusal>>,
    next_id: u64,
    timeout: Duration,
    list_changed: bool,
    protocol_version: String,
}

type WriteRequest = (Vec<u8>, SyncSender<Result<(), ListingRefusal>>);

fn write_messages(mut stdin: ChildStdin, writes: Receiver<WriteRequest>) {
    for (bytes, reply) in writes {
        let result = stdin
            .write_all(&bytes)
            .and_then(|_| stdin.flush())
            .map_err(|e| refuse("MCP_IO", e.to_string()));
        let stop = result.is_err();
        let _ = reply.send(result);
        if stop {
            return;
        }
    }
}

fn remaining(deadline: Instant) -> Result<Duration, ListingRefusal> {
    deadline
        .checked_duration_since(Instant::now())
        .filter(|d| !d.is_zero())
        .ok_or_else(|| refuse("MCP_TIMEOUT", "request deadline elapsed"))
}

fn read_lines(stdout: impl Read, sender: SyncSender<Result<Vec<u8>, ListingRefusal>>) {
    let mut reader = BufReader::new(stdout);
    loop {
        let mut line = Vec::new();
        let read = (&mut reader)
            .take(MAX_LINE as u64 + 3)
            .read_until(b'\n', &mut line);
        // Delimiters belong to the framing, not the admitted JSON. Preserve
        // every other CR so the strict screen still refuses it.
        if line.last() == Some(&b'\n') {
            line.pop();
            if line.last() == Some(&b'\r') {
                line.pop();
            }
        }
        let message = match read {
            Ok(0) => return,
            Ok(_) if line.len() > MAX_LINE => Err(refuse(
                "MCP_LINE_TOO_LONG",
                format!("over {MAX_LINE} bytes"),
            )),
            Ok(_) => Ok(line),
            Err(e) => Err(refuse("MCP_IO", e.to_string())),
        };
        let stop = message.is_err();
        if sender.send(message).is_err() || stop {
            return;
        }
    }
}

impl StdioServer {
    /// Start `program` with `args`, then initialize. Its stderr is discarded.
    pub fn spawn(
        program: &Path,
        args: &[String],
        timeout: Duration,
    ) -> Result<Self, ListingRefusal> {
        let mut child = Command::new(program)
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .map_err(|e| refuse("MCP_SPAWN", format!("{}: {e}", program.display())))?;
        let stdin = child
            .stdin
            .take()
            .ok_or_else(|| refuse("MCP_SPAWN", "no stdin"))?;
        let stdout = child
            .stdout
            .take()
            .ok_or_else(|| refuse("MCP_SPAWN", "no stdout"))?;
        let (sender, lines) = mpsc::sync_channel(1);
        std::thread::spawn(move || read_lines(stdout, sender));
        let (writes, pending) = mpsc::sync_channel(1);
        std::thread::spawn(move || write_messages(stdin, pending));
        let mut server = Self {
            child,
            writes,
            lines,
            next_id: 1,
            timeout,
            list_changed: false,
            protocol_version: String::new(),
        };
        server.initialize()?;
        Ok(server)
    }

    /// The protocol version the server answered with.
    pub fn protocol_version(&self) -> &str {
        &self.protocol_version
    }

    /// Whether the server sent `notifications/tools/list_changed` since the
    /// last call; reading clears it.
    pub fn take_list_changed(&mut self) -> bool {
        std::mem::take(&mut self.list_changed)
    }

    fn deadline(&self) -> Result<Instant, ListingRefusal> {
        Instant::now()
            .checked_add(self.timeout)
            .ok_or_else(|| refuse("MCP_TIMEOUT", "timeout is out of range"))
    }

    fn send(&mut self, message: &Value, deadline: Instant) -> Result<(), ListingRefusal> {
        let mut bytes =
            serde_json::to_vec(message).map_err(|e| refuse("MCP_JSON", e.to_string()))?;
        bytes.push(b'\n');
        remaining(deadline)?;
        let (reply, written) = mpsc::sync_channel(1);
        self.writes.try_send((bytes, reply)).map_err(|e| match e {
            TrySendError::Full(_) => refuse("MCP_TIMEOUT", "a previous write is still blocked"),
            TrySendError::Disconnected(_) => refuse("MCP_IO", "stdin writer closed"),
        })?;
        written
            .recv_timeout(remaining(deadline)?)
            .map_err(|e| match e {
                RecvTimeoutError::Timeout => {
                    refuse("MCP_TIMEOUT", "stdin write exceeded the request deadline")
                }
                RecvTimeoutError::Disconnected => refuse("MCP_IO", "stdin writer closed"),
            })?
    }

    fn receive(&mut self, deadline: Instant) -> Result<Value, ListingRefusal> {
        match self.lines.recv_timeout(remaining(deadline)?) {
            Ok(Ok(line)) => admit_json(&line),
            Ok(Err(refusal)) => Err(refusal),
            Err(RecvTimeoutError::Timeout) => Err(refuse(
                "MCP_TIMEOUT",
                format!("no message within {:?}", self.timeout),
            )),
            Err(RecvTimeoutError::Disconnected) => {
                Err(refuse("MCP_SERVER_EXITED", "stdout closed"))
            }
        }
    }

    fn request(&mut self, method: &str, params: Value) -> Result<Value, ListingRefusal> {
        let deadline = self.deadline()?;
        let id = self.next_id;
        self.next_id += 1;
        self.send(
            &json!({"jsonrpc": "2.0", "id": id, "method": method, "params": params}),
            deadline,
        )?;
        for _ in 0..MAX_SKIPPED {
            let message = self.receive(deadline)?;
            if message.get("jsonrpc").and_then(Value::as_str) != Some("2.0") {
                return Err(refuse("MCP_RPC_SHAPE", "jsonrpc is not \"2.0\""));
            }
            if let Some(name) = message.get("method").and_then(Value::as_str) {
                match message.get("id") {
                    None => {
                        if name == "notifications/tools/list_changed" {
                            self.list_changed = true;
                        }
                    }
                    Some(request_id) => {
                        let reply = json!({
                            "jsonrpc": "2.0",
                            "id": request_id,
                            "error": {"code": -32601, "message": "this client serves no requests"},
                        });
                        self.send(&reply, deadline)?;
                    }
                }
                continue;
            }
            if message.get("id").and_then(Value::as_u64) != Some(id) {
                return Err(refuse(
                    "MCP_RPC_ID",
                    format!("expected a response to id {id}"),
                ));
            }
            if let Some(error) = message.get("error") {
                let code = error.get("code").and_then(Value::as_i64).unwrap_or(0);
                let text = error.get("message").and_then(Value::as_str).unwrap_or("");
                return Err(refuse("MCP_RPC_ERROR", format!("{method}: {code} {text}")));
            }
            return message.get("result").cloned().ok_or_else(|| {
                refuse("MCP_RPC_SHAPE", "a response with neither result nor error")
            });
        }
        Err(refuse(
            "MCP_RPC_FLOOD",
            format!("over {MAX_SKIPPED} messages before the response"),
        ))
    }

    /// Offer each supported version, newest first. A server that refuses a
    /// version with a JSON-RPC error is offered the next; an answer naming
    /// any version outside [`SUPPORTED_PROTOCOLS`] is refused.
    fn initialize(&mut self) -> Result<(), ListingRefusal> {
        let mut last = None;
        for offered in SUPPORTED_PROTOCOLS {
            let params = json!({
                "protocolVersion": offered,
                "capabilities": {},
                "clientInfo": {"name": "omega_mcp_client", "version": env!("CARGO_PKG_VERSION")},
            });
            let result = match self.request("initialize", params) {
                Ok(result) => result,
                Err(r) if r.code == "MCP_RPC_ERROR" => {
                    last = Some(r);
                    continue;
                }
                Err(r) => return Err(r),
            };
            let version = result
                .get("protocolVersion")
                .and_then(Value::as_str)
                .unwrap_or("");
            if !SUPPORTED_PROTOCOLS.contains(&version) {
                return Err(refuse(
                    "MCP_PROTOCOL_UNSUPPORTED",
                    format!("server answered {version:?}; supported {SUPPORTED_PROTOCOLS:?}"),
                ));
            }
            self.protocol_version = version.to_owned();
            return self.send(
                &json!({"jsonrpc": "2.0", "method": "notifications/initialized"}),
                self.deadline()?,
            );
        }
        Err(refuse(
            "MCP_PROTOCOL_UNSUPPORTED",
            format!(
                "server refused every supported version: {}",
                last.map(|r| r.detail).unwrap_or_default()
            ),
        ))
    }

    /// The whole listing, page by page. A repeated cursor, more than
    /// [`MAX_PAGES`] pages or more than [`MAX_TOOLS`] tools is refused. The
    /// smallest `ttlMs` of any page is returned.
    pub fn list_tools(&mut self) -> Result<(Vec<ListedTool>, Option<u64>), ListingRefusal> {
        let mut tools = Vec::new();
        let mut ttl: Option<u64> = None;
        let mut cursor: Option<String> = None;
        let mut cursors = BTreeSet::new();
        for _ in 0..MAX_PAGES {
            let params = match &cursor {
                Some(c) => json!({"cursor": c}),
                None => json!({}),
            };
            let page = parse_list_result(&self.request("tools/list", params)?)?;
            tools.extend(page.tools);
            if tools.len() > MAX_TOOLS {
                return Err(refuse(
                    "MCP_LISTING_TOO_LONG",
                    format!("more than {MAX_TOOLS} tools"),
                ));
            }
            ttl = match (ttl, page.ttl_ms) {
                (Some(a), Some(b)) => Some(a.min(b)),
                (a, b) => a.or(b),
            };
            match page.next_cursor {
                None => return Ok((tools, ttl)),
                Some(next) => {
                    if !cursors.insert(next.clone()) {
                        return Err(refuse("MCP_CURSOR_LOOP", next));
                    }
                    cursor = Some(next);
                }
            }
        }
        Err(refuse(
            "MCP_LISTING_TOO_LONG",
            format!("more than {MAX_PAGES} pages"),
        ))
    }
}

impl Drop for StdioServer {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}
