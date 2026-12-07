//! Parsers and checks for the monograph DAG and the Lean claim join.

use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::Path;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value {
    Null,
    Bool(bool),
    Number(i64),
    String(String),
    Array(Vec<Value>),
    Object(Vec<(String, Value)>),
}

struct Parser<'a> {
    s: &'a [u8],
    i: usize,
}

impl<'a> Parser<'a> {
    fn skip(&mut self) {
        while self.i < self.s.len() && self.s[self.i].is_ascii_whitespace() {
            self.i += 1;
        }
    }

    fn peek(&mut self) -> Option<u8> {
        self.skip();
        self.s.get(self.i).copied()
    }

    fn eat(&mut self, expected: u8) -> Result<(), String> {
        self.skip();
        if self.s.get(self.i).copied() == Some(expected) {
            self.i += 1;
            Ok(())
        } else {
            Err(format!("expected byte {expected} at {}", self.i))
        }
    }

    fn parse_string(&mut self) -> Result<String, String> {
        self.eat(b'"')?;
        let mut out = Vec::new();
        while self.i < self.s.len() {
            let c = self.s[self.i];
            self.i += 1;
            if c == b'"' {
                return String::from_utf8(out).map_err(|err| err.to_string());
            }
            if c == b'\\' {
                let esc = self.s.get(self.i).copied().ok_or("truncated escape")?;
                self.i += 1;
                let byte = match esc {
                    b'"' => b'"',
                    b'\\' => b'\\',
                    b'/' => b'/',
                    b'n' => b'\n',
                    b't' => b'\t',
                    _ => return Err("unsupported escape".into()),
                };
                out.push(byte);
            } else {
                out.push(c);
            }
        }
        Err("unterminated string".into())
    }

    fn parse_number(&mut self) -> Result<i64, String> {
        self.skip();
        let start = self.i;
        if self.s.get(self.i) == Some(&b'-') {
            self.i += 1;
        }
        let digits = self.i;
        while self.i < self.s.len() && self.s[self.i].is_ascii_digit() {
            self.i += 1;
        }
        if self.i == digits {
            return Err("expected number".into());
        }
        let text = std::str::from_utf8(&self.s[start..self.i]).map_err(|err| err.to_string())?;
        text.parse::<i64>().map_err(|err| err.to_string())
    }

    fn parse_value(&mut self) -> Result<Value, String> {
        match self.peek().ok_or("unexpected end")? {
            b'{' => {
                self.i += 1;
                let mut fields = Vec::new();
                if self.peek() == Some(b'}') {
                    self.i += 1;
                    return Ok(Value::Object(fields));
                }
                loop {
                    let key = self.parse_string()?;
                    self.eat(b':')?;
                    if fields.iter().any(|(existing, _)| existing == &key) {
                        return Err(format!("duplicate JSON key {key}"));
                    }
                    let value = self.parse_value()?;
                    fields.push((key, value));
                    match self.peek().ok_or("unterminated object")? {
                        b',' => self.i += 1,
                        b'}' => {
                            self.i += 1;
                            break;
                        }
                        _ => return Err("expected comma or object end".into()),
                    }
                }
                Ok(Value::Object(fields))
            }
            b'[' => {
                self.i += 1;
                let mut items = Vec::new();
                if self.peek() == Some(b']') {
                    self.i += 1;
                    return Ok(Value::Array(items));
                }
                loop {
                    items.push(self.parse_value()?);
                    match self.peek().ok_or("unterminated array")? {
                        b',' => self.i += 1,
                        b']' => {
                            self.i += 1;
                            break;
                        }
                        _ => return Err("expected comma or array end".into()),
                    }
                }
                Ok(Value::Array(items))
            }
            b'"' => Ok(Value::String(self.parse_string()?)),
            b't' => self.keyword(b"true", Value::Bool(true)),
            b'f' => self.keyword(b"false", Value::Bool(false)),
            b'n' => self.keyword(b"null", Value::Null),
            b'-' | b'0'..=b'9' => Ok(Value::Number(self.parse_number()?)),
            other => Err(format!("unexpected byte {other}")),
        }
    }

    fn keyword(&mut self, word: &[u8], value: Value) -> Result<Value, String> {
        self.skip();
        if self.s[self.i..].starts_with(word) {
            self.i += word.len();
            Ok(value)
        } else {
            Err(format!("expected {}", String::from_utf8_lossy(word)))
        }
    }
}

pub fn parse_json(text: &str) -> Result<Value, String> {
    let mut parser = Parser { s: text.as_bytes(), i: 0 };
    let value = parser.parse_value()?;
    parser.skip();
    if parser.i != parser.s.len() {
        return Err("trailing input".into());
    }
    Ok(value)
}

fn obj<'a>(value: &'a Value) -> Result<&'a [(String, Value)], String> {
    match value {
        Value::Object(fields) => Ok(fields),
        _ => Err("expected object".into()),
    }
}

fn arr<'a>(value: &'a Value) -> Result<&'a [Value], String> {
    match value {
        Value::Array(items) => Ok(items),
        _ => Err("expected array".into()),
    }
}

fn get<'a>(fields: &'a [(String, Value)], key: &str) -> Result<&'a Value, String> {
    fields
        .iter()
        .find(|(name, _)| name == key)
        .map(|(_, value)| value)
        .ok_or_else(|| format!("missing {key}"))
}

fn as_str(value: &Value) -> Result<&str, String> {
    match value {
        Value::String(text) => Ok(text),
        _ => Err("expected string".into()),
    }
}

fn status_matches(claim_type: &str, status: &str) -> bool {
    match claim_type {
        "mechanized" => status == "mechanized",
        "derived" => status == "stated",
        "imported" => status == "imported",
        "conditional" => status == "conditional",
        "scope-fence" => status == "fenced",
        "Q-quarantine" => status == "quarantined",
        _ => false,
    }
}

pub fn monograph_claims(text: &str) -> Result<Vec<(String, String)>, String> {
    let mut claims = Vec::new();
    let lines: Vec<&str> = text.lines().collect();
    let mut index = 0;
    while index < lines.len() {
        let line = lines[index].trim_end();
        if let Some(id) = line.strip_prefix("### ") {
            if id.starts_with("FQ-") {
                let mut claim_type = None;
                let mut look = index + 1;
                while look < lines.len() && !lines[look].starts_with("### ") {
                    if let Some(rest) = lines[look].trim().strip_prefix("- Type:") {
                        claim_type = Some(rest.trim().to_string());
                        break;
                    }
                    look += 1;
                }
                let claim_type = claim_type.ok_or_else(|| format!("{id} has no type"))?;
                claims.push((id.to_string(), claim_type));
            }
        }
        index += 1;
    }
    if claims.is_empty() {
        return Err("monograph has no claim headings".into());
    }
    Ok(claims)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DagReport {
    pub node_count: u64,
    pub edge_count: u64,
    pub monograph_count: u64,
    pub acyclic: bool,
    pub inert_identification: bool,
}

pub fn check_dag(dag_path: &Path, monograph_path: &Path) -> Result<DagReport, String> {
    let dag_text = fs::read_to_string(dag_path).map_err(|err| err.to_string())?;
    let mono_text = fs::read_to_string(monograph_path).map_err(|err| err.to_string())?;
    let root = parse_json(&dag_text)?;
    let fields = obj(&root)?;
    let nodes = arr(get(fields, "nodes")?)?;
    let edges = arr(get(fields, "edges")?)?;
    let mut ids = Vec::new();
    let mut id_set = HashSet::new();
    for node in nodes {
        let node_fields = obj(node)?;
        let id = as_str(get(node_fields, "id")?)?.to_string();
        let claim_type = as_str(get(node_fields, "type")?)?;
        let status = as_str(get(node_fields, "status")?)?;
        if !status_matches(claim_type, status) {
            return Err(format!("{id} status {status} does not match type {claim_type}"));
        }
        if !id_set.insert(id.clone()) {
            return Err(format!("duplicate node {id}"));
        }
        let _ = get(node_fields, "source")?;
        ids.push(id);
    }
    let mut pairs = Vec::new();
    let mut inert_identification = false;
    for edge in edges {
        let edge_fields = obj(edge)?;
        let from = as_str(get(edge_fields, "from")?)?.to_string();
        let to = as_str(get(edge_fields, "to")?)?.to_string();
        let rel = as_str(get(edge_fields, "rel")?)?.to_string();
        if !id_set.contains(&from) || !id_set.contains(&to) {
            return Err(format!("edge {from} -> {to} leaves the node set"));
        }
        let blob = format!("{from} {to} {rel}");
        let lower = blob.to_ascii_lowercase();
        let identifying = lower.contains("identif") || lower.contains("same_as") || lower.contains("synonym");
        let mentions_mark = blob.contains("<>") || lower.contains("inert");
        let mentions_join = lower.contains("difference");
        if identifying && mentions_mark && mentions_join {
            inert_identification = true;
        }
        pairs.push((from, to));
    }
    let monograph = monograph_claims(&mono_text)?;
    let mono_ids: HashSet<String> = monograph.iter().map(|(id, _)| id.clone()).collect();
    if mono_ids.len() != monograph.len() {
        return Err("duplicate monograph claim id".into());
    }
    if mono_ids != id_set {
        return Err("dag nodes and monograph claim ids differ".into());
    }
    for (id, claim_type) in &monograph {
        let node = nodes
            .iter()
            .find(|node| as_str(get(obj(node).unwrap(), "id").unwrap()).unwrap() == id)
            .ok_or_else(|| format!("missing node {id}"))?;
        let node_type = as_str(get(obj(node)?, "type")?)?;
        if node_type != claim_type {
            return Err(format!("{id} dag type {node_type} != monograph type {claim_type}"));
        }
    }
    let acyclic = !has_cycle(&ids, &pairs);
    if inert_identification {
        return Err("an edge identifies <> with Difference joined with Structure".into());
    }
    if !acyclic {
        return Err("dag has a cycle".into());
    }
    Ok(DagReport {
        node_count: ids.len() as u64,
        edge_count: pairs.len() as u64,
        monograph_count: monograph.len() as u64,
        acyclic,
        inert_identification,
    })
}

fn has_cycle(ids: &[String], edges: &[(String, String)]) -> bool {
    let mut adj: HashMap<&str, Vec<&str>> = HashMap::new();
    for id in ids {
        adj.entry(id).or_default();
    }
    for (from, to) in edges {
        adj.entry(from).or_default().push(to);
    }
    let mut color: HashMap<&str, u8> = HashMap::new();
    fn walk<'a>(node: &'a str, adj: &HashMap<&'a str, Vec<&'a str>>, color: &mut HashMap<&'a str, u8>) -> bool {
        match color.get(node).copied().unwrap_or(0) {
            1 => return true,
            2 => return false,
            _ => {}
        }
        color.insert(node, 1);
        if let Some(nexts) = adj.get(node) {
            for next in nexts {
                if walk(next, adj, color) {
                    return true;
                }
            }
        }
        color.insert(node, 2);
        false
    }
    ids.iter().any(|id| walk(id, &adj, &mut color))
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JoinReport {
    pub claim_count: u64,
    pub monograph_count: u64,
    pub mechanized: u64,
    pub sorry_hits: u64,
    pub fenced_as_proved: u64,
}

pub fn check_join(join_path: &Path, lean_dir: &Path, monograph_path: &Path) -> Result<JoinReport, String> {
    let join_text = fs::read_to_string(join_path).map_err(|err| err.to_string())?;
    let mono_text = fs::read_to_string(monograph_path).map_err(|err| err.to_string())?;
    let root = parse_json(&join_text)?;
    let claims = arr(get(obj(&root)?, "claims")?)?;
    let monograph = monograph_claims(&mono_text)?;
    // Each FQ section identifies its primary Lean declaration first on its Witness line.
    let mut witnesses = HashMap::new();
    let mut current = None;
    for line in mono_text.lines() {
        if line.starts_with('#') {
            current = line.strip_prefix("### ").filter(|id| id.starts_with("FQ-"));
        } else if let (Some(id), Some(row)) = (current, line.strip_prefix("- Witness:")) {
            let name = row.split('`').nth(1).ok_or_else(|| format!("{id} missing witness name"))?;
            if witnesses.insert(id, name).is_some() {
                return Err(format!("duplicate witness row for {id}"));
            }
        }
    }
    let mut decls: Vec<(String, String, String)> = Vec::new();
    for entry in fs::read_dir(lean_dir).map_err(|err| err.to_string())? {
        let entry = entry.map_err(|err| err.to_string())?;
        let path = entry.path();
        if path.extension().and_then(|ext| ext.to_str()) != Some("lean") {
            continue;
        }
        let text = fs::read_to_string(&path).map_err(|err| err.to_string())?;
        collect_decls(&text, &mut decls);
    }
    let root_lean = lean_dir.join("../FiniteQM.lean");
    if root_lean.exists() {
        let text = fs::read_to_string(&root_lean).map_err(|err| err.to_string())?;
        collect_decls(&text, &mut decls);
    }
    let mut seen = HashSet::new();
    let mut mechanized = 0u64;
    let mut sorry_hits = 0u64;
    let mut fenced_as_proved = 0u64;
    for claim in claims {
        let fields = obj(claim)?;
        let id = as_str(get(fields, "id")?)?.to_string();
        let claim_type = as_str(get(fields, "type")?)?.to_string();
        if !seen.insert(id.clone()) {
            return Err(format!("duplicate join id {id}"));
        }
        let mono_type = monograph
            .iter()
            .find(|(mono_id, _)| mono_id == &id)
            .map(|(_, ty)| ty.clone())
            .ok_or_else(|| format!("join id {id} missing from monograph"))?;
        if mono_type != claim_type {
            return Err(format!("{id} join type {claim_type} != monograph type {mono_type}"));
        }
        let lean_name = match get(fields, "lean")? {
            Value::Null => None,
            Value::String(name) => Some(name.clone()),
            _ => return Err(format!("{id} lean field is not a string or null")),
        };
        if lean_name.as_deref().is_none() || lean_name.as_deref() != witnesses.get(id.as_str()).copied() {
            return Err(format!("{id} declaration differs from the monograph witness"));
        }
        if claim_type == "mechanized" {
            mechanized += 1;
            let name = lean_name.ok_or_else(|| format!("{id} mechanized claim has no lean name"))?;
            if !decls.iter().any(|(kind, decl, _)| kind == "theorem" && decl == &name) {
                return Err(format!("theorem {name} not found"));
            }
            let body = decls
                .iter()
                .find(|(kind, decl, _)| kind == "theorem" && decl == &name)
                .map(|(_, _, body)| body.clone())
                .unwrap_or_default();
            if body.contains("sorry") {
                sorry_hits += 1;
            }
            if let Some(gap) = statement_gap(&name, &body) {
                return Err(gap);
            }
        } else {
            let marker = as_str(get(fields, "marker")?)?;
            let marker_name = if id == "FQ-HILBERT" {
                // The witness is a structure and its status string has a separate declaration.
                "hilbertRepresentationMarker"
            } else {
                witnesses[id.as_str()]
            };
            let expected = format!("\"{marker}\"");
            if !decls.iter().any(|(kind, name, body)| {
                kind == "def" && name == marker_name &&
                    strip_lean_comments(body).split_once(":=").is_some_and(|(_, rhs)| rhs.trim() == expected)
            }) {
                return Err(format!("{id} marker differs from the value of {marker_name}"));
            }
            if let Some(name) = lean_name {
                if decls.iter().any(|(kind, decl, _)| kind == "theorem" && decl == &name) {
                    fenced_as_proved += 1;
                }
                if !decls.iter().any(|(_, decl, _)| decl == &name) {
                    return Err(format!("{id} declaration {name} not found"));
                }
            }
        }
    }
    let mono_ids: HashSet<String> = monograph.iter().map(|(id, _)| id.clone()).collect();
    if mono_ids != seen {
        return Err("join ids and monograph ids differ".into());
    }
    if sorry_hits > 0 {
        return Err("mechanized proof contains sorry".into());
    }
    if fenced_as_proved > 0 {
        return Err("a fenced claim is registered as a theorem".into());
    }
    Ok(JoinReport {
        claim_count: seen.len() as u64,
        monograph_count: monograph.len() as u64,
        mechanized,
        sorry_hits,
        fenced_as_proved,
    })
}

fn statement_before_proof(body: &str) -> &str {
    body.split(":= by").next().unwrap_or(body)
}

fn strip_lean_comments(body: &str) -> String {
    let mut out = String::new();
    let mut chars = body.chars().peekable();
    while let Some(ch) = chars.next() {
        if ch == '-' && chars.peek() == Some(&'-') {
            chars.next();
            for next in chars.by_ref() {
                if next == '\n' {
                    out.push('\n');
                    break;
                }
            }
            continue;
        }
        if ch == '/' && chars.peek() == Some(&'-') {
            chars.next();
            let mut prev = ' ';
            for next in chars.by_ref() {
                if prev == '-' && next == '/' {
                    break;
                }
                prev = next;
            }
            continue;
        }
        out.push(ch);
    }
    out
}

fn statement_gap(name: &str, body: &str) -> Option<String> {
    let text: String = strip_lean_comments(statement_before_proof(body))
        .chars()
        .filter(|ch| !ch.is_whitespace())
        .collect();
    match name {
        "l1_total_is_sum_of_born_values" => {
            if text.contains("9/25") && text.contains("16/25") && text.contains("bornNum3") && text.contains("bornNum4") {
                None
            } else {
                Some("FQ-L1 theorem does not state the normalized ratios 9/25 and 16/25".into())
            }
        }
        "population_shadow_columns" => {
            let identity = text.contains("((1,0),(0,1))") && text.contains("identityKraus");
            let swap = text.contains("((0,1),(1,0))") && text.contains("swapKraus");
            if identity && swap {
                None
            } else {
                Some(
                    "FQ-CPTP theorem does not state identity columns ((1, 0), (0, 1)) and swap columns ((0, 1), (1, 0))"
                        .into(),
                )
            }
        }
        "seven_readings" => {
            if text.contains("bornSecpathX=1")
                && text.contains("=3")
                && text.contains("=-1")
                && text.contains("compSec")
                && text.contains("pathZ")
            {
                None
            } else {
                Some("FQ-RIVAL theorem does not state Born total 3 and competitor I3 -1".into())
            }
        }
        "column_sums_do_not_resolve_identity" => {
            if text.contains("gramOff")
                && text.contains("⟨1,1,0,0⟩")
                && text.contains("=1")
                && text.contains("⟨1,0,0,1⟩")
            {
                None
            } else {
                Some(
                    "FQ-CHANNEL-ISO theorem does not state gram off-diagonal 1 for Kraus ⟨1, 1, 0, 0⟩"
                        .into(),
                )
            }
        }
        "population_table_is_not_an_amplitude_test" => {
            if text.contains("bellPopulation=mixturePopulation")
                && text.contains("populationTable")
                && text.contains("none")
                && text.contains("some1")
            {
                None
            } else {
                Some(
                    "FQ-POP-TABLE theorem does not refuse a population table and split the determinants"
                        .into(),
                )
            }
        }
        _ => None,
    }
}

fn collect_decls(text: &str, decls: &mut Vec<(String, String, String)>) {
    let lines: Vec<&str> = text.lines().collect();
    let mut index = 0;
    while index < lines.len() {
        let trimmed = lines[index].trim_start();
        let kind = ["theorem ", "def ", "structure ", "inductive ", "abbrev "]
            .iter()
            .find_map(|prefix| trimmed.strip_prefix(prefix).map(|_| prefix.trim()));
        if let Some(kind) = kind {
            let rest = trimmed.trim_start_matches(kind).trim_start();
            let name: String = rest
                .chars()
                .take_while(|ch| ch.is_ascii_alphanumeric() || *ch == '_')
                .collect();
            if !name.is_empty() {
                let mut body = String::new();
                body.push_str(lines[index]);
                body.push('\n');
                let mut look = index + 1;
                while look < lines.len() {
                    let next = lines[look].trim_start();
                    if ["theorem ", "def ", "structure ", "inductive ", "abbrev "]
                        .iter()
                        .any(|prefix| next.starts_with(prefix))
                    {
                        break;
                    }
                    body.push_str(lines[look]);
                    body.push('\n');
                    look += 1;
                }
                decls.push((kind.to_string(), name, body));
            }
        }
        index += 1;
    }
}
