//! Dependency-free source inventory for a potentially incomplete Rust move.
//!
//! Compile with `rustc tools/source_inventory.rs -O -o <temporary executable>`
//! and run from `code/rust`.  It does not invoke Cargo or write into `src/`.
//!
//! The committed ledgers record 4,284 files in the migration worktree scanned
//! by revision 9f7045528. Against that revision, 56 paths were local to the
//! scan, 21 had different bytes and six tracked Rust files were absent.
//! Four local paths were Cargo-generated outputs. To inspect another checkout,
//! pass its source root and two fresh output paths as positional arguments.

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::io::{self, Write};
use std::path::{Path, PathBuf};

const SCHEMA: &str = "omega-codex-rust-source-inventory/v1";

#[derive(Clone)]
struct ModuleDecl {
    name: String,
    line: usize,
    status: String,
    candidates: Vec<String>,
    resolved: Vec<String>,
}

#[derive(Clone)]
struct HeadResolution {
    head: String,
    status: String,
    candidates: Vec<String>,
}

#[derive(Clone)]
struct CrateImport {
    line: usize,
    statement: String,
    heads: Vec<HeadResolution>,
}

struct FileRecord {
    path: String,
    bytes: usize,
    sha256: String,
    normalized_sha256: String,
    signatures: Vec<String>,
    modules: Vec<ModuleDecl>,
    imports: Vec<CrateImport>,
}

fn sha256(bytes: &[u8]) -> [u8; 32] {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let mut message = bytes.to_vec();
    let bit_len = (message.len() as u64).wrapping_mul(8);
    message.push(0x80);
    while message.len() % 64 != 56 {
        message.push(0);
    }
    message.extend_from_slice(&bit_len.to_be_bytes());
    let mut h = [
        0x6a09e667u32, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    for chunk in message.chunks_exact(64) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes(chunk[4 * i..4 * i + 4].try_into().unwrap());
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let (mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut z) =
            (h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7]);
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let choose = (e & f) ^ ((!e) & g);
            let temp1 = z.wrapping_add(s1).wrapping_add(choose).wrapping_add(K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let majority = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(majority);
            z = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }
        h[0] = h[0].wrapping_add(a); h[1] = h[1].wrapping_add(b); h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d); h[4] = h[4].wrapping_add(e); h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g); h[7] = h[7].wrapping_add(z);
    }
    let mut result = [0u8; 32];
    for (index, word) in h.iter().enumerate() {
        result[4 * index..4 * index + 4].copy_from_slice(&word.to_be_bytes());
    }
    result
}

fn digest(bytes: &[u8]) -> String {
    sha256(bytes).iter().map(|byte| format!("{byte:02x}")).collect()
}

fn json_string(value: &str) -> String {
    let mut result = String::from("\"");
    for character in value.chars() {
        match character {
            '"' => result.push_str("\\\""), '\\' => result.push_str("\\\\"), '\n' => result.push_str("\\n"),
            '\r' => result.push_str("\\r"), '\t' => result.push_str("\\t"),
            c if c.is_control() => result.push_str(&format!("\\u{:04x}", c as u32)), c => result.push(c),
        }
    }
    result.push('"');
    result
}

fn json_strings(values: &[String]) -> String {
    format!("[{}]", values.iter().map(|value| json_string(value)).collect::<Vec<_>>().join(","))
}

fn is_ident(byte: u8) -> bool { byte.is_ascii_alphanumeric() || byte == b'_' }

fn raw_string_end(bytes: &[u8], start: usize) -> Option<usize> {
    let mut index = start;
    if bytes.get(index..index + 2) == Some(b"br") { index += 2; }
    else if bytes.get(index) == Some(&b'r') { index += 1; }
    else { return None; }
    let hashes_start = index;
    while bytes.get(index) == Some(&b'#') { index += 1; }
    if bytes.get(index) != Some(&b'"') { return None; }
    let hashes = index - hashes_start;
    index += 1;
    while index < bytes.len() {
        if bytes[index] == b'"' && bytes.get(index + 1..index + 1 + hashes) == Some(&bytes[hashes_start..hashes_start + hashes]) {
            return Some(index + 1 + hashes);
        }
        index += 1;
    }
    Some(bytes.len())
}

fn quoted_end(bytes: &[u8], start: usize) -> usize {
    let quote = bytes[start];
    let mut index = start + 1;
    while index < bytes.len() {
        if bytes[index] == b'\\' { index += 2; }
        else if bytes[index] == quote { return index + 1; }
        else { index += 1; }
    }
    bytes.len()
}

fn literal_end(bytes: &[u8], start: usize) -> Option<usize> {
    match bytes[start] {
        b'"' => Some(quoted_end(bytes, start)),
        b'\'' => {
            // A character literal has one scalar or escape and a closing quote.
            // Lifetimes and loop labels share the opening apostrophe.
            let body = start + 1;
            let first = *bytes.get(body)?;
            let closing = match first {
                b'\n' | b'\r' | b'\'' => return None,
                b'\\' => match bytes.get(body + 1)? {
                    b'x' => body + 4,
                    b'u' if bytes.get(body + 2) == Some(&b'{') => {
                        body + 4 + bytes.get(body + 3..)?.iter().position(|b| *b == b'}')?
                    }
                    _ => body + 2,
                },
                ascii if ascii.is_ascii() => body + 1,
                scalar => body + scalar.leading_ones() as usize,
            };
            (bytes.get(closing) == Some(&b'\'')).then_some(closing + 1)
        }
        _ => raw_string_end(bytes, start),
    }
}

fn masked_source(text: &str) -> String {
    let bytes = text.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut index = 0;
    while index < bytes.len() {
        if bytes.get(index..index + 2) == Some(b"//") {
            let end = bytes[index..].iter().position(|b| *b == b'\n').map(|n| index + n).unwrap_or(bytes.len());
            out.extend(bytes[index..end].iter().map(|_| b' ')); index = end;
        } else if bytes.get(index..index + 2) == Some(b"/*") {
            let start = index; let mut depth = 1; index += 2;
            while index < bytes.len() && depth > 0 {
                if bytes.get(index..index + 2) == Some(b"/*") { depth += 1; index += 2; }
                else if bytes.get(index..index + 2) == Some(b"*/") { depth -= 1; index += 2; }
                else { index += 1; }
            }
            out.extend(bytes[start..index].iter().map(|b| if *b == b'\n' { b'\n' } else { b' ' }));
        } else if let Some(end) = literal_end(bytes, index) {
            out.extend(bytes[index..end].iter().map(|b| if *b == b'\n' { b'\n' } else { b' ' })); index = end;
        } else { out.push(bytes[index]); index += 1; }
    }
    String::from_utf8(out).unwrap()
}

fn lexical_normalization(text: &str) -> Vec<u8> {
    let bytes = text.as_bytes(); let mut out = Vec::with_capacity(bytes.len()); let mut index = 0;
    while index < bytes.len() {
        if bytes.get(index..index + 2) == Some(b"//") {
            index = bytes[index..].iter().position(|b| *b == b'\n').map(|n| index + n).unwrap_or(bytes.len());
        } else if bytes.get(index..index + 2) == Some(b"/*") {
            let mut depth = 1; index += 2;
            while index < bytes.len() && depth > 0 { if bytes.get(index..index+2) == Some(b"/*") { depth += 1; index += 2; } else if bytes.get(index..index+2) == Some(b"*/") { depth -= 1; index += 2; } else { index += 1; } }

        } else if let Some(end) = literal_end(bytes, index) {
            if !out.is_empty() { out.push(0x1f); } out.extend_from_slice(&bytes[index..end]); index = end;
        } else if bytes[index].is_ascii_whitespace() { index += 1; }
        else if is_ident(bytes[index]) {
            let start = index; while index < bytes.len() && is_ident(bytes[index]) { index += 1; }
            if !out.is_empty() { out.push(0x1f); } out.extend_from_slice(&bytes[start..index]);
        } else { if !out.is_empty() { out.push(0x1f); } out.push(bytes[index]); index += 1; }
    }
    out
}

fn walk_rs(directory: &Path, files: &mut Vec<PathBuf>) -> io::Result<()> {
    for entry in fs::read_dir(directory)? {
        let entry = entry?;
        let path = entry.path();
        let kind = entry.file_type()?;
        if kind.is_symlink() {
            return Err(io::Error::new(io::ErrorKind::InvalidInput,
                format!("symbolic link in source tree: {}", path.display())));
        }
        if kind.is_dir() {
            walk_rs(&path, files)?;
        } else if kind.is_file() && path.extension().and_then(|ext| ext.to_str()) == Some("rs") {
            files.push(path);
        }
    }
    Ok(())
}

fn rel(path: &Path, root: &Path) -> String { path.strip_prefix(root).unwrap_or(path).to_string_lossy().replace('\\', "/") }

fn nearest_crate_root(path: &Path, source_root: &Path) -> Option<PathBuf> {
    let mut directory = path.parent()?;
    loop {
        for name in ["lib.rs", "main.rs"] {
            let candidate = directory.join(name);
            if candidate.is_file() { return Some(candidate); }
        }
        if directory == source_root { break; }
        directory = directory.parent()?;
    }
    None
}

fn trim_visibility(value: &str) -> &str {
    let value = value.trim_start();
    if let Some(rest) = value.strip_prefix("pub(") { return rest.split_once(')').map(|(_, tail)| tail.trim_start()).unwrap_or(value); }
    value.strip_prefix("pub ").unwrap_or(value).trim_start()
}

fn identifier_after(value: &str, keyword: &str) -> Option<String> {
    let rest = value.strip_prefix(keyword)?.trim_start();
    let name: String = rest.bytes().take_while(|byte| is_ident(*byte)).map(char::from).collect();
    (!name.is_empty()).then_some(name)
}

fn module_candidates(path: &Path, name: &str) -> Vec<PathBuf> {
    let base = match path.file_name().and_then(|name| name.to_str()) { Some("lib.rs" | "main.rs" | "mod.rs") => path.parent().unwrap().to_path_buf(), _ => path.parent().unwrap().join(path.file_stem().unwrap()), };
    vec![base.join(format!("{name}.rs")), base.join(name).join("mod.rs")]
}

fn import_heads(statement: &str) -> Vec<String> {
    let Some((_, tail)) = statement.split_once("crate::") else { return vec![]; };
    let tail = tail.trim().trim_end_matches(';').trim();
    if tail.starts_with('{') {
        let inner = tail.trim_start_matches('{').trim_end_matches('}');
        return inner.split(',').filter_map(|part| {
            let name: String = part.trim_start().bytes().take_while(|byte| is_ident(*byte)).map(char::from).collect();
            (!name.is_empty()).then_some(name)
        }).collect();
    }
    let name: String = tail.bytes().take_while(|byte| is_ident(*byte)).map(char::from).collect();
    if name.is_empty() { vec![] } else { vec![name] }
}

fn top_level_signatures(masked: &str) -> Vec<String> {
    let mut depth = 0i32; let mut signatures = vec![];
    for line in masked.lines() {
        let trimmed = trim_visibility(line.trim());
        if depth == 0 && ["struct", "trait", "fn", "impl"].iter().any(|kind| trimmed.starts_with(kind) && trimmed[kind.len()..].starts_with(|c: char| c.is_whitespace() || c == '<')) {
            signatures.push(trimmed.split(['{', ';']).next().unwrap().trim().to_owned());
        }
        depth += line.matches('{').count() as i32 - line.matches('}').count() as i32; depth = depth.max(0);
    }
    signatures
}

fn module_json(declaration: &ModuleDecl) -> String {
    format!("{{\"candidate_paths\":{},\"line\":{},\"name\":{},\"resolved_paths\":{},\"status\":{}}}", json_strings(&declaration.candidates), declaration.line, json_string(&declaration.name), json_strings(&declaration.resolved), json_string(&declaration.status))
}

fn import_json(import: &CrateImport) -> String {
    let heads = import.heads.iter().map(|head| format!("{{\"candidate_paths\":{},\"head\":{},\"status\":{}}}", json_strings(&head.candidates), json_string(&head.head), json_string(&head.status))).collect::<Vec<_>>().join(",");
    format!("{{\"heads\":[{}],\"import\":{},\"line\":{}}}", heads, json_string(&import.statement), import.line)
}

fn main() -> io::Result<()> {
    let mut arguments = env::args().skip(1);
    let source_arg = arguments.next().unwrap_or_else(|| "src".to_owned());
    let inventory_arg = arguments.next().unwrap_or_else(|| "inventory.jsonl".to_owned());
    let missing_arg = arguments.next().unwrap_or_else(|| "missing_candidates.json".to_owned());
    let source_root = fs::canonicalize(source_arg)?;
    let mut files = vec![]; walk_rs(&source_root, &mut files)?; files.sort();
    let mut records = vec![];
    for path in files {
        let raw = fs::read(&path)?; let text = String::from_utf8_lossy(&raw); let masked = masked_source(&text);
        let root = nearest_crate_root(&path, &source_root);
        let mut modules = vec![]; let mut imports = vec![]; let mut pending_import: Option<(usize, String)> = None;
        for (offset, line) in masked.lines().enumerate() {
            let number = offset + 1; let stripped = trim_visibility(line.trim());
            if let Some((start, statement)) = pending_import.as_mut() {
                statement.push(' '); statement.push_str(stripped);
                if !stripped.contains(';') { continue; }
                let statement = std::mem::take(statement); let heads = import_heads(&statement).into_iter().map(|head| {
                    let candidates = root.as_ref().map(|root| vec![root.parent().unwrap().join(format!("{head}.rs")), root.parent().unwrap().join(&head).join("mod.rs")]).unwrap_or_default();
                    let existing: Vec<String> = candidates.iter().filter(|candidate| candidate.is_file()).map(|candidate| rel(candidate, &source_root)).collect();
                    HeadResolution { head, status: if existing.is_empty() { if root.is_some() { "missing-source-candidate" } else { "unmapped-package" }.to_owned() } else { "resolved-source-module".to_owned() }, candidates: candidates.iter().map(|candidate| rel(candidate, &source_root)).collect() }
                }).collect();
                imports.push(CrateImport { line: *start, statement, heads }); pending_import = None; continue;
            }
            if stripped.starts_with("mod ") && stripped.ends_with(';') {
                if let Some(name) = identifier_after(stripped, "mod") {
                    let candidates = module_candidates(&path, &name); let resolved: Vec<String> = candidates.iter().filter(|candidate| candidate.is_file()).map(|candidate| rel(candidate, &source_root)).collect();
                    modules.push(ModuleDecl { name, line: number, status: if resolved.is_empty() { "missing-source-candidate" } else { "resolved-source-module" }.to_owned(), candidates: candidates.iter().map(|candidate| rel(candidate, &source_root)).collect(), resolved });
                }
            }
            if stripped.starts_with("use crate::") {
                if stripped.contains(';') {
                    let heads = import_heads(stripped).into_iter().map(|head| {
                        let candidates = root.as_ref().map(|root| vec![root.parent().unwrap().join(format!("{head}.rs")), root.parent().unwrap().join(&head).join("mod.rs")]).unwrap_or_default(); let exists = candidates.iter().any(|candidate| candidate.is_file());
                        HeadResolution { head, status: if exists { "resolved-source-module" } else if root.is_some() { "missing-source-candidate" } else { "unmapped-package" }.to_owned(), candidates: candidates.iter().map(|candidate| rel(candidate, &source_root)).collect() }
                    }).collect(); imports.push(CrateImport { line: number, statement: stripped.to_owned(), heads });
                } else { pending_import = Some((number, stripped.to_owned())); }
            }
        }
        records.push(FileRecord { path: rel(&path, &source_root), bytes: raw.len(), sha256: digest(&raw), normalized_sha256: digest(&lexical_normalization(&text)), signatures: top_level_signatures(&masked), modules, imports });
    }
    let mut exact: BTreeMap<String, Vec<usize>> = BTreeMap::new(); let mut normalized: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for (index, record) in records.iter().enumerate() { exact.entry(record.sha256.clone()).or_default().push(index); normalized.entry(record.normalized_sha256.clone()).or_default().push(index); }
    let exact_groups: BTreeMap<String, Vec<usize>> = exact.into_iter().filter(|(_, group)| group.len() > 1).collect();
    let near_groups: BTreeMap<String, Vec<usize>> = normalized.into_iter().filter(|(_, group)| group.len() > 1 && group.iter().map(|index| &records[*index].sha256).collect::<BTreeSet<_>>().len() > 1).collect();
    let inventory_path = PathBuf::from(inventory_arg); if let Some(parent) = inventory_path.parent() { fs::create_dir_all(parent)?; }
    let mut inventory = fs::File::create(&inventory_path)?;
    writeln!(inventory, "{{\"file_count\":{},\"normalization\":\"comments and non-literal whitespace removed; literals retained; lexical candidate signal only\",\"record_type\":\"metadata\",\"schema\":{}}}", records.len(), json_string(SCHEMA))?;
    for record in &records {
        let exact_group = exact_groups.get(&record.sha256).cloned().unwrap_or_default(); let near_group = near_groups.get(&record.normalized_sha256).cloned().unwrap_or_default();
        let modules = record.modules.iter().map(module_json).collect::<Vec<_>>().join(","); let imports = record.imports.iter().map(import_json).collect::<Vec<_>>().join(",");
        let exact_paths: Vec<String> = exact_group.iter().map(|index| records[*index].path.clone()).collect(); let canonical = exact_paths.first().cloned().unwrap_or_else(|| record.path.clone()); let near_paths: Vec<String> = near_group.iter().map(|index| records[*index].path.clone()).collect();
        writeln!(inventory, "{{\"byte_identical_quarantine\":{{\"canonical_path\":{},\"group_paths\":{},\"status\":{}}},\"bytes\":{},\"comment_whitespace_normalized_sha256\":{},\"crate_imports\":[{}],\"mod_declarations\":[{}],\"near_duplicate_paths\":{},\"path\":{},\"schema\":{},\"sha256\":{},\"top_level_item_signatures\":{}}}", json_string(&canonical), json_strings(&exact_paths), json_string(if exact_paths.is_empty() { "unique-bytes" } else { "quarantine-candidate" }), record.bytes, json_string(&record.normalized_sha256), imports, modules, json_strings(&near_paths), json_string(&record.path), json_string(SCHEMA), json_string(&record.sha256), json_strings(&record.signatures))?;
    }
    let missing_path = PathBuf::from(missing_arg); if let Some(parent) = missing_path.parent() { fs::create_dir_all(parent)?; }
    let missing_modules: Vec<String> = records.iter().flat_map(|record| record.modules.iter().filter(move |entry| entry.status == "missing-source-candidate").map(move |entry| format!("{{\"source\":{},{}", json_string(&record.path), &module_json(entry)[1..]))).collect();
    let missing_imports: Vec<String> = records.iter().flat_map(|record| record.imports.iter().flat_map(move |entry| entry.heads.iter().filter(move |head| head.status == "missing-source-candidate").map(move |head| format!("{{\"candidate_paths\":{},\"head\":{},\"import\":{},\"line\":{},\"source\":{},\"status\":{}}}", json_strings(&head.candidates), json_string(&head.head), json_string(&entry.statement), entry.line, json_string(&record.path), json_string(&head.status))))).collect();
    let exact_json = exact_groups.iter().map(|(hash, group)| format!("{}:{}", json_string(hash), json_strings(&group.iter().map(|index| records[*index].path.clone()).collect::<Vec<_>>()))).collect::<Vec<_>>().join(",");
    let near_json = near_groups.iter().map(|(hash, group)| format!("{}:{}", json_string(hash), json_strings(&group.iter().map(|index| records[*index].path.clone()).collect::<Vec<_>>()))).collect::<Vec<_>>().join(",");
    let mut missing = fs::File::create(&missing_path)?;
    writeln!(missing, "{{\"byte_identical_quarantine_groups\":{{{}}},\"comment_whitespace_near_duplicate_groups\":{{{}}},\"limits\":[\"A lexical normalized hash is a review cue, not semantic equivalence.\",\"crate imports can target reexports, generated items, or conditional modules; entries are candidates for review.\",\"Only file-backed mod declarations and first crate import path segments are resolved.\"],\"missing_crate_import_candidates\":[{}],\"missing_mod_candidates\":[{}],\"schema\":{},\"summary\":{{\"byte_identical_files\":{},\"byte_identical_groups\":{},\"comment_whitespace_near_duplicate_groups\":{},\"missing_crate_import_candidates\":{},\"missing_mod_candidates\":{},\"rust_files\":{}}}}}", exact_json, near_json, missing_imports.join(","), missing_modules.join(","), json_string(SCHEMA), exact_groups.values().map(Vec::len).sum::<usize>(), exact_groups.len(), near_groups.len(), missing_imports.len(), missing_modules.len(), records.len())?;
    println!("{{\"byte_identical_groups\":{},\"inventory\":{},\"missing\":{},\"missing_crate_import_candidates\":{},\"missing_mod_candidates\":{},\"near_duplicate_groups\":{},\"rust_files\":{}}}", exact_groups.len(), json_string(&inventory_path.to_string_lossy()), json_string(&missing_path.to_string_lossy()), missing_imports.len(), missing_modules.len(), near_groups.len(), records.len());
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{lexical_normalization, masked_source};

    #[test]
    fn declarations_after_lifetimes_and_labels_stay_visible() {
        let source = "type T = &'static str;\nmod next;\n'another: loop { break 'another; }\nuse crate::item;";
        assert_eq!(masked_source(source), source);
    }

    #[test]
    fn literals_keep_their_contents_in_the_digest_only() {
        for literal in ["'x'", "'é'", r"'\x27'", r"'\u{1F600}'", r"'\''", r#""//""#, r##"r#"/*"#"##] {
            assert_eq!(masked_source(literal), " ".repeat(literal.len()));
            assert_eq!(lexical_normalization(literal), literal.as_bytes());
        }
    }

    #[test]
    fn leading_comments_and_whitespace_do_not_change_the_digest() {
        assert_eq!(lexical_normalization("mod x;"), lexical_normalization("  /* nested /* note */ */\nmod x;"));
        assert_ne!(lexical_normalization("mod x;"), lexical_normalization("modx;"));
    }
}

#[cfg(all(test, unix))]
mod test_scan_links;

#[cfg(all(test, unix))]
#[test]
fn inventory_rejects_file_and_directory_links() {
    test_scan_links::check(|dir| walk_rs(dir, &mut Vec::new()));
}
