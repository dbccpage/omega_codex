use crate::Result;
use regex::Regex;
use std::{
    collections::{HashMap, HashSet},
    fs, io,
    path::{Component, Path, PathBuf},
    sync::LazyLock,
};

const SEALED_PAPERS: &[&str] = &[
    "000_relational_reasoning_and_rsi_impossibility",
    "001_contextual_prediction_and_self_certification",
    "002_institutions_that_can_know",
    "003_bell_positive_extensions_and_projection_residuals",
    "bell_research_history",
    "research",
];
const LINE_ENDINGS: &[char] = &[
    '\n', '\r', '\x0b', '\x0c', '\x1c', '\x1d', '\x1e', '\u{85}', '\u{2028}', '\u{2029}',
];

static INLINE_LINK: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"\]\(([^)]+)\)").expect("inline link pattern"));
static REFERENCE_LINK: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"(?m)^\[[^\]]+\]:\s*(\S+)").expect("reference link pattern"));
static HTML_ANCHOR: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r#"<a\s+(?:id|name)=["']([^"'<>]+)["']\s*>\s*</a>"#).expect("HTML anchor pattern")
});
static HEADING_PUNCTUATION: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"[^\p{L}\p{N}_\- ]").expect("heading punctuation pattern"));

pub fn read_text(path: &Path) -> io::Result<String> {
    let text = fs::read_to_string(path)
        .map_err(|err| io::Error::new(err.kind(), format!("{}: {err}", path.display())))?;
    if text.contains('\r') {
        Ok(text.replace("\r\n", "\n").replace('\r', "\n"))
    } else {
        Ok(text)
    }
}

pub fn lines(text: &str) -> impl Iterator<Item = &str> {
    text.split_terminator(LINE_ENDINGS)
}

fn read_markdown(path: &Path) -> io::Result<String> {
    let mut text = read_text(path)?;
    if text.starts_with('\u{feff}') {
        text.drain(..'\u{feff}'.len_utf8());
    }
    Ok(text)
}

fn fence(line: &str) -> Option<(u8, usize, &str)> {
    let marker = line.trim_start_matches(' ');
    if line.len() - marker.len() > 3 {
        return None;
    }
    let first = *marker.as_bytes().first()?;
    if !matches!(first, b'\x60' | b'~') {
        return None;
    }
    let width = marker.bytes().take_while(|&byte| byte == first).count();
    (width >= 3).then(|| (first, width, &marker[width..]))
}

fn visible_markdown(text: &str) -> String {
    let mut visible = String::with_capacity(text.len());
    let mut delimiter = None;
    for line in text.split_inclusive(LINE_ENDINGS) {
        if let Some((kind, width)) = delimiter {
            if fence(line).is_some_and(|(next, count, tail)| {
                next == kind && count >= width && tail.trim().is_empty()
            }) {
                delimiter = None;
            }
        } else if let Some((kind, count, _)) =
            fence(line).filter(|(kind, _, tail)| *kind == b'~' || !tail.contains('\x60'))
        {
            delimiter = Some((kind, count));
        } else {
            visible.push_str(line);
        }
    }
    visible
}

fn anchors(text: &str) -> HashSet<String> {
    let visible = visible_markdown(text);
    let mut found: HashSet<_> = HTML_ANCHOR
        .captures_iter(&visible)
        .map(|anchor| anchor[1].to_owned())
        .collect();
    let mut seen = HashMap::<String, usize>::new();
    for line in lines(&visible) {
        let marks = line.bytes().take_while(|&byte| byte == b'#').count();
        if !(1..=6).contains(&marks) || line.as_bytes().get(marks) != Some(&b' ') {
            continue;
        }
        let title = line[marks..].trim().to_lowercase();
        let slug = HEADING_PUNCTUATION
            .replace_all(&title, "")
            .replace(' ', "-");
        let occurrences = seen.entry(slug.clone()).or_default();
        let id = if *occurrences == 0 {
            slug
        } else {
            format!("{slug}-{occurrences}")
        };
        found.insert(id);
        *occurrences += 1;
    }
    found
}

fn skip_link_scan(path: &Path) -> bool {
    if path
        .components()
        .any(|part| matches!(part.as_os_str().to_str(), Some(".git" | ".lake" | "target")))
    {
        return true;
    }
    if let Ok(archive_path) = path.strip_prefix("atlas/archive") {
        if archive_path == Path::new("README.md")
            || archive_path
                .iter()
                .next()
                .and_then(|part| part.to_str())
                .is_some_and(|part| SEALED_PAPERS.contains(&part))
        {
            return true;
        }
    } else if path.iter().any(|part| part == "archive") {
        return true;
    }
    // Frozen publication sources retain the paths used in the original checkout.
    path.strip_prefix("dag/derivations/publication_records/evidence")
        .ok()
        .and_then(|part| part.iter().next())
        .and_then(|part| part.to_str())
        .is_some_and(|part| part.contains("-source-"))
}

fn markdown_files(root: &Path) -> io::Result<Vec<PathBuf>> {
    let mut files = Vec::new();
    let mut directories = vec![root.to_owned()];
    while let Some(directory) = directories.pop() {
        for entry in fs::read_dir(directory)? {
            let entry = entry?;
            let path = entry.path();
            if skip_link_scan(
                path.strip_prefix(root)
                    .expect("walk stays in the repository"),
            ) {
                continue;
            }
            if entry.file_type()?.is_dir() {
                directories.push(path);
            } else if path
                .extension()
                .and_then(|part| part.to_str())
                .is_some_and(|extension| {
                    extension == "md" || (cfg!(windows) && extension.eq_ignore_ascii_case("md"))
                })
            {
                files.push(path);
            }
        }
    }
    files.sort_unstable();
    Ok(files)
}

fn unquote(input: &str) -> String {
    let mut decoded = Vec::with_capacity(input.len());
    let mut bytes = input.as_bytes().iter().copied().peekable();
    while let Some(byte) = bytes.next() {
        if byte == b'%' {
            // Skip the two hexadecimal bytes only after confirming both are present.
            let mut ahead = bytes.clone();
            if let Some((high, low)) = ahead.next().zip(ahead.next()).and_then(|(high, low)| {
                char::from(high)
                    .to_digit(16)
                    .zip(char::from(low).to_digit(16))
            }) {
                decoded.push((high * 16 + low) as u8);
                bytes = ahead;
                continue;
            }
        }
        decoded.push(byte);
    }
    String::from_utf8_lossy(&decoded).into_owned()
}

fn normalized_path(path: &Path) -> PathBuf {
    let mut normalized = PathBuf::new();
    for part in path.components() {
        match part {
            Component::CurDir => {}
            Component::ParentDir => {
                normalized.pop();
            }
            _ => normalized.push(part),
        }
    }
    normalized
}

fn resolve_link(root: &Path, origin: &Path, relative: &Path, link: &str) -> PathBuf {
    if link.is_empty() {
        return origin.to_owned();
    }
    // The archived source bytes are covered by the reading log or publication receipts.
    if relative == Path::new("atlas/archive/rsi_large_archives.md")
        && link == "../../receipts/pr51_research_restoration.json"
    {
        return root
            .join("dag/derivations/research_restoration/receipts/pr51_research_restoration.json");
    }
    if link == "../../../tools/replay_papers_007_008.py"
        && [
            "atlas/archive/007_mathematics_without_a_human_container/README.md",
            "atlas/archive/008_carrier_relative_first_contact/README.md",
        ]
        .iter()
        .any(|source| relative == Path::new(source))
    {
        return root.join("code/rust/src/bin/replay_papers_007_008/main.rs");
    }
    normalized_path(
        &origin
            .parent()
            .expect("Markdown has a parent directory")
            .join(link),
    )
}

pub fn verify_links(root: &Path) -> Result<usize> {
    let files = markdown_files(root)?;
    let mut failures = Vec::new();
    let mut known_paths = HashMap::new();
    let mut known_anchors = HashMap::new();
    for file in &files {
        let relative = file.strip_prefix(root)?;
        let text = visible_markdown(&read_markdown(file)?);
        for captures in INLINE_LINK
            .captures_iter(&text)
            .chain(REFERENCE_LINK.captures_iter(&text))
        {
            let raw = &captures[1];
            if raw.contains("://") || raw.starts_with("mailto:") || raw.starts_with("data:") {
                continue;
            }
            let link = unquote(raw.trim_matches(['<', '>']));
            let (path, fragment) = link.split_once('#').unwrap_or((&link, ""));
            let target = resolve_link(root, file, relative, path);
            if !*known_paths
                .entry(target.clone())
                .or_insert_with(|| target.exists())
            {
                failures.push(format!("{}: missing {link}", relative.display()));
            } else if !fragment.is_empty() && target.extension().is_some_and(|ext| ext == "md") {
                let target_anchors = match known_anchors.entry(target) {
                    std::collections::hash_map::Entry::Occupied(entry) => entry.into_mut(),
                    std::collections::hash_map::Entry::Vacant(entry) => {
                        let content = read_markdown(entry.key())?;
                        entry.insert(anchors(&content))
                    }
                };
                if !target_anchors.contains(fragment) {
                    failures.push(format!("{}: missing anchor {link}", relative.display()));
                }
            }
        }
    }
    if failures.is_empty() {
        Ok(files.len())
    } else {
        Err(failures.join("\n").into())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fenced_examples_do_not_supply_anchor_definitions_or_links() {
        let input = "# Same title\n~~~markdown\n# Hidden\n[ignored](missing)\n~~~\n\
                     # Same title\n<a name='manual'></a>\n";
        assert_eq!(
            anchors(input),
            ["same-title", "same-title-1", "manual"]
                .into_iter()
                .map(str::to_owned)
                .collect()
        );
        assert!(!INLINE_LINK.is_match(&visible_markdown(input)));
    }

    #[test]
    fn percent_encoded_paths_are_decoded_as_utf8() {
        assert_eq!(unquote("a%20b#%CE%B1%XX%"), "a b#α%XX%");
    }
}
