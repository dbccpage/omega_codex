//! A paper package as the rules see it: relative posix path -> bytes. AuthorityEffect: None.
//!
//! The wire form is either `{"files": [{"path", "text"|"hex"}], "package_dir"?}`
//! or `{"directory": "<absolute path>"}`, which this module walks itself the
//! way Python's `os.walk` did (symlinked directories are listed, not entered).
//! `package_dir` only tells the rules that a real directory backs the package.

use serde_json::Value;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackageError {
    pub code: &'static str,
    pub message: String,
}

fn invalid(message: impl Into<String>) -> PackageError {
    PackageError {
        code: "PAPER_PACKAGE_INVALID",
        message: message.into(),
    }
}

#[derive(Debug, Clone, Default)]
pub struct Package {
    files: BTreeMap<String, Vec<u8>>,
    listed: Vec<String>,
    dir: Option<PathBuf>,
}

pub fn normalize(path: &str) -> String {
    path.replace('\\', "/").trim_start_matches('/').to_owned()
}

impl Package {
    /// An in-memory package with no backing directory.
    pub fn from_files<I, P>(files: I) -> Self
    where
        I: IntoIterator<Item = (P, Vec<u8>)>,
        P: AsRef<str>,
    {
        let mut map = BTreeMap::new();
        for (path, bytes) in files {
            map.insert(normalize(path.as_ref()), bytes);
        }
        let listed = map.keys().cloned().collect();
        Package {
            files: map,
            listed,
            dir: None,
        }
    }

    pub fn from_wire(value: Option<&Value>) -> Result<Self, PackageError> {
        let Some(Value::Object(object)) = value else {
            return Err(invalid("package must be an object"));
        };
        if let Some(Value::String(directory)) = object.get("directory") {
            if object.len() != 1 {
                return Err(invalid("a directory package carries no other fields"));
            }
            return Self::from_directory(Path::new(directory));
        }
        let Some(Value::Array(items)) = object.get("files") else {
            return Err(invalid("package.files must be an array"));
        };
        let mut map = BTreeMap::new();
        for item in items {
            let Some(path) = item.get("path").and_then(Value::as_str) else {
                return Err(invalid("each file needs a string path"));
            };
            let bytes = match (item.get("text"), item.get("hex")) {
                (Some(Value::String(text)), None) => text.as_bytes().to_vec(),
                (None, Some(Value::String(hex_text))) => {
                    hex::decode(hex_text).map_err(|e| invalid(format!("{path}: hex: {e}")))?
                }
                _ => return Err(invalid(format!("{path}: exactly one of text or hex"))),
            };
            map.insert(normalize(path), bytes);
        }
        let dir = match object.get("package_dir") {
            None | Some(Value::Null) => None,
            Some(Value::String(dir)) => Some(PathBuf::from(dir)),
            Some(_) => return Err(invalid("package_dir must be a string")),
        };
        let listed = map.keys().cloned().collect();
        Ok(Package {
            files: map,
            listed,
            dir,
        })
    }

    pub fn from_directory(root: &Path) -> Result<Self, PackageError> {
        let root = std::fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
        let mut package = Package {
            dir: Some(root.clone()),
            ..Package::default()
        };
        if root.is_dir() {
            walk(&root, &root, &mut package)?;
        }
        package.listed.sort();
        Ok(package)
    }

    /// A directory backs this package (Python's `ctx.package_dir is not None`).
    pub fn has_directory(&self) -> bool {
        self.dir.is_some()
    }

    pub fn directory(&self) -> Option<&Path> {
        self.dir.as_deref()
    }

    pub fn name(&self) -> String {
        self.dir
            .as_ref()
            .and_then(|d| d.file_name())
            .map(|n| n.to_string_lossy().into_owned())
            .unwrap_or_else(|| "virtual_package".to_owned())
    }

    /// Sorted relative paths.
    pub fn list_paths(&self) -> &[String] {
        &self.listed
    }

    pub fn has_file(&self, path: &str) -> bool {
        self.files.contains_key(&normalize(path))
    }

    pub fn read_bytes(&self, path: &str) -> &[u8] {
        self.files
            .get(&normalize(path))
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    /// UTF-8 with replacement, as Python's `errors="replace"` read.
    pub fn read_text(&self, path: &str) -> String {
        String::from_utf8_lossy(self.read_bytes(path)).into_owned()
    }

    pub fn find_files(&self, pattern: &regex::Regex) -> Vec<&str> {
        self.listed
            .iter()
            .filter(|p| pattern.is_match(p))
            .map(String::as_str)
            .collect()
    }

    pub fn primary_tex(&self) -> Option<&str> {
        self.listed
            .iter()
            .find(|p| !p.contains('/') && p.ends_with(".tex"))
            .map(String::as_str)
    }

    pub fn primary_markdown(&self) -> Option<&str> {
        self.listed
            .iter()
            .find(|p| {
                !p.contains('/')
                    && p.ends_with(".md")
                    && !p.ends_with("_change_log.md")
                    && !p.ends_with("_claim_ledger.md")
                    && !p.ends_with("_math_spine.md")
                    && p.as_str() != "README.md"
            })
            .map(String::as_str)
    }

    pub fn primary_pdf(&self) -> Option<&str> {
        self.listed
            .iter()
            .find(|p| !p.contains('/') && p.ends_with(".pdf"))
            .or_else(|| {
                self.listed
                    .iter()
                    .find(|p| p.starts_with("docs/") && p.ends_with(".pdf"))
            })
            .map(String::as_str)
    }

    pub fn sha256_hex(&self, path: &str) -> String {
        use sha2::{Digest, Sha256};
        hex::encode(Sha256::digest(self.read_bytes(path)))
    }
}

fn walk(root: &Path, dir: &Path, package: &mut Package) -> Result<(), PackageError> {
    let entries = std::fs::read_dir(dir).map_err(|e| invalid(format!("{}: {e}", dir.display())))?;
    let mut names: Vec<_> = entries.filter_map(Result::ok).collect();
    names.sort_by_key(|e| e.file_name());
    for entry in names {
        let path = entry.path();
        let is_link = entry.file_type().map(|t| t.is_symlink()).unwrap_or(false);
        if path.is_dir() {
            if !is_link {
                walk(root, &path, package)?;
            }
            continue;
        }
        let Ok(rel) = path.strip_prefix(root) else {
            continue;
        };
        let rel = rel
            .components()
            .map(|c| c.as_os_str().to_string_lossy().into_owned())
            .collect::<Vec<_>>()
            .join("/");
        package.listed.push(rel.clone());
        if let Ok(bytes) = std::fs::read(&path) {
            package.files.insert(rel, bytes);
        }
    }
    Ok(())
}
