//! Contract-id uniqueness over the canonical contract corpus.
//!
//! AuthorityEffect: None. A `contract_id` that appears in two corpus files is refused by name;
//! the build never picks a winner. Also compiled into `build.rs` through `#[path]`, so no `crate::` paths.

use std::collections::BTreeMap;

/// `files` is `(corpus-relative path, file text)`. Returns `(contract_id, paths)` for every id
/// that occurs in more than one file, sorted. Files without a scalar `contract_id` are skipped
/// (the v1 loader and the projection registry account for those separately).
pub fn duplicate_contract_ids(files: &[(String, String)]) -> Vec<(String, Vec<String>)> {
    let mut by_id: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (path, text) in files {
        let Ok(doc) = serde_yaml::from_str::<serde_yaml::Value>(text) else {
            continue;
        };
        if let Some(id) = doc.get("contract_id").and_then(|v| v.as_str()) {
            by_id.entry(id.to_string()).or_default().push(path.clone());
        }
    }
    by_id
        .into_iter()
        .filter(|(_, paths)| paths.len() > 1)
        .map(|(id, mut paths)| {
            paths.sort();
            (id, paths)
        })
        .collect()
}
