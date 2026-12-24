//! --- yaml
//! title: L144 Citation Compiler
//! file_name: l144_citation_compiler.rs
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Meta Verification
//! substrate: Rust
//! version: 1
//! ---

//! L144 — Citation Compiler (RU-TEXTBOOK)
//!
//! **Operator:** Manages bibliography references and inline citations.
//!
//! ```text
//! compile_citations: (Document, DB) → (DocumentWithRefs, Bibliography)
//! ```

use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CitationDB {
    /// cite_key -> Full formatted citation
    pub references: HashMap<String, String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CompiledBibliography {
    pub formatted_text: String,
    pub ordered_keys: Vec<String>,
}

pub fn compile_citations(document: &str, db: &CitationDB) -> (String, CompiledBibliography) {
    let mut keys = HashSet::new();
    let mut ordered = Vec::new();

    // Naive regex-like extraction for [@cite_key]
    let words: Vec<&str> = document.split_whitespace().collect();
    {
        let mut __iter = (words).into_iter();
        loop {
            match __iter.next() {
                Some(w) => {
                    if w.starts_with("[@") && w.ends_with("]") {
                        let key = w[2..w.len() - 1].to_string();
                        if keys.insert(key.clone()) {
                            ordered.push(key);
                        }
                    }
                }
                None => break,
            }
        }
    }

    let mut bib_text = String::from("## Bibliography\n");
    {
        let mut __iter = (ordered.iter().enumerate()).into_iter();
        loop {
            match __iter.next() {
                Some((idx, k)) => {
                    let ref_text = db
                        .references
                        .get(k)
                        .unwrap_or(&"Missing Reference".to_string())
                        .clone();
                    bib_text.push_str(&format!("[{}] {}\n", idx + 1, ref_text));
                }
                None => break,
            }
        }
    }

    (
        document.to_string(),
        CompiledBibliography {
            formatted_text: bib_text,
            ordered_keys: ordered,
        },
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_citation_compiler() {
        let mut refs = HashMap::new();
        refs.insert("Smith20".into(), "Smith, J. (2020).".into());
        let db = CitationDB { references: refs };

        let doc = "We use the method of [@Smith20].";
        let (_, bib) = compile_citations(doc, &db);
        assert_eq!(bib.ordered_keys.len(), 1);
        assert!(bib.formatted_text.contains("[1] Smith, J. (2020)."));
    }
}
