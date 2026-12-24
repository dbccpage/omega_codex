//! # AutoP Distiller
//! Extracts mathematically rigorous solutions from PROMOTED compost traces
//! and permanently crystallizes them as new Hardened Lambdas inside the
//! Omega Engine's physical substrate (`ascent/lambdas/`).
//!
//! This is the final step in Autopoietic Loop: taking the high-D latent
//! manifold solution that passed the l^1 obstruction and fusing it into
//! the exact, rigid categorical knowledge tree of the system.

use anyhow::{Context, Result};
use serde_json::Value;
use std::fs;
use std::path::Path;

pub struct AutopDistiller {
    lambda_dir: String,
}

impl AutopDistiller {
    pub fn new(lambda_dir: &str) -> Self {
        Self {
            lambda_dir: lambda_dir.to_string(),
        }
    }

    /// Scans the .compost directory for PROMOTED traces and attempts to distill
    /// them into native Rust `lambda_` math solvers.
    pub fn crystallize_promoted_traces(&self, compost_dir: &str) -> Result<usize> {
        let mut extracted_count = 0;
        let paths = fs::read_dir(compost_dir).context(format!(
            "Failed to read compost directory at {}",
            compost_dir
        ))?;

        for entry in paths {
            let entry = entry?;
            let path = entry.path();

            if path.is_file() && path.extension().and_then(|s| s.to_str()) == Some("json") {
                if let Ok(content) = fs::read_to_string(&path) {
                    if let Ok(json) = serde_json::from_str::<Value>(&content) {
                        // Check if the trace was formally PROMOTED by the SBE routing bounds
                        let verdict = json["verdict"]["verdict"].as_str().unwrap_or("");
                        if verdict == "PROMOTED" {
                            let raw_code = json["monkey_best"].as_str().unwrap_or("");
                            let run_id = json["run_id"].as_str().unwrap_or("unknown");
                            let logic = json["perception"]["prompt_class"]
                                .as_str()
                                .unwrap_or("Unknown Logic");

                            // Distill out the raw exact markdown code blocks (```rust) from the latent response
                            if let Some(rust_block) = self.extract_code_block(raw_code, "rust") {
                                if self
                                    .stamp_hardened_lambda(run_id, logic, rust_block)
                                    .is_ok()
                                {
                                    extracted_count += 1;
                                    println!("[DISTILLER] Successfully crystallized PROMOTED trace {} into Hardened Lambda.", run_id);

                                    // Archive distilled compost to prevent double-stamping
                                    let archive_dir = Path::new(compost_dir).join("distilled");
                                    let _ = fs::create_dir_all(&archive_dir);
                                    let archive_path = archive_dir.join(path.file_name().unwrap());
                                    let _ = fs::rename(&path, &archive_path);
                                }
                            }
                        }
                    }
                }
            }
        }

        Ok(extracted_count)
    }

    /// Naively extracts the first Rust code block fences from an LLM response.
    fn extract_code_block<'a>(&self, text: &'a str, language: &str) -> Option<&'a str> {
        let start_marker = format!("```{}\n", language);
        if let Some(start_idx) = text.find(&start_marker) {
            let content_start = start_idx + start_marker.len();
            if let Some(end_idx) = text[content_start..].find("```") {
                return Some(text[content_start..content_start + end_idx].trim());
            }
        }
        None
    }

    /// Physically writes the exact categorical solver into the `ascent/lambdas` registry.
    fn stamp_hardened_lambda(&self, run_id: &str, logic_class: &str, code: &str) -> Result<()> {
        let l_index = 45; // TODO: Auto-increment sequence logic
        let lambda_name = format!(
            "lambda_{:03}_dynamic_{}",
            l_index,
            run_id.replace("autop_", "")
        );

        let path = Path::new(&self.lambda_dir)
            .join(&lambda_name)
            .with_extension("rs");

        let header = format!(
            "//! --- yaml\n\
             //! title: {}\n\
             //! status: Hardened\n\
             //! logic_system: {}\n\
             //! source: Autopoietic Extraction (Run ID: {})\n\
             //! ---\n\
             //! \n\
             //! This module was formally derived by the Omega Engine after bounded l^1 topological alignment.\n\n",
            lambda_name, logic_class, run_id
        );

        fs::write(&path, format!("{}{}", header, code))
            .context(format!("Failed to write Hardened Lambda to {:?}", path))?;

        Ok(())
    }
}
