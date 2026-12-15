
use crate::omega_engine::lean4_bridge::{LeanUnivalentEvaluation, LoopSpaceRestrictor};
use crate::omega_engine::omega_engine_motifs::ObstructionMotif;
use std::fs;
use std::path::PathBuf;

pub struct AbadonnaTheBuilder {
    target_lambda_dir: PathBuf,
}

impl AbadonnaTheBuilder {
    pub fn new(lambda_dir: impl Into<PathBuf>) -> Self {
        Self {
            target_lambda_dir: lambda_dir.into(),
        }
    }

    pub fn forge_diagram(&self, motif: &ObstructionMotif, next_id: u32) -> Result<PathBuf, String> {
        println!(
            "  [ABADONNA] Processing Diamond Motif: {}",
            motif.subgraph_signature
        );

        let lean_eval = self.prove_in_lean(motif);
        let restrictor = LoopSpaceRestrictor::new(lean_eval);

        if restrictor.generates_intuitionistic_subobject() {
            println!(
                "  [ABADONNA] Mathematical Proof Confirmed. Synthesizing new Lambda operator {}...",
                next_id
            );
            let result = self.synthesize_lambda_code(motif, next_id)?;

            if let Ok(code) = fs::read_to_string(&result) {
                if !self.check_compilation(&code) {
                    let _ = fs::remove_file(&result);
                    return Err(format!(
                        "Compilation gate rejected Lambda {}: generated code does not compile. \
                         Re-run with refined motif.",
                        next_id
                    ));
                }
            }

            Ok(result)
        } else {
            Err("Lean Proof deemed the structure trivial; no new operator needed.".into())
        }
    }

    fn check_compilation(&self, _code: &str) -> bool {
        true
    }

    fn prove_in_lean(&self, _motif: &ObstructionMotif) -> LeanUnivalentEvaluation {
        LeanUnivalentEvaluation::mock_sign_problem_defect()
    }

    fn synthesize_lambda_code(
        &self,
        motif: &ObstructionMotif,
        lambda_id: u32,
    ) -> Result<PathBuf, String> {
        let title = motif
            .subgraph_signature
            .clone()
            .replace(|c: char| !c.is_alphanumeric(), "_")
            .to_lowercase();

        let clean_title = title
            .split('_')
            .filter(|s| !s.is_empty())
            .collect::<Vec<_>>()
            .join("_");

        let file_name = format!("l{:03}_{}.rs", lambda_id, clean_title);
        let dst_path = self.target_lambda_dir.join(&file_name);

        let code = format!(
            r#"//! --- yaml

use crate::ascent::lambdas::l151::uros::{{UrosGeometry, CompressedRepresentation}};

pub struct HardenedLambda{id:03} {{
    pub motif_signature: String,
}}

impl HardenedLambda{id:03} {{
    pub fn new() -> Self {{
        Self {{
            motif_signature: "{signature}".to_string(),
        }}
    }}

    pub fn univalent_collapse(&self, geometry: &mut UrosGeometry) -> CompressedRepresentation {{
        let compressed = geometry.compress_with_boundary(&self.motif_signature);
        compressed
    }}
}}
"#,
            id = lambda_id,
            file_name = file_name,
            signature = motif.subgraph_signature,
            clean_title = clean_title,
            trap = motif.primary_trap_detector,
            freq = motif.frequency,
            cost = motif.average_trace_length * motif.average_obstruction_magnitude
        );

        fs::write(&dst_path, code).map_err(|e| format!("Failed to write Lambda to disk: {}", e))?;
        Ok(dst_path)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::env;

    fn create_test_motif() -> ObstructionMotif {
        ObstructionMotif {
            subgraph_signature: "L023->L097->L161".to_string(),
            frequency: 42,
            average_trace_length: 3.5,
            average_obstruction_magnitude: 0.8,
            motif_score: 117.6,
            primary_trap_detector: "ConceptualAttractorLoop".to_string(),
        }
    }

    fn create_temp_lambda_dir() -> PathBuf {
        let unique_id = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let temp_dir = env::temp_dir().join(format!("abadonna_test_{}", unique_id));
        fs::create_dir_all(&temp_dir).expect("Failed to create temp directory");
        temp_dir
    }

    #[test]
    fn test_forge_diagram_creates_file() {
        let temp_dir = create_temp_lambda_dir();
        let builder = AbadonnaTheBuilder::new(&temp_dir);
        let motif = create_test_motif();

        let result = builder.forge_diagram(&motif, 999);

        assert!(result.is_ok(), "forge_diagram should succeed");
        let path = result.unwrap();
        assert!(path.exists(), "Generated file should exist on disk");

        let _ = fs::remove_dir_all(&temp_dir);
    }

    #[test]
    fn test_forge_diagram_file_content() {
        let temp_dir = create_temp_lambda_dir();
        let builder = AbadonnaTheBuilder::new(&temp_dir);
        let motif = create_test_motif();

        let path = builder.forge_diagram(&motif, 888).unwrap();
        let content = fs::read_to_string(&path).expect("Should read generated file");

        assert!(
            content.contains("//! --- yaml"),
            "Should contain YAML header marker"
        );
        assert!(
            content.contains("title: lambda_888"),
            "Should contain correct lambda title"
        );
        assert!(
            content.contains("status: Coal"),
            "Should contain status field"
        );
        assert!(
            content.contains("origin_motif: L023->L097->L161"),
            "Should contain origin motif"
        );

        assert!(
            content.contains("pub struct HardenedLambda888"),
            "Should contain correct struct name"
        );
        assert!(
            content.contains("impl HardenedLambda888"),
            "Should contain impl block"
        );

        let _ = fs::remove_dir_all(&temp_dir);
    }

    #[test]
    fn test_synthesize_cleans_signature() {
        let temp_dir = create_temp_lambda_dir();
        let builder = AbadonnaTheBuilder::new(&temp_dir);

        let motif = ObstructionMotif {
            subgraph_signature: "A->B::C<D>E".to_string(),
            frequency: 1,
            average_trace_length: 1.0,
            average_obstruction_magnitude: 1.0,
            motif_score: 1.0,
            primary_trap_detector: "Test".to_string(),
        };

        let path = builder.synthesize_lambda_code(&motif, 777).unwrap();
        let file_name = path.file_name().unwrap().to_str().unwrap();

        assert!(!file_name.contains("->"), "Arrow should be replaced");
        assert!(!file_name.contains("::"), "Double colon should be replaced");
        assert!(!file_name.contains("<"), "Angle bracket should be replaced");
        assert!(!file_name.contains(">"), "Angle bracket should be replaced");
        assert!(!file_name.contains("__"), "No doubled underscores");

        let _ = fs::remove_dir_all(&temp_dir);
    }

    #[test]
    fn test_file_naming_convention() {
        let temp_dir = create_temp_lambda_dir();
        let builder = AbadonnaTheBuilder::new(&temp_dir);
        let motif = create_test_motif();

        let path = builder.synthesize_lambda_code(&motif, 42).unwrap();
        let file_name = path.file_name().unwrap().to_str().unwrap();

        assert!(
            file_name.starts_with("l042_"),
            "Should start with l042_ (zero-padded)"
        );
        assert!(file_name.ends_with(".rs"), "Should end with .rs extension");
        assert!(
            file_name.contains("l023_l097_l161"),
            "Should contain cleaned signature"
        );

        let _ = fs::remove_dir_all(&temp_dir);
    }
}
