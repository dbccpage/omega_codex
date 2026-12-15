
use crate::omega_engine::config::BezdomnyConfig;
use crate::omega_engine::omega_engine_immune::AntiMorphism;
use crate::omega_engine::omega_engine_trace::EpistemicTrace;
use std::fs;
use std::path::PathBuf;

pub struct NativeBezdomny {
    pub kernel_dir: PathBuf,
    pub config: BezdomnyConfig,
}

impl NativeBezdomny {
    pub fn new(kernel_dir: impl Into<PathBuf>, config: BezdomnyConfig) -> Self {
        Self {
            kernel_dir: kernel_dir.into(),
            config,
        }
    }

    pub fn mine_compost(&self) -> Vec<EpistemicTrace> {
        let compost_dir = self.kernel_dir.join(".compost");
        let mut traces = Vec::new();

        if !compost_dir.exists() {
            return traces;
        }

        for entry in fs::read_dir(compost_dir)
            .unwrap_or_else(|_| panic!("Failed to read .compost directory"))
        {
            let entry = entry.unwrap();
            let path = entry.path();
            if path.extension().and_then(|s| s.to_str()) == Some("json") {
                if let Ok(file_content) = fs::read_to_string(&path) {
                    if let Ok(trace) = serde_json::from_str::<EpistemicTrace>(&file_content) {
                        traces.push(trace);
                    }
                }
            }
        }
        traces
    }

    pub fn generate_antibodies(
        &self,
        traces: Vec<EpistemicTrace>,
        current_time: f64,
    ) -> Vec<AntiMorphism> {
        let mut antibodies = Vec::new();

        for trace in traces {
            for failure in trace.failure_patterns.iter() {
                let dimension = trace.geometry.entropy;
                let failure_manifold = vec![-dimension, trace.geometry.cost, 1.0];

                let failure_name = format!("{:?}", failure);
                let constraint_pattern = self.config.antibody_map.get(&failure_name).cloned();

                let mut antibody = AntiMorphism::from_adjunction_falsification(
                    format!("anti-{}-{}", trace.morphism_id, failure_name),
                    trace.problem_id.clone(),
                    failure_name,
                    failure_manifold,
                    None, // projection_matrix
                    current_time,
                );

                if let Some(pattern) = constraint_pattern {
                    antibody.forbid(&pattern);
                }

                antibodies.push(antibody);
            }
        }
        antibodies
    }

    pub fn store_antibodies(&self, antibodies: Vec<AntiMorphism>) {
        let ab_dir = self.kernel_dir.join(".intelligence").join(".antibodies");
        let _ = fs::create_dir_all(&ab_dir);

        for antibody in antibodies {
            let file_path = ab_dir.join(format!("{}.json", antibody.id));
            if let Ok(json) = serde_json::to_string_pretty(&antibody) {
                let _ = fs::write(file_path, json);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashMap;

    fn test_config() -> BezdomnyConfig {
        BezdomnyConfig {
            antibody_map: HashMap::new(),
            motif_score_threshold: 5.0,
            next_lambda_id_start: 421,
        }
    }

    fn create_test_dir(suffix: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!(
            "bezdomny_test_{}_{}_{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos(),
            suffix
        ));
        let _ = fs::create_dir_all(&dir);
        dir
    }

    fn cleanup_test_dir(dir: &PathBuf) {
        let _ = fs::remove_dir_all(dir);
    }

    #[test]
    fn test_mine_compost_no_directory() {
        let kernel_dir = create_test_dir("no_compost");
        let bezdomny = NativeBezdomny::new(&kernel_dir, test_config());

        let traces = bezdomny.mine_compost();

        assert!(
            traces.is_empty(),
            "Expected empty vec when .compost dir does not exist"
        );

        cleanup_test_dir(&kernel_dir);
    }

    #[test]
    fn test_mine_compost_empty_directory() {
        let kernel_dir = create_test_dir("empty_compost");
        let compost_dir = kernel_dir.join(".compost");
        fs::create_dir_all(&compost_dir).expect("Failed to create .compost dir");
        let bezdomny = NativeBezdomny::new(&kernel_dir, test_config());

        let traces = bezdomny.mine_compost();

        assert!(
            traces.is_empty(),
            "Expected empty vec when .compost dir is empty"
        );

        cleanup_test_dir(&kernel_dir);
    }

    #[test]
    fn test_mine_compost_invalid_json_skipped() {
        let kernel_dir = create_test_dir("invalid_json");
        let compost_dir = kernel_dir.join(".compost");
        fs::create_dir_all(&compost_dir).expect("Failed to create .compost dir");

        fs::write(compost_dir.join("bad1.json"), "not valid json{{{")
            .expect("Failed to write bad1.json");
        fs::write(compost_dir.join("bad2.json"), r#"{"wrong": "schema"}"#)
            .expect("Failed to write bad2.json");
        fs::write(compost_dir.join("readme.txt"), "This is not JSON")
            .expect("Failed to write readme.txt");

        let bezdomny = NativeBezdomny::new(&kernel_dir, test_config());

        let traces = bezdomny.mine_compost();

        assert!(
            traces.is_empty(),
            "Expected empty vec when all JSON files are invalid or wrong schema"
        );

        cleanup_test_dir(&kernel_dir);
    }

    #[test]
    fn test_generate_antibodies_empty_traces() {
        let kernel_dir = create_test_dir("gen_empty");
        let bezdomny = NativeBezdomny::new(&kernel_dir, test_config());

        let antibodies = bezdomny.generate_antibodies(vec![], 1000.0);

        assert!(
            antibodies.is_empty(),
            "Expected empty vec for empty input traces"
        );

        cleanup_test_dir(&kernel_dir);
    }

    #[test]
    fn test_store_antibodies_creates_files() {
        use crate::omega_engine::omega_engine_immune::EscapeStrategy;

        let kernel_dir = create_test_dir("store_ab");
        let bezdomny = NativeBezdomny::new(&kernel_dir, test_config());

        let antibody1 = AntiMorphism::new(
            "test-antibody-001".to_string(),
            "parent-morphism-1".to_string(),
            vec![], // empty trap signature
            "test-attractor".to_string(),
            EscapeStrategy::Silence,
            1000.0,
        );
        let antibody2 = AntiMorphism::new(
            "test-antibody-002".to_string(),
            "parent-morphism-2".to_string(),
            vec![],
            "another-attractor".to_string(),
            EscapeStrategy::Silence,
            1001.0,
        );

        bezdomny.store_antibodies(vec![antibody1, antibody2]);

        let ab_dir = kernel_dir.join(".intelligence").join(".antibodies");
        assert!(ab_dir.exists(), "Antibodies directory should exist");

        let file1 = ab_dir.join("test-antibody-001.json");
        let file2 = ab_dir.join("test-antibody-002.json");
        assert!(file1.exists(), "First antibody file should exist");
        assert!(file2.exists(), "Second antibody file should exist");

        let content1 = fs::read_to_string(&file1).expect("Failed to read antibody file");
        let parsed: Result<AntiMorphism, _> = serde_json::from_str(&content1);
        assert!(
            parsed.is_ok(),
            "Stored antibody should be valid JSON: {:?}",
            parsed.err()
        );
        assert_eq!(parsed.unwrap().id, "test-antibody-001");

        cleanup_test_dir(&kernel_dir);
    }
}
