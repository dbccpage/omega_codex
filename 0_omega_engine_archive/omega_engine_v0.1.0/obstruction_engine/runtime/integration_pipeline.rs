use crate::obstruction_engine::runtime::trace::{RunTrace, TraceStage};
use crate::obstruction_engine::runtime::trace_writer::write_trace;
use crate::obstruction_engine::types::trace_config::TraceConfig;
use std::path::PathBuf;

pub struct IntegrationPipeline {
    run_id: String,
    timestamp_utc: String,
    stages: Vec<TraceStage>,
    success: bool,
}

impl IntegrationPipeline {
    pub fn new() -> Self {
        Self {
            run_id: uuid::Uuid::new_v4().to_string(),
            timestamp_utc: std::time::SystemTime::UNIX_EPOCH
                .elapsed()
                .unwrap()
                .as_secs()
                .to_string(),
            stages: Vec::new(),
            success: true,
        }
    }

    pub fn execute_test<F, E>(&mut self, test_name: &str, test_fn: F)
    where
        F: FnOnce(&mut Vec<TraceStage>) -> Result<(), E>,
        E: std::fmt::Debug,
    {
        let mut local_stages = Vec::new();
        match test_fn(&mut local_stages) {
            Ok(_) => {
                for mut stage in local_stages {
                    stage.stage = format!("{}::{}", test_name, stage.stage);
                    self.stages.push(stage);
                }
            }
            Err(e) => {
                self.success = false;
                for mut stage in local_stages {
                    stage.stage = format!("{}::{}", test_name, stage.stage);
                    self.stages.push(stage);
                }
                eprintln!("Integration test '{}' failed: {:?}", test_name, e);
            }
        }
    }

    pub fn flush(&self) {
        let mut trace = RunTrace::new(
            self.run_id.clone(),
            self.timestamp_utc.clone(),
            "integration_pipeline".to_string(),
            "internal".to_string(),
            String::new(),
            0,
            "".to_string(),
        );
        trace.stages = self.stages.clone();
        trace.success = self.success;
        let config = TraceConfig::new(true, true, PathBuf::from("src/obstruction_engine")).unwrap();
        write_trace(&trace, &config).expect("failed to write trace");

        assert!(
            self.success,
            "One or more pipeline integration tests failed."
        );
    }
}
