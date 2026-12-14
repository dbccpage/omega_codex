//! Mounts the existing intergate evaluator and the existing run projector.
//! AuthorityEffect: None.
//! packets.rs is not compiled: its DdcStep field names the missing omega_wdp crate.
//! ports.rs trait signatures name stage modules that pull the same missing crate.
//! Refusal is the existing symbol-game refusal.rs. CHALLENGE_KINDS is the same seven strings.
//! supplied_time is not the real module. The real module names authorization and
//! stage::emission, which name packets.rs. project_run_reports calls literal_block
//! only. The two stubs fail closed so an unused novella path cannot pass.

pub mod stage {
    #[path = "../../../../../omega_engine/anomalon_main/crates_rs/omega_woland/src/stage/exact.rs"]
    pub mod exact;
    #[path = "../../../../../omega_engine/anomalon_main/crates_rs/omega_symbol_game_runtime/src/refusal.rs"]
    pub mod ports;
    #[path = "../../../../../omega_engine/anomalon_main/crates_rs/omega_woland/src/stage/diagnostics.rs"]
    pub mod diagnostics;
    pub mod packets {
        pub const CHALLENGE_KINDS: [&str; 7] = [
            "COUNTERMODEL",
            "LOGIC",
            "OWNERSHIP",
            "PROVENANCE",
            "REPLAY",
            "SECURITY",
            "TEST",
        ];
    }
}

pub mod supplied_time {
    use crate::stage::ports::Refusal;

    #[derive(Debug, Clone, Copy)]
    pub struct AdmittedTime<'a> {
        text: &'a str,
    }

    impl<'a> AdmittedTime<'a> {
        pub fn text(self) -> &'a str {
            self.text
        }
    }

    pub fn admit(_supplied: &str) -> Result<(), Refusal> {
        Err(Refusal::new(
            "W017_SUPPLIED_TIME_NOT_MOUNTED",
            "novella time admission is not on the project_run_reports path",
        ))
    }

    pub fn stamp<'a>(_supplied: &'a str, _clock: &'a str) -> Result<AdmittedTime<'a>, Refusal> {
        Err(Refusal::new(
            "W017_SUPPLIED_TIME_NOT_MOUNTED",
            "novella time admission is not on the project_run_reports path",
        ))
    }
}

#[path = "../../../../omega_engine/anomalon_main/crates_rs/omega_woland/src/evidence.rs"]
pub mod evidence;
#[path = "../../../../omega_engine/anomalon_main/crates_rs/omega_woland/src/evidence_parse.rs"]
pub mod evidence_parse;
#[path = "../../../../omega_engine/anomalon_main/crates_rs/omega_woland/src/model_json.rs"]
pub mod model_json;
#[path = "../../../../omega_engine/anomalon_main/crates_rs/omega_woland/src/intergates.rs"]
pub mod intergates;
#[path = "../../../../omega_engine/anomalon_main/crates_rs/omega_woland/src/render_record.rs"]
pub mod render_record;
#[path = "../../../../omega_engine/anomalon_main/crates_rs/omega_woland/src/novella.rs"]
pub mod novella;
#[path = "../../../../omega_engine/anomalon_main/crates_rs/omega_woland/src/run_reporting.rs"]
pub mod run_reporting;
