//! Mounts the existing intergate evaluator. AuthorityEffect: None.
//! packets.rs is not compiled: its DdcStep field names the missing omega_wdp crate.
//! ports.rs trait signatures name stage modules that pull the same missing crate.
//! Refusal is the existing symbol-game refusal.rs. CHALLENGE_KINDS is the same seven strings.

pub mod stage {
    #[path = "../../../../../omega_engine/anomalon_main/crates_rs/omega_woland/src/stage/exact.rs"]
    pub mod exact;
    #[path = "../../../../../omega_engine/anomalon_main/crates_rs/omega_symbol_game_runtime/src/refusal.rs"]
    pub mod ports;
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

#[path = "../../../../omega_engine/anomalon_main/crates_rs/omega_woland/src/evidence.rs"]
pub mod evidence;
#[path = "../../../../omega_engine/anomalon_main/crates_rs/omega_woland/src/evidence_parse.rs"]
pub mod evidence_parse;
#[path = "../../../../omega_engine/anomalon_main/crates_rs/omega_woland/src/model_json.rs"]
pub mod model_json;
#[path = "../../../../omega_engine/anomalon_main/crates_rs/omega_woland/src/intergates.rs"]
pub mod intergates;
