pub mod actor_model_topos;
pub mod cap_obstruction;
pub mod counterexample;
pub mod crdt_semilattice;
pub mod csp_bicategory;
pub mod dining_philosophers;
pub mod flp_impossibility;
pub mod linearizability;
pub mod monoidal_cas;
pub mod nakamoto_colimit;
pub mod pbft_adversarial;
pub mod pos_weighted_sheaf;
pub mod raft_sheaf;
pub mod ru_linguistic;
pub mod transactional_memory;
pub mod two_phase_commit;
pub mod vector_clocks;

pub use ru_linguistic::{
    test_40_find_counterexample, test_40_full_report, LinguisticClaim, LinguisticCounterexample,
    RuGender, RussianNounCorpus,
};
