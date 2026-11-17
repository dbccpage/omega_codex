//! Multi-hop composition layer of the simplex-normal-forms port.
//!
//! Python source -> Rust module:
//! - multi_hop_composition.py -> [`ledger`] (`build_sealed_loss_ledger`),
//!   [`relational_hop`] (Hop 1 and row helpers), [`stream_hops`] (Hops 2 and 2b),
//!   [`transport_hops`] (Hops 3 and 4 and both pipelines), [`watermark`]
//!   (watermarked out-of-order streams)
//! - reconciliation_example.py -> [`ledger`] (`verify_loss_ledger_integrity`) and [`examples`]
//! - observer_freshness_example.py, paid_revenue_example.py,
//!   unverified_certificate_example.py -> [`examples`]
//!
//! The pipeline hops raise Python exceptions on malformed rows; those surface
//! as [`PyError`](crate::cochain::pyval::PyError) values. The Python
//! dataclass receipts are plain structs here; their tuple fields are `Vec`s.
//! AuthorityEffect: None; certification never implies authorization.

pub mod examples;
pub mod ledger;
mod pyhelp;
pub mod relational_hop;
pub mod stream_hops;
pub mod transport_hops;
pub mod watermark;

pub use examples::{evaluate_bqnf, evaluate_certificate, Authority, CertificateCheck};
pub use ledger::{
    build_sealed_loss_ledger, loss_ledger_digest, verify_loss_ledger_integrity, DomainError, DomainResult, LossLedger,
    Row, CODA_MUR_TRIGGER_ID,
};
pub use pyhelp::py_round;
pub use relational_hop::{
    check_instance_satisfies_fds, decode_composite_group_key, encode_composite_group_key,
    evaluate_stage1_relational_synthesis, project_and_rejoin, RelationalSynthesisStageReceipt,
};
pub use stream_hops::{
    apply_cdc_event_to_rows, compute_boundary_group_totals, evaluate_stage2_bqnf_stream,
    evaluate_stage2b_cochain_extrema_quantiles, BqnfStreamStageReceipt, CochainExtremaQuantileStageReceipt,
    CochainOptions, GroupExtrema, GroupState, GroupTotals, SalesCochainCdcSpec,
};
pub use transport_hops::{
    evaluate_stage3_coda_mur_chain, evaluate_stage4_observer_freshness_poset, run_extended_multi_hop_pipeline,
    run_multi_hop_pipeline, CodaMurHopSpec, CodaMurTransportStageReceipt, ExtendedMultiHopCompositionReceipt,
    MultiHopCompositionReceipt, ObserverPosetStageReceipt,
};
pub use watermark::{
    evaluate_watermarked_cdc_stream_with_observer_poset, snapshot_quantile_cochain, WatermarkSpec,
    WatermarkedStepReceipt, WatermarkedStreamReceipt,
};
