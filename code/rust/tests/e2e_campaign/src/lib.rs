//! Isolated standalone workspace crate for Tier 3 cross-layer E2E verification.
//!
//! AuthorityEffect: None.

pub const E2E_CAMPAIGN_SCHEMA: &str = "omega-codex-rust-e2e-campaign/v1";

/// Pure witness check ensuring non-empty layer coverage descriptors.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CampaignEnvelopeError {
    EmptyLayerName,
    ZeroCheckCount,
}

pub fn validate_layer_descriptor(layer: &str, check_count: usize) -> Result<(), CampaignEnvelopeError> {
    if layer.trim().is_empty() {
        return Err(CampaignEnvelopeError::EmptyLayerName);
    }
    if check_count == 0 {
        return Err(CampaignEnvelopeError::ZeroCheckCount);
    }
    Ok(())
}
