//! Compile slice of the existing EIS modules named by intergates_source_contract.rs.
//! The real lib.rs also mounts every other EIS module. Refusal matches that file.

#[path = "../../../../../../../src/omega_engine/epistemic_immune_system/admission.rs"]
pub mod admission;
#[path = "../../../../../../../src/omega_engine/epistemic_immune_system/authenticated.rs"]
pub mod authenticated;

#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Refusal {
    pub code: String,
    pub message: String,
}
impl Refusal {
    pub fn new(code: &str, message: impl Into<String>) -> Self {
        Self {
            code: code.into(),
            message: format!("{code}: {}", message.into()),
        }
    }
}
impl std::fmt::Display for Refusal {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(&self.message)
    }
}
impl std::error::Error for Refusal {}
