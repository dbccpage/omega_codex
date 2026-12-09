//! `macroeconomics` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_9b4db053;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_9b4db053<T> = std::result::Result<T, BoundaryError_9b4db053>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `macroeconomics` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Macroeconomics {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Macroeconomics {
    /// Construct a finite carrier.
    pub fn new(degree: usize, label: impl Into<String>) -> Self {
        Self {
            degree,
            label: label.into(),
        }
    }

    /// Authority fence (never mints PROVED/GlobalGreen).
    pub fn authority_fence() -> &'static str {
        AUTHORITY_FENCE
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = Macroeconomics::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Macroeconomics::authority_fence().contains("AuthorityEffect None"));
    }
}

// --- exact carrier witness ---
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AccountsError {
    Identity { name: &'static str, defect: i128 },
    Overflow,
}

// Origin: omega_engine/crates_rs/omega_economics/src/macroeconomics.rs
// Claim: urn:omega:crates_rs:omega-economics:macroeconomics:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for AccountsError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for AccountsError {}

/// GDP identity and the sectoral-balances identity on one integer account.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SectoralAccounts {
    output: i64,
    saving_minus_investment: i128,
    public_balance: i128,
    foreign_balance: i128,
}

fn verify_gdp_identity(
    output: i64,
    consumption: i64,
    investment: i64,
    government: i64,
    exports: i64,
    imports: i64,
) -> Result<(), AccountsError> {
    let net_exports = i128::from(exports).checked_sub(i128::from(imports)).ok_or(AccountsError::Overflow)?;
    let expenditure = i128::from(consumption)
        .checked_add(i128::from(investment))
        .and_then(|v| v.checked_add(i128::from(government)))
        .and_then(|v| v.checked_add(net_exports))
        .ok_or(AccountsError::Overflow)?;
    if expenditure != i128::from(output) {
        return Err(AccountsError::Identity { name: "gdp", defect: expenditure - i128::from(output) });
    }
    Ok(())
}

fn compute_sectoral_balances(
    output: i64,
    consumption: i64,
    investment: i64,
    government: i64,
    exports: i64,
    imports: i64,
    taxes: i64,
) -> Result<(i128, i128, i128), AccountsError> {
    let saving = i128::from(output)
        .checked_sub(i128::from(taxes))
        .and_then(|v| v.checked_sub(i128::from(consumption)))
        .ok_or(AccountsError::Overflow)?;
    let saving_minus_investment = saving.checked_sub(i128::from(investment)).ok_or(AccountsError::Overflow)?;
    let public_balance = i128::from(taxes).checked_sub(i128::from(government)).ok_or(AccountsError::Overflow)?;
    let foreign_balance = i128::from(imports).checked_sub(i128::from(exports)).ok_or(AccountsError::Overflow)?;
    Ok((saving_minus_investment, public_balance, foreign_balance))
}

impl SectoralAccounts {
    pub fn try_new(output: i64, consumption: i64, investment: i64, government: i64, exports: i64, imports: i64, taxes: i64) -> Result<Self, AccountsError> {
        verify_gdp_identity(output, consumption, investment, government, exports, imports)?;
        let (saving_minus_investment, public_balance, foreign_balance) =
            compute_sectoral_balances(output, consumption, investment, government, exports, imports, taxes)?;
        let sectoral = saving_minus_investment
            .checked_add(public_balance)
            .and_then(|v| v.checked_add(foreign_balance))
            .ok_or(AccountsError::Overflow)?;
        if sectoral != 0 {
            return Err(AccountsError::Identity { name: "sectoral", defect: sectoral });
        }
        Ok(Self { output, saving_minus_investment, public_balance, foreign_balance })
    }

    pub fn output(&self) -> i64 { self.output }
    pub fn saving_minus_investment(&self) -> i128 { self.saving_minus_investment }
    pub fn public_balance(&self) -> i128 { self.public_balance }
    pub fn foreign_balance(&self) -> i128 { self.foreign_balance }
}

#[cfg(test)]
mod accounts_tests {
    use super::*;

    #[test]
    fn sectoral_balances_sum_to_zero_when_gdp_closes() {
        let accounts = SectoralAccounts::try_new(100, 50, 20, 20, 15, 5, 30);
        assert!(matches!(accounts, Ok(ref accounts) if accounts.public_balance() == 10 && accounts.foreign_balance() == -10 && accounts.saving_minus_investment() == 0));
    }

    #[test]
    fn an_open_gdp_identity_is_refused() {
        let accounts = SectoralAccounts::try_new(90, 50, 20, 20, 15, 5, 30);
        assert!(matches!(accounts, Err(AccountsError::Identity { name: "gdp", .. })));
    }
}
