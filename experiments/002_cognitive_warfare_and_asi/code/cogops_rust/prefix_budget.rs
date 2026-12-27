#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct BudgetStep {
    pub remaining: usize,
    pub charge: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct BudgetViolation {
    /// Zero-based index of the transition.
    pub step: usize,
    pub before: usize,
    pub after: BudgetStep,
}

/// Replay a finite trace of declared charges and remaining budgets.
/// On success, return the cumulative charge. Every prefix satisfies
/// cumulative charge + remaining budget <= initial budget.
pub fn check_prefix_budget(
    initial_budget: usize,
    steps: impl IntoIterator<Item = BudgetStep>,
) -> Result<usize, BudgetViolation> {
    let mut spent = 0;
    let mut before = initial_budget;
    for (step, after) in steps.into_iter().enumerate() {
        if after.remaining > before || after.charge > before - after.remaining {
            return Err(BudgetViolation {
                step,
                before,
                after,
            });
        }
        // The charge is bounded by this step's drop. The drops telescope.
        spent += after.charge;
        before = after.remaining;
    }
    Ok(spent)
}
