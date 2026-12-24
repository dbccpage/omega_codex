//! Stage 10: terminal + disposition gate, Rust mirror of `gate.py`.
//! AuthorityEffect: None. Inputs are host-derived only; assertion-only
//! rejects are not an input and cannot move the result. Precedence:
//! effective obstruction > budget exhaustion > stall > host PASS >
//! diagnostic/inconclusive. Budget exhaustion is never VERIFIED.
//! Agreement with Python is fixture agreement, not proof of equivalence.

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HarnessVerdict { Pass, Fail, Inconclusive, None }

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Terminal { Verified, OpenObstruction, DiagnosticOnly, Stalled }

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Disposition { Accept, Reject }

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GateInput {
    pub harness_verdict: HarnessVerdict,
    pub effective_reject: bool,
    pub budget_exhausted: bool,
    pub stalled: bool,
    pub diagnostic: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GateOutput {
    pub terminal: Terminal,
    pub reason: &'static str,
    pub host_disposition: Disposition,
    pub authority_effect: Option<()>, // always None
}

pub fn gate(input: GateInput) -> GateOutput {
    let (terminal, reason) = if input.effective_reject {
        (Terminal::OpenObstruction, "effective_counter_witness")
    } else if input.budget_exhausted {
        (Terminal::Stalled, "budget_exhausted")
    } else if input.stalled {
        (Terminal::Stalled, "stall_rule")
    } else if input.harness_verdict == HarnessVerdict::Pass {
        (Terminal::Verified, "host_pass_no_effective_reject")
    } else {
        (Terminal::DiagnosticOnly, "diagnostic_or_inconclusive")
    };
    GateOutput {
        terminal,
        reason,
        host_disposition: if terminal == Terminal::Verified { Disposition::Accept } else { Disposition::Reject },
        authority_effect: None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn run(v: HarnessVerdict, eff: bool, budget: bool, stalled: bool, diag: bool) -> Terminal {
        gate(GateInput { harness_verdict: v, effective_reject: eff,
                         budget_exhausted: budget, stalled, diagnostic: diag }).terminal
    }
    #[test]
    fn shared_fixture_table_matches_python() {
        // Same cases as gate.FIXTURES in Python.
        assert_eq!(run(HarnessVerdict::Pass,false,false,false,false), Terminal::Verified);
        assert_eq!(run(HarnessVerdict::Pass,true,false,false,false), Terminal::OpenObstruction);
        assert_eq!(run(HarnessVerdict::Pass,false,true,false,false), Terminal::Stalled);
        assert_eq!(run(HarnessVerdict::Fail,true,false,false,false), Terminal::OpenObstruction);
        assert_eq!(run(HarnessVerdict::Fail,false,false,false,false), Terminal::DiagnosticOnly);
        assert_eq!(run(HarnessVerdict::Inconclusive,false,false,false,false), Terminal::DiagnosticOnly);
        assert_eq!(run(HarnessVerdict::None,false,false,true,false), Terminal::Stalled);
        assert_eq!(run(HarnessVerdict::Pass,true,true,true,true), Terminal::OpenObstruction);
        assert_eq!(run(HarnessVerdict::None,false,true,false,false), Terminal::Stalled);
    }
    #[test]
    fn assertion_only_reject_has_no_effect() {
        // There is no assertion input; a PASS with no effective witness verifies.
        let out = gate(GateInput { harness_verdict: HarnessVerdict::Pass,
            effective_reject: false, budget_exhausted: false, stalled: false, diagnostic: false });
        assert_eq!(out.terminal, Terminal::Verified);
        assert_eq!(out.host_disposition, Disposition::Accept);
        assert_eq!(out.authority_effect, None);
    }
    #[test]
    fn budget_exhausted_never_verified() {
        assert_ne!(run(HarnessVerdict::Pass,false,true,false,false), Terminal::Verified);
    }
    #[test]
    fn witness_effective_obstruction_beats_pass() {
        assert_eq!(run(HarnessVerdict::Pass,true,false,false,false), Terminal::OpenObstruction);
    }
}
