//! Prime-triad packet router with six halting rules, and relative-status routing.
//!
//! Port of `code/python/src/wdp/standalone_calculi/prime_triad_router.py`.
//! Reconstructed from the Python; no legacy Rust ancestor was found.
//!
//! What the router checks, in order: the packet's authority field is `"None"`
//! (rule 5), the packet is not marked unpaid (rule 6), and then for each edge
//! `(u, v)` of the path: consecutive edges share an endpoint, the fuel count
//! stays within `max_fuel` (rule 2), `u != v`, `u` was not an earlier source,
//! and on the final edge `v` was not an earlier source (rule 3), the running
//! curvature sum stays within `max_curvature` (rule 1), and the running
//! discarded dimension stays within `max_loss` (rule 4). "Curvature" and
//! "loss" here are the packet's declared per-edge constants added once per
//! edge; nothing geometric is computed.
//!
//! Differences from the Python:
//! - Packet and budget fields are typed (`BigInt`, `BigRational`), so the
//!   Python runtime float/bool firewall is replaced by the types, and a
//!   malformed edge (not a 2-tuple) cannot be constructed.
//! - The Python built a partial halted receipt on every halt and then dropped
//!   it. Here it is returned inside [`RouterRefusal::halted`].
//! - The ledger field Python called `entropy_shed` is only the discarded
//!   dimension count as a rational; it is named [`LossLedger::discarded_dim_rational`]
//!   here and no entropy is computed.

use super::outcome::{RefusalCode, Refused};
use super::pyjson::{dumps_sorted, Json};
use super::sha256::sha256_hex;
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::Zero;

/// Terminal control states of a routing run.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TerminalControlState {
    Completed,
    HaltedCurvature,
    HaltedFuel,
    HaltedLoop,
    HaltedLoss,
    RefusedAuthority,
    HaltedUnpaid,
}

/// Running ledger of per-edge loss counters.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LossLedger {
    /// Sum of `step_loss_dim` over the routed edges.
    pub discarded_dim: BigInt,
    /// Number of routed edges (each adds one).
    pub unobserved_distinctions: BigInt,
    /// `discarded_dim` as a rational (Python field `entropy_shed`).
    pub discarded_dim_rational: BigRational,
    pub total_curvature: BigRational,
}

impl LossLedger {
    fn new(discarded_dim: &BigInt, unobserved: &BigInt, total_curvature: &BigRational) -> Self {
        LossLedger {
            discarded_dim: discarded_dim.clone(),
            unobserved_distinctions: unobserved.clone(),
            discarded_dim_rational: BigRational::from_integer(discarded_dim.clone()),
            total_curvature: total_curvature.clone(),
        }
    }

    fn zero() -> Self {
        LossLedger::new(&BigInt::zero(), &BigInt::zero(), &BigRational::zero())
    }
}

/// Routing receipt. `receipt_digest` is non-empty only on completion.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PrimeTriadReceipt {
    pub path: Vec<(String, String)>,
    pub final_state: TerminalControlState,
    pub loss_ledger: LossLedger,
    pub fuel_used: BigInt,
    pub total_curvature: BigRational,
    /// SHA-256 of `json.dumps({"path", "fuel_used", "total_curvature", "discarded_dim"}, sort_keys=True)`.
    pub receipt_digest: String,
}

/// Packet fields. `None` takes the Python default.
#[derive(Debug, Clone, Default)]
pub struct Packet {
    /// Default `"None"`; any other value is refused.
    pub authority_effect: Option<String>,
    pub unpaid_interface: bool,
    /// Default `1/10`.
    pub step_curvature: Option<BigRational>,
    /// Default `1`.
    pub step_loss_dim: Option<BigInt>,
}

/// Budget fields. `None` takes the Python default.
#[derive(Debug, Clone, Default)]
pub struct Budgets {
    /// Default `100`.
    pub max_fuel: Option<BigInt>,
    /// Default `10`.
    pub max_curvature: Option<BigRational>,
    /// Default `50`.
    pub max_loss: Option<BigInt>,
}

/// A refusal plus the halted receipt, when the run halted on a rule.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RouterRefusal {
    pub refused: Refused,
    pub halted: Option<PrimeTriadReceipt>,
}

impl RouterRefusal {
    pub fn code(&self) -> RefusalCode {
        self.refused.code
    }
    pub fn message(&self) -> &str {
        &self.refused.message
    }
}

/// Stateless router (Python class `PrimeTriadRouter`).
#[derive(Debug, Clone, Copy, Default)]
pub struct PrimeTriadRouter;

impl PrimeTriadRouter {
    pub fn new() -> Self {
        PrimeTriadRouter
    }

    pub fn route_packet(
        &self,
        packet: &Packet,
        path: &[(&str, &str)],
        budgets: &Budgets,
    ) -> Result<PrimeTriadReceipt, RouterRefusal> {
        route_packet(packet, path, budgets)
    }
}

fn owned(path: &[(&str, &str)]) -> Vec<(String, String)> {
    path.iter().map(|(u, v)| (u.to_string(), v.to_string())).collect()
}

/// Route a packet along `path` under `budgets`; see the module docs for the checks.
pub fn route_packet(
    packet: &Packet,
    path: &[(&str, &str)],
    budgets: &Budgets,
) -> Result<PrimeTriadReceipt, RouterRefusal> {
    let halt = |state: TerminalControlState,
                prefix: &[(&str, &str)],
                ledger: LossLedger,
                fuel: BigInt,
                curv: BigRational,
                code: RefusalCode,
                message: String| RouterRefusal {
        refused: Refused::new(code, message),
        halted: Some(PrimeTriadReceipt {
            path: owned(prefix),
            final_state: state,
            loss_ledger: ledger,
            fuel_used: fuel,
            total_curvature: curv,
            receipt_digest: String::new(),
        }),
    };

    // Rule 5: authority field must be "None".
    if let Some(auth) = &packet.authority_effect {
        if auth != "None" {
            return Err(halt(
                TerminalControlState::RefusedAuthority,
                path,
                LossLedger::zero(),
                BigInt::zero(),
                BigRational::zero(),
                RefusalCode::ScopeViolation,
                "Authority laundering rejected: AuthorityEffect must be None".into(),
            ));
        }
    }
    // Rule 6: unpaid interface.
    if packet.unpaid_interface {
        return Err(halt(
            TerminalControlState::HaltedUnpaid,
            path,
            LossLedger::zero(),
            BigInt::zero(),
            BigRational::zero(),
            RefusalCode::CertificateMismatch,
            "Unpaid interface: missing receipt / certificate".into(),
        ));
    }

    let max_fuel = budgets.max_fuel.clone().unwrap_or_else(|| BigInt::from(100));
    let max_curvature = budgets
        .max_curvature
        .clone()
        .unwrap_or_else(|| BigRational::from_integer(BigInt::from(10)));
    let max_loss = budgets.max_loss.clone().unwrap_or_else(|| BigInt::from(50));
    let step_curv = packet
        .step_curvature
        .clone()
        .unwrap_or_else(|| BigRational::new(BigInt::from(1), BigInt::from(10)));
    let step_dim = packet.step_loss_dim.clone().unwrap_or_else(|| BigInt::from(1));

    let mut visited: Vec<&str> = Vec::new();
    let mut fuel_used = BigInt::zero();
    let mut total_curv = BigRational::zero();
    let mut discarded = BigInt::zero();
    let mut unobserved = BigInt::zero();

    for (idx, &(u, v)) in path.iter().enumerate() {
        if idx > 0 {
            let prev_v = path[idx - 1].1;
            if u != prev_v {
                return Err(RouterRefusal {
                    refused: Refused::new(
                        RefusalCode::InvalidInput,
                        format!("Disconnected path transition from '{prev_v}' to '{u}'"),
                    ),
                    halted: None,
                });
            }
        }

        fuel_used += 1;
        let ledger = |d: &BigInt, o: &BigInt, c: &BigRational| LossLedger::new(d, o, c);

        // Rule 2: fuel.
        if fuel_used > max_fuel {
            return Err(halt(
                TerminalControlState::HaltedFuel,
                &path[..idx],
                ledger(&discarded, &unobserved, &total_curv),
                fuel_used.clone(),
                total_curv.clone(),
                RefusalCode::BudgetExhausted,
                format!("Energy / fuel budget exhausted ({fuel_used} > {max_fuel})"),
            ));
        }

        // Rule 3: loops (self-loop, repeated source, final edge returning to a source).
        let loop_node = if u == v || visited.contains(&u) {
            Some(u)
        } else if idx == path.len() - 1 && visited.contains(&v) {
            Some(v)
        } else {
            None
        };
        if let Some(node) = loop_node {
            return Err(halt(
                TerminalControlState::HaltedLoop,
                &path[..idx],
                ledger(&discarded, &unobserved, &total_curv),
                fuel_used.clone(),
                total_curv.clone(),
                RefusalCode::NotRetained,
                format!("Loop trap detected at node '{node}'"),
            ));
        }
        visited.push(u);

        // Rule 1: curvature.
        total_curv += &step_curv;
        if total_curv > max_curvature {
            return Err(halt(
                TerminalControlState::HaltedCurvature,
                &path[..idx],
                ledger(&discarded, &unobserved, &total_curv),
                fuel_used.clone(),
                total_curv.clone(),
                RefusalCode::BudgetExhausted,
                format!("Curvature budget depleted ({total_curv} > {max_curvature})"),
            ));
        }

        // Rule 4: loss ledger.
        discarded += &step_dim;
        unobserved += 1;
        if discarded > max_loss {
            return Err(halt(
                TerminalControlState::HaltedLoss,
                &path[..idx],
                ledger(&discarded, &unobserved, &total_curv),
                fuel_used.clone(),
                total_curv.clone(),
                RefusalCode::BudgetExhausted,
                format!("Loss ledger overflow ({discarded} > {max_loss})"),
            ));
        }
    }

    let payload = Json::object([
        (
            "path",
            Json::Array(
                path.iter()
                    .map(|(u, v)| Json::Array(vec![Json::str(*u), Json::str(*v)]))
                    .collect(),
            ),
        ),
        ("fuel_used", Json::Int(fuel_used.clone())),
        ("total_curvature", Json::str(total_curv.to_string())),
        ("discarded_dim", Json::Int(discarded.clone())),
    ]);
    let text = dumps_sorted(&payload).expect("payload has no non-integer numbers");
    Ok(PrimeTriadReceipt {
        path: owned(path),
        final_state: TerminalControlState::Completed,
        loss_ledger: LossLedger::new(&discarded, &unobserved, &total_curv),
        fuel_used,
        total_curvature: total_curv,
        receipt_digest: sha256_hex(text.as_bytes()),
    })
}

/// Relative-status outcomes (`WitnessedDifference.Routing`, TFQ-0698).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RelativeStatus {
    Supported,
    Refuted,
    OutsideProfile,
    Undetermined,
}

/// `outsideProfile` when not in profile; otherwise refuted, supported, or undetermined in that priority.
pub fn route_relative_status(in_profile: bool, contradicted: bool, supported: bool) -> RelativeStatus {
    if !in_profile {
        RelativeStatus::OutsideProfile
    } else if contradicted {
        RelativeStatus::Refuted
    } else if supported {
        RelativeStatus::Supported
    } else {
        RelativeStatus::Undetermined
    }
}

/// Result of [`verify_relative_status_routing`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RelativeStatusReport {
    pub outside_profile_ne_refuted: bool,
    pub outside_ok: bool,
    pub refuted_requires_profile: bool,
}

/// Exhaustive check over all 8 inputs of [`route_relative_status`]: every
/// out-of-profile input routes to `OutsideProfile`, and `Refuted` occurs only in profile.
pub fn verify_relative_status_routing() -> Result<RelativeStatusReport, Refused> {
    let bools = [false, true];
    let outside_ok = bools.iter().all(|&c| {
        bools
            .iter()
            .all(|&s| route_relative_status(false, c, s) == RelativeStatus::OutsideProfile)
    });
    let mut refuted_requires_profile = true;
    for &p in &bools {
        for &c in &bools {
            for &s in &bools {
                if route_relative_status(p, c, s) == RelativeStatus::Refuted && !p {
                    refuted_requires_profile = false;
                }
            }
        }
    }
    if !outside_ok || !refuted_requires_profile {
        return Err(Refused::new(
            RefusalCode::CertificateMismatch,
            "RelativeStatus routing law violated",
        ));
    }
    Ok(RelativeStatusReport {
        outside_profile_ne_refuted: RelativeStatus::OutsideProfile != RelativeStatus::Refuted,
        outside_ok,
        refuted_requires_profile,
    })
}
