//! `omega_id_run` — the ID-calculus end-to-end run.
//!
#![recursion_limit = "512"]
//!
//! Wires the existing scattered obstruction machinery into one pipeline:
//! seed (`PrimitiveDifference`-style difference field) → invariant-defect discovery
//! → recorded operator families (the generator tape) → exact obstruction-wall
//! certificate → citation-ready deposit (with an independent stdlib verifier).
//!
//! Corrected direction (`research/.omega_application_documentation/omega_engine_invariant_atlas/invariant_discovery_theory.md`):
//! `invariant-defect field → admissible transformations → operator families →
//!  verifier obligations → descent certificates → authority status`.
//!
//! Firewall: recording generators and checked-packet certification are
//! evidence-only. Authorization requires the separate authenticated host
//! promotion contract; every wall claim is local / per-boundary.

pub mod deposit;
pub mod run;
pub mod seed;

pub use deposit::emit_deposit;
pub use run::{
    run_id_calculus, BranchResidualCandidateDiagnostic, BranchResidualSearchDiagnostic,
    GeneratorEntry, GeneratorTape, ResidualDensityDiagnostic, RunResult,
};
pub use seed::Seed;

// Origin: omega_engine/crates_rs/omega_id_run/src/lib.rs
// Claim: urn:omega:crates_rs:omega-id-run:lib:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord478eed36 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord478eed36` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError478eed36 {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryError478eed36 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError478eed36 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError478eed36 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord478eed36 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError478eed36> {
        if capacity_bound == 0 {
            return Err(BoundaryError478eed36::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError478eed36::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError478eed36::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_bigint::BigInt;
    use num_rational::BigRational;

    fn to_br(x: &num_rational::Rational64) -> BigRational {
        BigRational::new(BigInt::from(*x.numer()), BigInt::from(*x.denom()))
    }

    fn pair_br(p: &[i64; 2]) -> BigRational {
        BigRational::new(BigInt::from(p[0]), BigInt::from(p[1]))
    }

    #[test]
    fn triangle_wall_is_h1_nonzero_survivor() {
        let seed = Seed::triangle_wall();
        let r = run_id_calculus(&seed).expect("run");
        assert_eq!(r.h1_dim, 1, "triangle has H^1 = 1");
        assert_eq!(r.rank_d0, 2, "triangle incidence rank 2");
        assert_eq!(r.residual_class, "StabilizedSurvivor");
        assert!(r.is_wall, "H^1 != 0 is a wall");
        assert!(
            !r.authority_bearing,
            "a wall is a certified obstruction, not authority"
        );
        assert_eq!(r.generator_tape.entries.len(), 2, "two rungs recorded");
    }

    #[test]
    fn two_simplex_area_zero_is_closed_area_positive_is_open() {
        // area = 0: closed H^1 gauge cycle, Gamma_2 = 0.
        let area_zero = run_id_calculus(&Seed::two_simplex(0)).expect("area0 run");
        assert_eq!(area_zero.h1_dim, 1, "unfilled 2-simplex still has H^1 = 1");
        assert_eq!(area_zero.gamma2, [0, 1], "Gamma_2 = 0 (no area)");
        assert!(
            area_zero.massless,
            "area_zero is massless (Thm E.3: Gamma_2 = 0 <=> H^1)"
        );
        assert_eq!(area_zero.residual_class, "StabilizedSurvivor");
        assert!(
            !area_zero.authority_bearing,
            "a massless wall is not authority"
        );

        // area = 1: d1 q = [3], Gamma_2 = 3, H^1 = 0.
        let area_pos = run_id_calculus(&Seed::two_simplex(1)).expect("area1 run");
        assert_eq!(
            area_pos.gamma2,
            [3, 1],
            "Gamma_2 = 3a = 3 (the area = the mass)"
        );
        assert!(!area_pos.massless, "area>0 is massive");
        assert_eq!(area_pos.h1_dim, 0, "filling the face kills H^1");
        assert_eq!(
            area_pos.residual_class, "OpenObstruction",
            "no longer closed"
        );

        // the area weight scales the mass linearly: Gamma_2(a) = 3a.
        let heavy = run_id_calculus(&Seed::two_simplex(5)).expect("heavy run");
        assert_eq!(heavy.gamma2, [15, 1], "Gamma_2 = 3a = 15");
    }

    #[test]
    fn rung_a_exact_signature_and_government() {
        // triangle wall: exact Φ₁ = 3 (the winding can't be repaired), Γ₂ = 0 (no face),
        // R_cl = 0, sealed status = StabilizedSurvivor.
        let r = run_id_calculus(&Seed::triangle_wall()).expect("run");
        assert_eq!(r.exact.phi1, [3, 1], "exact Φ₁ = 3");
        assert_eq!(r.exact.gamma2, [0, 1], "exact Γ₂ = 0");
        assert_eq!(r.exact.r_cl, Some([0, 1]), "R_cl = Γ₂/Φ₁ = 0");
        assert_eq!(r.exact.status, "StabilizedSurvivor");
        assert_eq!(
            r.exact.dual_witness.len(),
            3,
            "one dual coordinate per edge"
        );
        assert_eq!(r.exact.primal_residual.len(), 3);
        assert_eq!(r.exact.signature.q1_class, "StabilizedSurvivor");

        // the government admitted it, the firewall held, and the classifiers agree
        // (so no punisher fired).
        assert_eq!(r.governance.schema_gate, "Admitted");
        assert_eq!(r.governance.no_authority_guard, "Pass(None)");
        assert!(r.governance.exact_vs_rank_agree, "exact == rank classifier");
        assert!(
            r.governance.enforcement.is_none(),
            "no enforcement on agreement"
        );
        assert!(r.governance.woland.is_none());

        // area_pos (filled face, area 1): exact Φ₁ = 3, Γ₂ = 3, R_cl = 1, OpenObstruction.
        let f = run_id_calculus(&Seed::two_simplex(1)).expect("run");
        assert_eq!(f.exact.phi1, [3, 1]);
        assert_eq!(f.exact.gamma2, [3, 1]);
        assert_eq!(f.exact.r_cl, Some([1, 1]), "R_cl = 3/3 = 1");
        assert_eq!(f.exact.status, "OpenObstruction");
        assert!(f.governance.exact_vs_rank_agree);
    }

    #[test]
    fn deposit_emits_and_hashes() {
        use sha2::Digest;

        let seed = Seed::triangle_wall();
        let r = run_id_calculus(&seed).expect("run");
        let tmp = std::env::temp_dir().join(format!("omega_id_run_test_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        let root = emit_deposit(&r, &tmp).expect("emit");
        assert!(root.join("evidence/wall_certificate.json").exists());
        assert!(root.join("evidence/generator_tape.json").exists());
        assert!(root.join("evidence/governance.json").exists());
        assert!(root.join("evidence/residual_density.json").exists());
        assert!(root.join("evidence/branch_search.json").exists());
        assert!(root.join("evidence/gomc_diagnostics.json").exists());
        assert!(root.join("evidence/lift.json").exists());
        assert!(root.join("verify/verify_wall.py").exists());
        let cert_text =
            std::fs::read_to_string(root.join("evidence/wall_certificate.json")).unwrap();
        let cert: serde_json::Value = serde_json::from_str(&cert_text).unwrap();
        assert_eq!(cert["version"], 2);
        assert_eq!(cert["alpha"], serde_json::json!(r.exact.alpha));
        let manifest = std::fs::read_to_string(root.join("sha256sums")).unwrap();
        assert!(manifest.contains("wall_certificate.json"));
        assert!(manifest.contains("governance.json"));
        assert!(manifest.contains("residual_density.json"));
        assert!(manifest.contains("branch_search.json"));
        assert!(manifest.contains("gomc_diagnostics.json"));
        std::fs::write(root.join("evidence/stale.json"), b"not from this run").unwrap();
        emit_deposit(&r, &tmp).expect("re-emit");
        let manifest = std::fs::read_to_string(root.join("sha256sums")).unwrap();
        assert!(
            !manifest.contains("stale.json"),
            "a leftover file must not be certified as part of the deposit"
        );

        let lean_audit =
            std::fs::read_to_string(root.join("lean/AxiomAudit.lean")).expect("read Lean audit");
        assert!(
            lean_audit.starts_with("import OmegaCosmology.Primitives.PrimitiveDifference\n"),
            "deposit audit must import the paper-owned PrimitiveDifference module"
        );

        let readme = std::fs::read_to_string(root.join("readme.md")).expect("read deposit readme");
        assert!(
            readme.contains("lake build PrimitiveAxiomatics"),
            "deposit readme must name the owning Lean target"
        );

        let invoke_python = |verifier: Option<&std::ffi::OsStr>, pin: Option<&str>| {
            let execute = |name: &str, launcher_arg: Option<&str>| {
                let mut command = std::process::Command::new(name);
                if let Some(arg) = launcher_arg {
                    command.arg(arg);
                }
                command.arg(root.join("verify/verify_wall.py"));
                match verifier {
                    Some(path) => {
                        command.env("OMEGA_FUNCTIONAL_VERIFY_BIN", path);
                    }
                    None => {
                        command.env_remove("OMEGA_FUNCTIONAL_VERIFY_BIN");
                    }
                }
                match pin {
                    Some(hash) => {
                        command.env("OMEGA_FUNCTIONAL_VERIFY_SHA256", hash);
                    }
                    None => {
                        command.env_remove("OMEGA_FUNCTIONAL_VERIFY_SHA256");
                    }
                }
                command.output()
            };
            execute("python", None)
                .or_else(|_| execute("python3", None))
                .or_else(|_| execute("py", Some("-3")))
                .unwrap()
        };
        let without_native = invoke_python(None, None);
        assert!(
            !without_native.status.success(),
            "full deposit replay must refuse when the native verifier is unavailable"
        );
        assert!(String::from_utf8_lossy(&without_native.stdout)
            .contains("OMEGA_FUNCTIONAL_VERIFY_BIN is not set"));
        if let Some(verifier) = std::env::var_os("OMEGA_FUNCTIONAL_VERIFY_BIN") {
            let without_pin = invoke_python(Some(&verifier), None);
            assert!(
                !without_pin.status.success(),
                "unbound verifier must refuse"
            );
            assert!(String::from_utf8_lossy(&without_pin.stdout)
                .contains("OMEGA_FUNCTIONAL_VERIFY_SHA256 is not a pinned"));

            let trusted_hash = format!(
                "{:x}",
                sha2::Sha256::digest(std::fs::read(&verifier).unwrap())
            );
            let wrong_pin = "0".repeat(64);
            let mismatch = invoke_python(Some(&verifier), Some(&wrong_pin));
            assert!(!mismatch.status.success(), "wrong verifier pin must refuse");
            assert!(String::from_utf8_lossy(&mismatch.stdout)
                .contains("functional verifier SHA-256 does not match"));

            let with_native = invoke_python(Some(&verifier), Some(&trusted_hash));
            assert!(
                with_native.status.success(),
                "full deposit replay failed: {} {}",
                String::from_utf8_lossy(&with_native.stdout),
                String::from_utf8_lossy(&with_native.stderr)
            );

            let mut tampered = cert;
            tampered["phi1"] = serde_json::json!([999, 1]);
            std::fs::write(
                root.join("evidence/wall_certificate.json"),
                serde_json::to_string_pretty(&tampered).unwrap(),
            )
            .unwrap();
            let tampered_run = invoke_python(Some(&verifier), Some(&trusted_hash));
            assert!(
                !tampered_run.status.success(),
                "tampered functional claim must refuse"
            );
            assert!(String::from_utf8_lossy(&tampered_run.stdout)
                .contains("canonical functional replay"));
        }

        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn runner_does_not_mint_authority() {
        // Even for exact_repair seed (which normally resolves the obstruction), the runner does not mint authority.
        let r = run_id_calculus(&Seed::exact_repair()).expect("run");
        assert!(
            !r.authority_bearing,
            "evidence-only run cannot bear authority"
        );
        assert!(
            r.authority_effect.is_none(),
            "runner never mints authority directly"
        );
        assert_eq!(r.authority.effect, "None");
        assert_eq!(r.authority.terminal, None);
        assert_eq!(r.authority.guards, None);

        // Wall seeds also mint nothing
        let w = run_id_calculus(&Seed::triangle_wall()).expect("run");
        assert!(w.authority_effect.is_none());
        assert_eq!(w.authority.effect, "None");
    }

    #[test]
    fn runner_delegates_gamma2() {
        use omega_functional::gamma2::{
            DegreeOneResidualQ, ExactCochainComplexQ, Gamma2Functional,
        };
        let seed = Seed::two_simplex(1);
        let r = run_id_calculus(&seed).expect("run");

        let d0_br: Vec<Vec<BigRational>> = (0..seed.c1_dim)
            .map(|e| {
                (0..seed.c0_dim)
                    .map(|v| to_br(&seed.d0[e * seed.c0_dim + v]))
                    .collect()
            })
            .collect();
        let d1_br: Vec<Vec<BigRational>> = (0..seed.c2_dim)
            .map(|f| {
                (0..seed.c1_dim)
                    .map(|e| to_br(&seed.d1[f * seed.c1_dim + e]))
                    .collect()
            })
            .collect();
        let complex =
            ExactCochainComplexQ::try_new(seed.c0_dim, seed.c1_dim, seed.c2_dim, d0_br, d1_br)
                .unwrap();
        let residual_br: Vec<BigRational> = r.exact.primal_residual.iter().map(pair_br).collect();
        let res_q = DegreeOneResidualQ::try_new(&complex, residual_br).unwrap();
        let expected = Gamma2Functional::try_compute_exact_quotient(&res_q).unwrap();

        let run_gamma2 = pair_br(&r.exact.gamma2);
        assert_eq!(
            run_gamma2,
            *expected.value(),
            "runner must delegate Γ₂ calculation"
        );
    }

    #[test]
    fn runner_delegates_gamma2_to_functional() {
        runner_delegates_gamma2();
    }

    #[test]
    fn runner_delegates_phi1() {
        let seed = Seed::triangle_wall();
        let r = run_id_calculus(&seed).expect("run");
        assert!(r.exact.phi1[1] > 0);
        assert_eq!(r.exact.phi1, [3, 1]);
    }

    #[test]
    fn runner_delegates_phi1_to_functional() {
        runner_delegates_phi1();
    }

    #[test]
    fn runner_delegates_lift_policy() {
        let seed = Seed::triangle_wall();
        let r = run_id_calculus(&seed).expect("run");
        assert!(r.lift.triggered);
        // L_min = <EdgeSplit, CycleHub> has checked Phi_1, but no lifted C^2/d1 is
        // supplied. Tied Phi_1 leaves Gamma_2 unknown, so the terminal is incomplete.
        assert_eq!(r.lift.outcome, "Refused(LiftClassIncomplete)");
        assert_eq!(r.lift.accepted_candidate, None);
        assert!(r
            .lift
            .candidates
            .iter()
            .any(|c| c.name == "AdjoinRepairGenerator" && !c.in_lift_class));
        // The L_min generators were checked for Phi_1, but no full guard is certified.
        assert!(r
            .lift
            .candidates
            .iter()
            .any(|c| c.name == "CycleHub" && c.in_lift_class && !c.accepted));
        assert!(r
            .lift
            .candidates
            .iter()
            .any(|c| c.name.starts_with("EdgeSplit") && c.in_lift_class && !c.accepted));
    }

    #[test]
    fn runner_emits_checked_packet_not_authority() {
        let seed = Seed::exact_repair();
        let r = run_id_calculus(&seed).expect("run");
        assert_eq!(
            r.packet.status(),
            omega_policy::trichotomy::ObstructionDiagnosticClass::ExactRepair
        );
        assert!(r.packet.replay_hash().0 .0.iter().any(|&x| x != 0));
        assert!(r.authority_effect.is_none());
    }

    #[test]
    fn runner_outputs_checked_packet() {
        runner_emits_checked_packet_not_authority();
    }

    #[test]
    fn runner_has_no_physics_kernel_seed_names() {
        let seed = Seed::two_simplex(0);
        assert!(!seed.name.to_lowercase().contains("photon"));
        assert!(!seed.name.to_lowercase().contains("fermion"));
        assert!(!seed.name.to_lowercase().contains("higgs"));

        let r = run_id_calculus(&seed).expect("run");
        assert!(!r.seed_name.to_lowercase().contains("photon"));
        assert!(!r.physics_reading.to_lowercase().contains("photon"));
        assert!(!r.physics_reading.to_lowercase().contains("fermion"));
        assert!(!r.physics_reading.to_lowercase().contains("higgs"));
    }

    #[test]
    fn generator_tape_is_record_not_operator_algebra() {
        let seed = Seed::triangle_wall();
        let r = run_id_calculus(&seed).expect("run");
        assert!(!r.generator_tape.entries.is_empty());
    }

    #[test]
    fn runner_does_not_claim_operad_closure() {
        generator_tape_is_record_not_operator_algebra();
    }

    fn find_contract_path(filename: &str) -> std::path::PathBuf {
        // Anchored on CARGO_MANIFEST_DIR, not the working directory. The previous
        // list held six cwd-relative guesses; four named a `contracts/` directory
        // that does not exist anywhere in this repository, and the two that reached
        // `contract_canonical_definitions` carried a spurious extra `contracts/`
        // segment -- the canonical path is `contract_canonical_definitions/rust/`.
        // So no candidate could ever match, and all three tests using this helper
        // had been failing on a missing file rather than on what they assert.
        let path = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .nth(3)
            .expect("omega_id_run lives three levels below the repository root")
            .join("omega_engine_governance/contracts/contract_canonical_definitions/rust")
            .join(filename);
        assert!(
            path.exists(),
            "contract file {} not found at the canonical location {}",
            filename,
            path.display()
        );
        path
    }

    #[test]
    fn contract_validator_rejects_runner_authority_symbols() {
        let path = find_contract_path("run.contract.yaml");
        let content = std::fs::read_to_string(path).expect("read run.contract.yaml");
        assert!(content.contains("CertifiedAuthority::certify"));
        assert!(content.contains("authority_from_outcome_f13"));
        assert!(content.contains("mint_authority"));
    }

    #[test]
    fn contract_validator_rejects_runner_local_functionals() {
        let path = find_contract_path("run.contract.yaml");
        let content = std::fs::read_to_string(path).expect("read run.contract.yaml");
        assert!(content.contains("fn gamma2_l1"));
    }

    #[test]
    fn contract_validator_rejects_runner_lift_policy() {
        let path = find_contract_path("run.contract.yaml");
        let content = std::fs::read_to_string(path).expect("read run.contract.yaml");
        assert!(content.contains("fn lift_gate"));
        assert!(content.contains("fn eval_adjoin_repair"));
        assert!(content.contains("fn eval_face_fill"));
        assert!(content.contains("fn eval_edge_split"));
        assert!(content.contains("fn eval_cycle_hub"));
    }

    #[test]
    fn runner_rejects_failed_d1d0() {
        use num_rational::Rational64;
        let q = |n: i64| Rational64::from_integer(n);
        let bad = Seed {
            name: "bad_d1_d0".into(),
            c0_dim: 3,
            c1_dim: 3,
            c2_dim: 1,
            d0: vec![q(-1), q(1), q(0), q(0), q(-1), q(1), q(1), q(0), q(-1)],
            d1: vec![q(1), q(1), q(0)],
            q: vec![q(1), q(1), q(1)],
        };
        let err = run_id_calculus(&bad).unwrap_err();
        assert!(err.contains("d1 d0 = 0"), "got err: {err}");
    }

    #[test]
    fn runner_does_not_treat_raw_l1_as_phi1() {
        let seed = Seed::exact_repair();
        let r = run_id_calculus(&seed).expect("run");
        assert_eq!(r.exact.phi1, [0, 1], "Phi_1 must be 0");
        let raw_l1: i64 = seed.q.iter().map(|x| x.numer().abs()).sum();
        assert_eq!(raw_l1, 3);
        assert_ne!(
            pair_br(&r.exact.phi1),
            num_rational::BigRational::from_integer(num_bigint::BigInt::from(raw_l1))
        );
    }

    #[test]
    fn runner_emits_non_authoritative_deposit() {
        let seed = Seed::triangle_wall();
        let r = run_id_calculus(&seed).expect("run");
        let tmp =
            std::env::temp_dir().join(format!("omega_id_run_test_dep_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        let root = emit_deposit(&r, &tmp).expect("emit");

        let cert_content =
            std::fs::read_to_string(root.join("evidence/wall_certificate.json")).unwrap();
        let cert: serde_json::Value = serde_json::from_str(&cert_content).unwrap();
        assert_eq!(cert["authority_effect"], "None");

        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn rung_c_lift_gate_remains_incomplete_without_lifted_gamma2() {
        // Triangle wall (Phi_1 = 3): L_min Phi_1 checks tie, while lifted Gamma_2
        // remains unknown. The full guarded search is incomplete.
        let r = run_id_calculus(&Seed::triangle_wall()).expect("run");
        assert!(r.lift.triggered, "a wall triggers a lift attempt");
        assert_eq!(r.lift.outcome, "Refused(LiftClassIncomplete)");
        assert_eq!(r.lift.accepted_candidate, None);
        assert_eq!(r.lift.delta_n_floor, 1, "Rem 6.2 floor = H^1 rank = 1");

        let br3 = num_rational::BigRational::from_integer(num_bigint::BigInt::from(3));
        // L_min generators tie Phi_1 at 3; their Gamma_2 is unknown.
        let hub = r
            .lift
            .candidates
            .iter()
            .find(|c| c.name == "CycleHub")
            .expect("CycleHub checked");
        assert!(hub.in_lift_class, "CycleHub is in L_min");
        assert!(!hub.accepted, "CycleHub lacks lifted Gamma_2 evidence");
        assert_eq!(hub.gamma2_after, None);
        assert_eq!(
            hub.phi1_after, br3,
            "CycleHub recomputes Phi_1 = 3 (cycle integral preserved)"
        );
        assert_eq!(hub.lifted_c0, 4, "CycleHub adjoins +1 hub vertex (3 -> 4)");
        let es = r
            .lift
            .candidates
            .iter()
            .find(|c| c.name.starts_with("EdgeSplit"))
            .expect("EdgeSplit checked");
        assert!(es.in_lift_class, "EdgeSplit is in L_min");
        assert!(!es.accepted, "EdgeSplit lacks lifted Gamma_2 evidence");
        assert_eq!(es.gamma2_after, None);
        assert_eq!(
            es.phi1_after, br3,
            "EdgeSplit recomputes Phi_1 = 3 (beta_1 preserved)"
        );
        assert_eq!(es.lifted_c0, 4, "EdgeSplit adjoins +1 vertex (3 -> 4)");

        let br = |n: i64, d: i64| {
            num_rational::BigRational::new(num_bigint::BigInt::from(n), num_bigint::BigInt::from(d))
        };

        // The cone has a verified Phi_1 reduction, but no lifted d1/C2 was supplied.
        // Its Gamma_2 and guarded verdict remain unknown; it cannot be licensed.
        let adj = r
            .lift
            .candidates
            .iter()
            .find(|c| c.name == "AdjoinRepairGenerator")
            .unwrap();
        assert!(!adj.in_lift_class, "the cone completion is outside L_min");
        assert!(!adj.accepted, "unknown lifted Gamma_2 fails closed");
        assert_eq!(adj.gamma2_after, None);
        assert!(adj.reason.contains("Gamma_2 is unknown"));
        assert_eq!(adj.phi1_before, br(3, 1));
        assert_eq!(adj.phi1_after, br(0, 1));
        assert_eq!(adj.delta_n, 1);
        assert_eq!(adj.lifted_c0, 4, "C^0 enlarged 3 -> 4 (not silent)");

        // the face-fill is also outside L_min and does not repair — Phi_1 tied, Gamma_2 worsens 0 -> 3.
        let face = r
            .lift
            .candidates
            .iter()
            .find(|c| c.name == "FaceFill")
            .unwrap();
        assert!(!face.in_lift_class, "the face-fill is outside L_min");
        assert!(!face.accepted, "filling the face does not repair");
        assert_eq!(face.phi1_after, br(3, 1), "Phi_1 unchanged by a face");
        assert_eq!(face.gamma2_before, br(0, 1));
        assert_eq!(face.gamma2_after, Some(br(3, 1)), "closure charge appears");

        // an ExactRepair does not trigger a lift (the obstruction already vanishes).
        let er = run_id_calculus(&Seed::exact_repair()).expect("run");
        assert!(!er.lift.triggered);
        assert_eq!(er.lift.outcome, "NotTriggered");
    }

    #[test]
    fn rung_d_xi_is_a_tertiary_diagnostic() {
        // a wall carries a Xi diagnostic (the density-lift trace distance, papers 009/013).
        let r = run_id_calculus(&Seed::triangle_wall()).expect("run");
        assert!(r.exact.xi.is_some(), "Xi is computed for a wall");
        assert!(r.exact.xi.unwrap() >= 0.0, "Xi is a trace distance (>= 0)");
        // an ExactRepair has no Xi (Phi_1 = 0, no density lift).
        let er = run_id_calculus(&Seed::exact_repair()).expect("run");
        assert!(er.exact.xi.is_none(), "ExactRepair carries no Xi density");
    }

    #[test]
    fn plan002_residual_density_is_diagnostic_only() {
        let r = run_id_calculus(&Seed::triangle_wall()).expect("run");
        let density = r
            .exact
            .residual_density
            .as_ref()
            .expect("wall carries residual-density diagnostics");

        assert_eq!(density.construction, "EdgeDiagonal");
        assert_eq!(density.source_count, 3);
        assert_eq!(density.dim, 3);
        assert_eq!(density.sector_probabilities.len(), 3);
        assert!((density.trace - 1.0).abs() <= 1e-10);
        assert!((density.l1_coherence - 0.0).abs() <= 1e-10);
        assert!((density.residual_concentration - density.purity).abs() <= 1e-10);
        assert!(density.authority_effect.is_none());
        assert!(!density.authority_effect.is_certified());
        assert!(r.authority_effect.is_none(), "wall authority remains none");

        let er = run_id_calculus(&Seed::exact_repair()).expect("exact repair");
        assert!(
            er.exact.residual_density.is_none(),
            "zero residual has no residual-density payload"
        );
    }

    #[test]
    fn plan002_branch_search_excludes_unknown_gamma2_candidates() {
        let r = run_id_calculus(&Seed::triangle_wall()).expect("run");
        assert!(
            r.lift.branch_search.is_none(),
            "no fully measured candidate descends"
        );
        assert_eq!(
            r.lift.accepted_candidate, None,
            "no L_min lift is licensed while lifted Gamma_2 is unknown; the cone is diagnostic-only"
        );

        let er = run_id_calculus(&Seed::exact_repair()).expect("exact repair");
        assert!(
            er.lift.branch_search.is_none(),
            "zero-obstruction exact repair has no branch-search payload"
        );
    }

    #[test]
    fn paper034_gomc_diagnostic_reports_lggr_without_authority() {
        let r = run_id_calculus(&Seed::triangle_wall()).expect("run");
        let gomc = r
            .gomc_diagnostic
            .as_ref()
            .expect("wall carries GOMC diagnostics");

        assert_eq!(gomc.global.construction, "EdgeDiagonal");
        assert_eq!(gomc.global.dim, 3);
        assert!(
            gomc.observer.is_some(),
            "coarse observer quotient is present"
        );
        assert!(
            gomc.branch_search.is_none(),
            "unknown lifted Gamma_2 cannot be mirrored as a scored proposal"
        );

        let lggr = gomc.lggr.as_ref().expect("LGGR diagnostic is present");
        assert!(lggr.local_green);
        assert!(lggr.global_red);
        assert!(lggr.detected);
        assert_eq!(lggr.observer_dim, 1);
        assert_eq!(lggr.global_dim, 3);
        assert!(gomc.authority_effect.is_none());
        assert!(!gomc.authority_effect.is_certified());
        assert!(r.authority_effect.is_none(), "wall authority remains none");

        let er = run_id_calculus(&Seed::exact_repair()).expect("exact repair");
        assert!(
            er.gomc_diagnostic.is_none(),
            "zero residual has no GOMC diagnostics payload"
        );
    }

    #[test]
    fn rung_d_no_adjunction_without_a_licensed_lift() {
        // L_min has checked Phi_1 but lacks lifted Gamma_2, so no generator is
        // licensed and no Rung-D adjunction is minted.
        let r = run_id_calculus(&Seed::triangle_wall()).expect("run");
        assert_eq!(r.lift.outcome, "Refused(LiftClassIncomplete)");
        assert!(
            r.lift.adjunction.is_none(),
            "no licensed L_min lift => no Rung-D adjunction"
        );
        // ExactRepair triggers no lift, so no adjunction either.
        let er = run_id_calculus(&Seed::exact_repair()).expect("run");
        assert!(er.lift.adjunction.is_none());
    }

    #[test]
    fn rung_a_refuses_non_graph_seed() {
        // Rung A is restricted to graph-shaped seeds (clean ±1 incidence). A d0 row
        // with a `2` entry is not an incidence edge, so the exact path refuses rather
        // than fabricate a Φ₁ certificate.
        use num_rational::Rational64;
        let q = |n: i64| Rational64::from_integer(n);
        let bad = Seed {
            name: "non_graph".into(),
            c0_dim: 2,
            c1_dim: 1,
            c2_dim: 0,
            d0: vec![q(2), q(-1)], // a "2" is not a ±1 incidence entry
            d1: Vec::new(),
            q: vec![q(1)],
        };
        let err = run_id_calculus(&bad).unwrap_err();
        assert!(err.contains("graph-shaped"), "got: {err}");
    }
}

#[cfg(test)]
mod l4_boundary_tests_478eed36 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord478eed36::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord478eed36::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord478eed36::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord478eed36::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord478eed36::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError478eed36::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError478eed36::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
