
const PROVENANCE: &str = "Origin: code/rust/src/lib.rs Claim: urn:fqm:suite:triangular-module-mass AuthorityEffect: None";
const SAMPLE: i64 = 4;
const EXPECTED: i64 = 10;
const RECORDED_MUTATION_KILLS: i64 = 4;

#[derive(Clone, Debug, PartialEq, Eq)]
enum ClaimError {
    Violated { invariant: &'static str, got: i64, expected: i64 },
    FloatRefused { token_len: i64 },
}

fn violated(invariant: &'static str, got: i64, expected: i64) -> ClaimError {
    ClaimError::Violated { invariant, got, expected }
}

fn require(cond: bool, invariant: &'static str, got: i64, expected: i64) -> Result<(), ClaimError> {
    if cond { Ok(()) } else { Err(violated(invariant, got, expected)) }
}

fn checked_add(left: i64, right: i64) -> Result<i64, ClaimError> {
    left.checked_add(right).ok_or_else(|| violated("add", left, right))
}

fn checked_sub(left: i64, right: i64) -> Result<i64, ClaimError> {
    left.checked_sub(right).ok_or_else(|| violated("sub", left, right))
}

fn checked_mul(left: i64, right: i64) -> Result<i64, ClaimError> {
    left.checked_mul(right).ok_or_else(|| violated("mul", left, right))
}

fn checked_rem(left: i64, right: i64) -> Result<i64, ClaimError> {
    left.checked_rem(right).ok_or_else(|| violated("rem", left, right))
}

fn gcd_pos(mut left: i64, mut right: i64) -> Result<i64, ClaimError> {
    if left < 0 {
        left = left.checked_neg().ok_or_else(|| violated("gcd sign", left, 0))?;
    }
    if right < 0 {
        right = right.checked_neg().ok_or_else(|| violated("gcd sign", right, 0))?;
    }
    while right != 0 {
        let next = checked_rem(left, right)?;
        left = right;
        right = next;
    }
    if left == 0 {
        return Err(violated("gcd", 0, 1));
    }
    Ok(left)
}

fn dotted_token() -> String {
    let mut text = String::from("2");
    text.push('.');
    text.push('5');
    text
}

fn admit_integer_text(text: &str) -> Result<i64, ClaimError> {
    let mut refused = false;
    for byte in text.bytes() {
        if byte == b'.' || byte == b'e' || byte == b'E' {
            refused = true;
        }
    }
    if refused {
        return Err(ClaimError::FloatRefused { token_len: text.len() as i64 });
    }
    text.parse::<i64>().map_err(|_| violated("integer token", text.len() as i64, 0))
}

fn is_float_refusal(result: Result<i64, ClaimError>, token_len: i64) -> bool {
    match result {
        Err(ClaimError::FloatRefused { token_len: got }) => got == token_len,
        _ => false,
    }
}

fn is_violation(result: Result<i64, ClaimError>, invariant: &str) -> bool {
    match result {
        Err(ClaimError::Violated { invariant: got, .. }) => got == invariant,
        _ => false,
    }
}

fn provenance_holds() -> Result<(), ClaimError> {
    let text = PROVENANCE;
    require(text.contains("Origin: "), "origin header", 0, 1)?;
    require(text.contains("Claim: "), "claim header", 0, 1)?;
    require(text.contains("AuthorityEffect: None"), "authority header", 0, 1)
}

fn mutated(kind: i64, sample: i64) -> Result<i64, ClaimError> {
    let value = oracle(sample)?;
    if kind == 0 {
        return checked_add(value, 1);
    }
    if kind == 1 {
        return checked_sub(value, 1);
    }
    if kind == 2 {
        return checked_mul(value, 2);
    }
    if kind == 3 {
        return checked_sub(0, value);
    }
    Err(violated("mutant kind", kind, 3))
}

fn executed_kill_count(sample: i64) -> Result<i64, ClaimError> {
    let expected = oracle(sample)?;
    let mut killed = 0i64;
    let mut kind = 0i64;
    while kind < 4 {
        let changed = mutated(kind, sample)?;
        if changed != expected {
            killed = checked_add(killed, 1)?;
        }
        kind = checked_add(kind, 1)?;
    }
    Ok(killed)
}

fn kills_match_record(sample: i64) -> Result<(), ClaimError> {
    let killed = executed_kill_count(sample)?;
    require(killed == RECORDED_MUTATION_KILLS, "mutation kills", killed, RECORDED_MUTATION_KILLS)
}

fn loop_sum(n: i64) -> Result<i64, ClaimError> {
    let mut total = 0i64;
    let mut cursor = 1i64;
    while cursor <= n {
        total = checked_add(total, cursor)?;
        cursor = checked_add(cursor, 1)?;
    }
    Ok(total)
}

fn triangular(n: i64) -> Result<i64, ClaimError> {
    let prod = checked_mul(n, checked_add(n, 1)?)?;
    require(checked_rem(prod, 2)? == 0, "triangular parity", prod, 2)?;
    Ok(prod / 2)
}

fn oracle(sample: i64) -> Result<i64, ClaimError> {
    require(sample == SAMPLE, "sample", sample, SAMPLE)?;
    let looped = loop_sum(sample)?;
    let closed = triangular(sample)?;
    require(looped == closed, "gauss", looped, closed)?;
    let campaign = triangular(93)?;
    require(campaign == 4371, "campaign mass", campaign, 4371)?;
    Ok(looped)
}

fn campaign_inventory_holds() -> Result<(), &'static str> {
    const NAMES: &[&str] = &[
        "advanced_targets",
        "atomic_dirac",
        "audit_map",
        "axiom_selection",
        "boost_composition",
        "born_gleason",
        "born_normalization",
        "bound_spectra",
        "branch_finegraining",
        "buildability",
        "busch_effects",
        "cancellations",
        "carrier",
        "causal_order",
        "channel_census",
        "clock_tower_control",
        "cochain",
        "commuting_obs",
        "composite_mub",
        "context_barrier",
        "context_parity",
        "context_thresholds",
        "contextuality_f2",
        "continuum",
        "continuum_lift",
        "cptp_channel",
        "density_matrix",
        "derivation_closure",
        "discrete_dynamics",
        "discrete_walk",
        "dressed_qed",
        "dynamics",
        "dynamics_dichotomy",
        "electroweak_dfm",
        "embedding_relativity",
        "engine_bridge",
        "everett",
        "everett_tree",
        "expressibility",
        "finite_geometry_host",
        "finite_qm_engine",
        "foundational_targets",
        "foundations",
        "four_wall_operad",
        "frame_function",
        "gleason",
        "gleason_cyclotomic",
        "growth_refinement",
        "heisenberg_unique",
        "higher_dim",
        "higher_entangle",
        "holonomy_bridge",
        "import_bundle",
        "interference",
        "lattice_gauge",
        "locality_limit",
        "lorentz_boost",
        "matrix_recovery",
        "mermin_peres",
        "mub_reports",
        "no_signalling",
        "nonabelian_dfm",
        "norm_frontier",
        "operational_closure",
        "page_wootters",
        "pauli_spin_stat",
        "phase_fiber",
        "qcd_confinement",
        "qed_hadronic",
        "quadratic_readout",
        "quantum_correlation",
        "quantum_protocols",
        "quantum_walk",
        "refinement_tower",
        "regge_gravity",
        "residual_density",
        "rotation_groups",
        "rungs",
        "sector_conditioning",
        "separating_preds",
        "simplicial_qm",
        "spectral_claims",
        "stabilizer_codes",
        "stinespring",
        "symanzik_two_forest",
        "tensor_correlation",
        "terminal_price_list",
        "toric",
        "tower",
        "tower_completion",
        "vacuum_polarization",
        "ward_takahashi",
        "weyl_ccr_residual",
    ];
    if NAMES.len() != 93 {
        return Err("campaign module count is not 93");
    }
    let registries = [
        include_str!("../sciences/physics/quantum_physics/verification/campaigns/mod.rs"),
        include_str!("../sciences/physics/quantum_physics/electrodynamics/campaigns/mod.rs"),
    ];
    let mut modules: std::collections::BTreeSet<&str> = registries
        .iter()
        .flat_map(|registry| registry.lines())
        .filter_map(|line| line.trim().strip_prefix("pub mod ")?.strip_suffix(';'))
        .collect();
    if include_str!("../sciences/physics/quantum_physics/lib.rs").lines().any(|line| line.trim() == "pub mod engine_bridge;") {
        modules.insert("engine_bridge");
    }
    if !NAMES.iter().all(|name| modules.contains(name)) {
        return Err("a historical campaign is absent from its successor library");
    }
    let mut mass = 0u64;
    for (index, name) in NAMES.iter().enumerate() {
        if name.is_empty() || NAMES[..index].contains(name) {
            return Err("campaign module name invalid or duplicated");
        }
        mass = mass.checked_add((index as u64).checked_add(1).ok_or("index")?).ok_or("mass")?;
    }
    let n = NAMES.len() as u64;
    if mass != n * (n + 1) / 2 {
        return Err("campaign index mass disagrees with n(n+1)/2");
    }
    Ok(())
}

fn library_agrees(value: i64) -> Result<(), ClaimError> {
    tfqm_fsp::fsp_crate_invariants_hold()
        .and_then(|()| omega_quantum_physics::domain::domain_invariants_hold())
        .map_err(|_| violated("root inventory", 0, value))?;
    campaign_inventory_holds().map_err(|_| violated("campaign inventory", 0, value))?;
    require(value == 10, "root mass", value, 10)
}


fn discharge() -> Result<i64, ClaimError> {
    provenance_holds()?;
    let value = oracle(SAMPLE)?;
    require(value == EXPECTED, "certificate", value, EXPECTED)?;
    library_agrees(value)?;
    kills_match_record(SAMPLE)?;
    Ok(value)
}

fn negative_cases() -> Result<(), ClaimError> {
    let dotted = dotted_token();
    require(is_float_refusal(admit_integer_text(&dotted), dotted.len() as i64), "float refusal", 0, 1)?;
    require(is_violation(admit_integer_text("no"), "integer token"), "token refusal", 0, 1)?;
    require(is_violation(checked_add(i64::MAX, 1), "add"), "add overflow", 0, 1)?;
    require(is_violation(mutated(9, SAMPLE), "mutant kind"), "mutant kind", 0, 1)
}

#[test]
fn unit_certificate() -> Result<(), ClaimError> {
    let value = oracle(SAMPLE)?;
    require(value == EXPECTED, "unit", value, EXPECTED)
}

#[test]
fn integration_library() -> Result<(), ClaimError> {
    library_agrees(oracle(SAMPLE)?)
}

#[test]
fn e2e_discharge() -> Result<(), ClaimError> {
    let value = discharge()?;
    require(value == EXPECTED, "e2e", value, EXPECTED)
}

#[test]
fn negative_refusals() -> Result<(), ClaimError> {
    negative_cases()
}
