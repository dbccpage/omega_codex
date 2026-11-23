
const PROVENANCE: &str = "Origin: code/rust/src/qm/campaigns/contextuality_f2.rs Claim: urn:fqm:contextuality:c5-independence-two-fractional-five-halves AuthorityEffect: None";
const SAMPLE: i64 = 5;
const EXPECTED: i64 = 2;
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

fn bit_at(mask: i64, index: i64) -> Result<i64, ClaimError> {
    if index < 0 || index >= 32 {
        return Err(violated("bit", index, 0));
    }
    checked_rem(mask >> (index as u32), 2)
}

fn vertex_blocks(mask: i64, vertex: i64) -> Result<bool, ClaimError> {
    if bit_at(mask, vertex)? == 0 {
        return Ok(false);
    }
    let neighbor = checked_rem(checked_add(vertex, 1)?, 5)?;
    Ok(bit_at(mask, neighbor)? == 1)
}

fn mask_size(mask: i64) -> Result<(bool, i64), ClaimError> {
    let mut vertex = 0i64;
    let mut size = 0i64;
    let mut blocked = false;
    while vertex < 5 {
        if vertex_blocks(mask, vertex)? {
            blocked = true;
        }
        if bit_at(mask, vertex)? == 1 {
            size = checked_add(size, 1)?;
        }
        vertex = checked_add(vertex, 1)?;
    }
    Ok((!blocked, size))
}

fn independence() -> Result<i64, ClaimError> {
    let mut best = 0i64;
    let mut mask = 0i64;
    while mask < 32 {
        let (ok, size) = mask_size(mask)?;
        if ok && size > best {
            best = size;
        }
        mask = checked_add(mask, 1)?;
    }
    Ok(best)
}

fn ratio_is(value: &num_rational::BigRational, numer: i64, denom: i64) -> Result<(), ClaimError> {
    let got_n = match i64::try_from(value.numer()) {
        Ok(got) => got,
        Err(_) => return Err(violated("rational numer", 0, numer)),
    };
    let got_d = match i64::try_from(value.denom()) {
        Ok(got) => got,
        Err(_) => return Err(violated("rational denom", 0, denom)),
    };
    require(got_n == numer, "numerator", got_n, numer)?;
    require(got_d == denom, "denominator", got_d, denom)
}

fn oracle(sample: i64) -> Result<i64, ClaimError> {
    require(sample == SAMPLE, "sample", sample, SAMPLE)?;
    let alpha = independence()?;
    let frac_num = sample;
    let frac_den = 2i64;
    require(checked_mul(alpha, frac_den)? < frac_num, "fractional separation", alpha, frac_num)?;
    Ok(alpha)
}

fn library_agrees(value: i64) -> Result<(), ClaimError> {
    let (alpha, fractional) = engine_quantum_physics::campaigns::contextuality_f2::verify()
        .map_err(|_| violated("c5", 0, value))?;
    require(alpha as i64 == value, "independence", alpha as i64, value)?;
    ratio_is(&fractional, 5, 2)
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
