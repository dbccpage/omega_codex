//! Rivals fixed before any score is read.

use super::circuit::{run, CircuitError, Itinerary, Pulse, RetainedLog, Rho, Ship, State};
use super::field::{rat, Cx, R};

/// Independent coherent clocks: the same pulses, no joint phase.
pub fn independent_clocks(pulses: &[Pulse]) -> Result<Rho, CircuitError> {
    Ok(run(pulses, &Cx::int(1))?.0.rho())
}

/// Classical one-way feedback: read Alice's energy, then apply `Z` to Bob when the
/// result is `1`. Local operations plus one classical bit, so separable.
pub fn measure_and_feedback(pulses: &[Pulse]) -> Result<Rho, CircuitError> {
    let (s, _) = run(pulses, &Cx::int(1))?;
    let r = s.rho();
    Ok(std::array::from_fn(|i| {
        std::array::from_fn(|j| {
            if i >> 1 != j >> 1 {
                return Cx::int(0); // reading the energy removes Alice's coherence
            }
            let flip = (i >> 1 == 1) && (i & 1 != j & 1);
            if flip {
                r[i][j].scale(&rat(-1, 1))
            } else {
                r[i][j].clone()
            }
        })
    }))
}

/// A fixed-background circuit: a hidden bus applies `half` to each excited clock and
/// `half⁻¹` when the two energy bits differ. The product is a controlled phase
/// `half²`. It knows nothing about masses, distances or `G`.
pub fn entangling_simulator(
    pulses: &[Pulse],
    half: &Cx,
) -> Result<(State, RetainedLog), CircuitError> {
    if !half.is_unit() {
        return Err(CircuitError::NotUnitPhase);
    }
    let (mut s, log) = run(pulses, &Cx::int(1))?;
    for (jk, amp) in s.0.iter_mut().enumerate() {
        let (j, k) = (jk >> 1 & 1, jk & 1);
        if j == 1 {
            *amp = &*amp * half;
        }
        if k == 1 {
            *amp = &*amp * half;
        }
        if j != k {
            *amp = &*amp * &half.conj();
        }
    }
    Ok((s, log))
}

/// Mixed phase of two clocks that carry both an energy gap and a charge gap,
/// `χ = α_g e₁e₂ s − α_e q₁q₂ s`, with `s = cT/R`, energy gaps in Planck units and
/// charge gaps in units of the elementary charge. Both coefficients are inputs.
pub fn two_channel_phase(alpha_g: &R, alpha_e: &R, e: (&R, &R), q: (&R, &R), s: &R) -> R {
    (alpha_g * e.0 * e.1 - alpha_e * q.0 * q.1) * s
}

/// Reads both coefficients back from the pair of runs in which Bob's charge gap is
/// reversed. Every pair of phases has exactly one such solution, so this pair of
/// readings cannot reject independently chosen couplings.
pub fn solve_couplings(plus: &R, minus: &R, e: (&R, &R), q: (&R, &R), s: &R) -> (R, R) {
    let two = rat(2, 1);
    let g = (plus + minus) / (&two * e.0 * e.1 * s);
    let a = (minus - plus) / (&two * q.0 * q.1 * s);
    (g, a)
}

/// Convenience used by tests: the three preregistered protocols.
pub fn quarter_turn_on_alice() -> Vec<Pulse> {
    let mut p = super::circuit::itinerary_pulses(Itinerary::AliceTravels);
    p.push(Pulse { ship: Ship::Alice, pointer_tick: 3, phase: Cx::i() });
    p
}
