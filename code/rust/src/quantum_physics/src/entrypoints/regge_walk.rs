//! Replay of the GR-002 five-rung example.
use engine_number_theory::rational::{ri, rq};
use engine_quantum_physics::regge_walk::metric_return::{
    regular_five_deficit, six_sector_transport, Orientation,
};
use engine_quantum_physics::regge_walk::{
    flat_sign_classes, regular_hinges, tree_reduce_integer, SignTriangle,
};
use engine_quantum_physics::domain::primitive_difference::PrimitiveDifference;

fn sign(negative: bool) -> &'static str {
    if negative {
        "-"
    } else {
        "+"
    }
}

/// The swap on a two-element carrier has no preferred end. Choosing one end
/// supplies an orientation, and the +1/-1 readout is a further choice.
fn directed_difference(start: bool, positive_end: bool) -> Result<i64, String> {
    let read = |end| if end == positive_end { 1 } else { -1 };
    PrimitiveDifference::between("oriented edge", read(start), read(!start))
        .map(|difference| difference.delta)
        .map_err(|err| format!("integer readout: {err:?}"))
}

fn main() -> Result<(), String> {
    let delta = directed_difference(false, false)?;
    let unit = delta.abs();
    println!("0. A pair exchanged by a swap. Choose one end, read it as +1 and its partner as -1.");
    println!("1. Traverse the oriented edge: delta = {delta}, L1 unit = {unit}.");

    println!("2. Close three oriented edges to a triangle.");
    for cochain in [[unit, 0, 0], [unit, unit, -2 * unit]] {
        let reduced = tree_reduce_integer(cochain);
        println!(
            "   Integer offsets: {cochain:?} -> {reduced:?}; minimum L1 = {}.",
            reduced[2].abs()
        );
    }
    for transport in [
        SignTriangle([true, true, false]),
        SignTriangle([true, false, false]),
    ] {
        let tree = transport.tree_gauge();
        let once = tree.return_sign(false);
        let twice = tree.return_sign(once);
        println!("   Signs {:?} -> {:?} in tree gauge; returns from +: {}, {}. Endpoint memory: {} bit(s).",
            transport.0.map(sign), tree.0.map(sign), sign(once), sign(twice), u8::from(once));
    }
    let [hollow, filled] = flat_sign_classes().map_err(|e| e.to_string())?;
    println!("   Flat sign classes: {hollow} on the rim, {filled} after attaching the face.");

    let hinges = regular_hinges(5, 1.0)?;
    let [d2, d3, d4] = hinges.deficits;
    println!("   Add regular unit triangles. Five around a vertex: deficit {d2:+.9} rad.");
    println!("3. Five regular tetrahedra around an edge: deficit {d3:+.9} rad.");
    // Six edge labels 2j=2 give the same (2,2,2) triad on all four faces.
    let twice_spin = 2u32;
    let face_coupling =
        engine_lie_theory::su2::clebsch_gordan(twice_spin, 2, twice_spin, 0, twice_spin, 2)
            .map_err(|e| e.to_string())?;
    println!(
        "   Add spin 1 on all six edges. Each face allows the chosen coupling: |CG|² = {}.",
        face_coupling.square
    );
    println!("4. Five regular 4-simplices around a triangle: deficit {d4:+.9} rad.");
    println!(
        "   Hinge area {:.9}; signed Regge contribution A*deficit = {:+.9}.",
        hinges.triangle_area, hinges.triangle_action
    );
    let mean_in_units = (5.0 * d4.abs() / 10.0) / unit as f64;
    println!("   Five copies and five stipulated flat references: mean |deficit| / first unit = {mean_in_units:.9}.");
    let certified = regular_five_deficit().map_err(|e| e.to_string())?;
    let lo = (certified.bounds().lo() * ri(1000)).floor().to_integer();
    let hi = (certified.bounds().hi() * ri(1000)).ceil().to_integer();
    println!("   Anomalon metric replay: regular deficit lies in [{lo}/1000, {hi}/1000] rad (rounded outward).");
    println!("   Keep a six-sector ring fixed and change only its squared link lengths:");
    for lengths in [
        [rq(4, 5), rq(2, 5), ri(2), rq(4, 5), rq(2, 5), ri(2)],
        std::array::from_fn(|_| ri(2)),
    ] {
        let labels = lengths.each_ref().map(ToString::to_string).join(", ");
        let transport = six_sector_transport(lengths).map_err(|e| e.to_string())?;
        let once = transport
            .holonomy(0, Orientation::Forward)
            .map_err(|e| e.to_string())?;
        let twice = once.mul(&once);
        println!("   [{labels}]: normal e2 readout after one and two circuits = {}, {}; full return is identity after one: {}, after two: {}.",
            once.m[2][2], twice.m[2][2], once.is_identity(), twice.is_identity());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn both_orientations_and_both_choices_of_readout() {
        for end in [true, false] {
            let outward = directed_difference(end, end).unwrap();
            assert_eq!(outward, -2);
            assert_eq!(directed_difference(!end, end).unwrap(), -outward);
            assert_eq!(directed_difference(end, !end).unwrap(), -outward);
        }
    }
}
