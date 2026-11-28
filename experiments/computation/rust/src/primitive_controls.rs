//! Finite research controls on declared carriers. AuthorityEffect None.
//! Run with rustc. These enumerations do not discharge general Lean obligations.

fn relates(mask: u32, size: usize, x: usize, y: usize) -> bool {
    mask & (1 << (x * size + y)) != 0
}

fn check(condition: bool, message: &str) -> Result<(), String> {
    if condition { Ok(()) } else { Err(message.to_owned()) }
}

fn morphisms(from: (usize, usize), to: (usize, usize)) -> usize {
    let edge = |x, y| (x == 0 && y == 1) || (x == 1 && y == 2);
    let mut count = 0;
    for a in 0..3 {
        for b in 0..3 {
            for c in 0..3 {
                let map = [a, b, c];
                let pointed = map[from.0] == to.0 && map[from.1] == to.1;
                let preserves = (0..3).all(|x| {
                    (0..3).all(|y| !edge(x, y) || edge(map[x], map[y]))
                });
                if pointed && preserves { count += 1; }
            }
        }
    }
    count
}

fn main() -> Result<(), String> {
    let mut relation_tables = 0;
    let mut witnessed_irreflexive = 0;
    for size in 0..=3 {
        for mask in 0..(1_u32 << (size * size)) {
            let irreflexive = (0..size).all(|x| !relates(mask, size, x, x));
            let sound = (0..size).all(|x| {
                (0..size).all(|y| !relates(mask, size, x, y) || x != y)
            });
            check(irreflexive == sound, "finite soundness equivalence failed")?;
            if irreflexive && mask != 0 {
                witnessed_irreflexive += 1;
            }
            relation_tables += 1;
        }
    }
    check(relation_tables == 531 && witnessed_irreflexive == 66, "relation census failed")?;
    let loop_elsewhere = 0b1010;
    check(relates(loop_elsewhere, 2, 0, 1), "missing designated witness")?;
    check(!relates(loop_elsewhere, 2, 1, 0), "designated pair is not one-way")?;
    check(relates(loop_elsewhere, 2, 1, 1), "missing loop counterexample")?;

    let forward_morphisms = morphisms((0, 1), (1, 2));
    let backward_morphisms = morphisms((1, 2), (0, 1));
    check(forward_morphisms == 0 && backward_morphisms == 0, "pointing control failed")?;

    check(morphisms((0, 1), (0, 1)) == 1 && morphisms((1, 2), (1, 2)) == 1,
          "identity map must survive both pointings")?;

    // Each readout names the chosen reference false and its partner true.
    let mut valid_readouts = 0;
    for reference in [0usize, 1] {
        let read = |x: usize| x != reference;
        let write = |b: bool| if b { 1 - reference } else { reference };
        for x in [0usize, 1] {
            check(write(read(x)) == x && read(1 - x) != read(x), "endpoint round-trip failed")?;
        }
        for b in [false, true] {
            check(read(write(b)) == b, "bit round-trip failed")?;
        }
        valid_readouts += 1;
    }
    let partner = [1, 0, 3, 2];
    check((0..4).all(|x| partner[partner[x]] == x && partner[x] != x),
          "four-end partner is not a free involution")?;
    let covered = (0..4).filter(|&x| x == 0 || x == partner[0]).count();
    check(covered == 2, "unexpected single-orbit coverage")?;
    let fixed_endpoints = (0..2).filter(|&x| 1 - x == x).count();
    check(fixed_endpoints == 0, "self-swap selection control failed")?;
    println!("{{\"authority_effect\":\"None\",\"relation_tables\":{relation_tables},\"witnessed_irreflexive\":{witnessed_irreflexive},\"valid_referenced_readouts\":{valid_readouts},\"local_pair_with_loop\":true,\"forward_pointed_morphisms\":{forward_morphisms},\"backward_pointed_morphisms\":{backward_morphisms},\"four_end_orbit_size\":{covered},\"self_swap_fixed_endpoints\":{fixed_endpoints}}}");
    Ok(())
}
