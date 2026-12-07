// Finite readout replay. AuthorityEffect: None.
// Same 2x2 carrier and Kitaev pairing integers as code/python/readout_replay.py.
// Standalone: rustc readout_replay.rs. Does not link engine_majorana.

fn xor(a: u8, b: u8) -> u8 {
    a ^ b
}

fn nat_to_v4(n: usize) -> [u8; 4] {
    [
        (n % 2) as u8,
        ((n / 2) % 2) as u8,
        ((n / 4) % 2) as u8,
        ((n / 8) % 2) as u8,
    ]
}

fn nat_to_e8(n: usize) -> [u8; 8] {
    let mut edge = [0u8; 8];
    for i in 0..8 {
        edge[i] = ((n >> i) % 2) as u8;
    }
    edge
}

fn d0(v: [u8; 4]) -> [u8; 8] {
    [
        xor(v[0], v[1]),
        xor(v[1], v[0]),
        xor(v[2], v[3]),
        xor(v[3], v[2]),
        xor(v[0], v[2]),
        xor(v[1], v[3]),
        xor(v[2], v[0]),
        xor(v[3], v[1]),
    ]
}

fn d1(e: [u8; 8]) -> [u8; 4] {
    [
        xor(xor(e[0], e[5]), xor(e[2], e[4])),
        xor(xor(e[1], e[4]), xor(e[3], e[5])),
        xor(xor(e[2], e[7]), xor(e[0], e[6])),
        xor(xor(e[3], e[6]), xor(e[1], e[7])),
    ]
}

fn loops(e: [u8; 8]) -> (u8, u8) {
    (xor(e[0], e[1]), xor(e[4], e[6]))
}

fn weight(e: [u8; 8]) -> usize {
    e.iter().map(|bit| *bit as usize).sum()
}

fn torus_census() -> (usize, usize, usize, usize, usize, usize) {
    let mut images = Vec::new();
    for m in 0..16 {
        let image = d0(nat_to_v4(m));
        if !images.contains(&image) {
            images.push(image);
        }
    }
    let mut closed = Vec::new();
    let mut weight_one_closed = 0usize;
    for n in 0..256 {
        let edge = nat_to_e8(n);
        if weight(edge) == 1 && d1(edge) == [0, 0, 0, 0] {
            weight_one_closed += 1;
        }
        if d1(edge) == [0, 0, 0, 0] {
            closed.push(edge);
        }
    }
    let mut classes = Vec::new();
    let mut min_weight = 8usize;
    let mut light = 0usize;
    for edge in &closed {
        let label = loops(*edge);
        if !classes.contains(&label) {
            classes.push(label);
        }
        if !images.contains(edge) {
            let w = weight(*edge);
            if w < 2 {
                light += 1;
            }
            if w < min_weight {
                min_weight = w;
            }
        }
    }
    (
        closed.len(),
        images.len(),
        classes.len(),
        light,
        min_weight,
        weight_one_closed,
    )
}

fn zeros(n: usize) -> Vec<Vec<i64>> {
    vec![vec![0; n]; n]
}

fn onsite_matrix(sites: usize) -> Vec<Vec<i64>> {
    let size = 2 * sites;
    let mut matrix = zeros(size);
    for i in 0..size {
        if i % 2 == 0 {
            matrix[i][i + 1] = 1;
        } else {
            matrix[i][i - 1] = -1;
        }
    }
    matrix
}

fn intersite_matrix(sites: usize, twist: i64) -> Vec<Vec<i64>> {
    let size = 2 * sites;
    let last = size - 1;
    let mut matrix = zeros(size);
    matrix[0][last] = -twist;
    matrix[last][0] = twist;
    for i in 1..last {
        if i % 2 == 1 {
            matrix[i][i + 1] = 1;
        } else {
            matrix[i][i - 1] = -1;
        }
    }
    matrix
}

fn pfaffian(matrix: &[Vec<i64>]) -> i64 {
    let size = matrix.len();
    if size == 0 {
        return 1;
    }
    let mut total = 0i64;
    for j in 0..(size - 1) {
        let entry = matrix[0][j + 1];
        if entry == 0 {
            continue;
        }
        let sign = if j % 2 == 0 { 1 } else { -1 };
        let mut minor = Vec::new();
        for row in 1..size {
            if row == j + 1 {
                continue;
            }
            let mut kept = Vec::new();
            for col in 1..size {
                if col != j + 1 {
                    kept.push(matrix[row][col]);
                }
            }
            minor.push(kept);
        }
        total += sign * entry * pfaffian(&minor);
    }
    total
}

fn squares_to_neg_id(matrix: &[Vec<i64>]) -> bool {
    let size = matrix.len();
    for i in 0..size {
        for j in 0..size {
            let mut acc = 0i64;
            for k in 0..size {
                acc += matrix[i][k] * matrix[k][j];
            }
            let expect = if i == j { -1 } else { 0 };
            if acc != expect {
                return false;
            }
        }
    }
    true
}

fn kitaev_scaled3(t2: i64, d2: i64, mu2: i64, twist: i64) -> Vec<Vec<i64>> {
    let mut matrix = zeros(6);
    let pairs = [
        (0, 1, -mu2),
        (1, 0, mu2),
        (2, 3, -mu2),
        (3, 2, mu2),
        (4, 5, -mu2),
        (5, 4, mu2),
        (0, 3, d2 - t2),
        (3, 0, -(d2 - t2)),
        (1, 2, t2 + d2),
        (2, 1, -(t2 + d2)),
        (2, 5, d2 - t2),
        (5, 2, -(d2 - t2)),
        (3, 4, t2 + d2),
        (4, 3, -(t2 + d2)),
        (0, 5, -twist * (t2 + d2)),
        (5, 0, twist * (t2 + d2)),
        (1, 4, -twist * (d2 - t2)),
        (4, 1, twist * (d2 - t2)),
    ];
    for (i, j, value) in pairs {
        matrix[i][j] = value;
    }
    matrix
}

fn main() {
    let (closed, coboundaries, classes, light, min_weight, weight_one_closed) = torus_census();
    assert_eq!(closed, 32);
    assert_eq!(coboundaries, 8);
    assert_eq!(classes, 4);
    assert_eq!(light, 0);
    assert_eq!(min_weight, 2);
    assert_eq!(weight_one_closed, 0);
    assert_eq!((2 - 1) / 2, 0);

    for sites in 2..=12 {
        let onsite = onsite_matrix(sites);
        let periodic = intersite_matrix(sites, 1);
        let antiperiodic = intersite_matrix(sites, -1);
        assert!(squares_to_neg_id(&onsite));
        assert!(squares_to_neg_id(&periodic));
        assert!(squares_to_neg_id(&antiperiodic));
        assert_eq!(pfaffian(&onsite), 1);
        assert_eq!(pfaffian(&periodic) * pfaffian(&antiperiodic), -1);
    }

    assert_eq!(pfaffian(&kitaev_scaled3(1, 1, -2, 1)), 0);
    assert_eq!(
        pfaffian(&kitaev_scaled3(0, 0, -2, 1)) * pfaffian(&kitaev_scaled3(0, 0, -2, -1)),
        64
    );
    assert_eq!(
        pfaffian(&kitaev_scaled3(1, 1, 0, 1)) * pfaffian(&kitaev_scaled3(1, 1, 0, -1)),
        -64
    );

    println!("closed=32");
    println!("coboundaries=8");
    println!("loop_classes=4");
    println!("min_nontrivial_weight=2");
    println!("repair_radius=0");
    println!("weight_one_closed=0");
    println!("onsite_pf=1");
    println!("intersite_product=-1");
    println!("gap3_pf=0");
    println!("scaled_onsite_product=64");
    println!("scaled_intersite_product=-64");
    println!("authority_effect=None");
}
