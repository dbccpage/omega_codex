use checks_g02::ruler_transport::{
    affine, all_perms, bilinear_cost, class_of, double_cosets, is_affine, md, plaq, recover, relabel, transport, Lcg,
};

#[test]
fn double_coset_census() {
    let sizes = |p: usize| {
        let mut v: Vec<usize> = double_cosets(p).values().copied().collect();
        v.sort();
        v
    };
    assert_eq!(sizes(3), vec![6]);
    assert_eq!(sizes(5), vec![20, 100]);
    assert_eq!(sizes(7), vec![42, 294, 588, 588, 882, 882, 1764]);
    assert_eq!(all_perms(7).len(), 5040);
}

#[test]
fn the_pr293_witness_is_a_varying_ruler() {
    let p = 5;
    let aff = affine(p);
    let s = vec![0, 2, 1, 3, 4];
    assert!(!is_affine(&s));
    // K = z^{x s(u)}: φ = identity, ψ = s.
    let id: Vec<usize> = (0..p).collect();
    let c = bilinear_cost(1, &id, &s, &[0; 5], &[0; 5], 0);
    let (phi, psi) = recover(&c, p).expect("bilinear");
    let t = transport(&phi, &psi);
    assert_ne!(class_of(&t, &aff), class_of(&id, &aff));
}

#[test]
fn relabelled_quadratics_are_the_trivial_class() {
    // a (σu − σx)² + b (σu − σx) + e, for every σ and a ≠ 0, at p = 5 and p = 7.
    for p in [5usize, 7] {
        let aff = affine(p);
        let trivial = class_of(&(0..p).collect(), &aff);
        let mut rng = Lcg(p as u64);
        for _ in 0..40 {
            let sigma = rng.perm(p);
            let a = 1 + rng.below(p - 1) as i64;
            let b = rng.below(p) as i64;
            let e = rng.below(p) as i64;
            let c: Vec<Vec<i64>> = (0..p)
                .map(|x| {
                    (0..p)
                        .map(|u| {
                            let d = sigma[u] as i64 - sigma[x] as i64;
                            md(a * d * d + b * d + e, p)
                        })
                        .collect()
                })
                .collect();
            let (phi, psi) = recover(&c, p).expect("a quadratic is bilinear up to onsite terms");
            assert_eq!(class_of(&transport(&phi, &psi), &aff), trivial);
        }
    }
}

#[test]
fn the_class_survives_every_permitted_change() {
    for p in [5usize, 7] {
        let aff = affine(p);
        let mut rng = Lcg(31 + p as u64);
        for _ in 0..60 {
            let (phi, psi) = (rng.perm(p), rng.perm(p));
            let k = 1 + rng.below(p - 1) as i64;
            let f: Vec<i64> = (0..p).map(|_| rng.below(p) as i64).collect();
            let h: Vec<i64> = (0..p).map(|_| rng.below(p) as i64).collect();
            let e = rng.below(p) as i64;
            let c = bilinear_cost(k, &phi, &psi, &f, &h, e);
            let truth = class_of(&transport(&phi, &psi), &aff);
            // From the readout alone, before and after a relabelling and new onsite terms.
            let (p1, s1) = recover(&c, p).unwrap();
            assert_eq!(class_of(&transport(&p1, &s1), &aff), truth);
            let sigma = rng.perm(p);
            let c2 = relabel(&c, &sigma);
            let g: Vec<i64> = (0..p).map(|_| rng.below(p) as i64).collect();
            let c3: Vec<Vec<i64>> = (0..p).map(|x| (0..p).map(|u| md(c2[x][u] + g[u] - g[x] + 3, p)).collect()).collect();
            let (p3, s3) = recover(&c3, p).unwrap();
            assert_eq!(class_of(&transport(&p3, &s3), &aff), truth);
            // The readout itself is carried along by the relabelling.
            for (x, y, u, v) in [(0, 1, 2, 3), (1, 4, 0, 2), (3, 2, 4, 1)] {
                assert_eq!(plaq(&c2, x, y, u, v, p), plaq(&c, sigma[x], sigma[y], sigma[u], sigma[v], p));
            }
        }
    }
}

#[test]
fn two_sided_relabelling_would_erase_the_class() {
    // If source and target could be relabelled separately (two different spaces), any T could
    // be moved to the identity: the invariant exists only because one σ acts on both ends.
    let p = 5;
    let aff = affine(p);
    let s = vec![0, 2, 1, 3, 4];
    let id: Vec<usize> = (0..p).collect();
    let c = bilinear_cost(1, &id, &s, &[0; 5], &[0; 5], 0);
    let tau = checks_g02::ruler_transport::inverse(&s);
    let c2: Vec<Vec<i64>> = (0..p).map(|x| (0..p).map(|u| c[x][tau[u]]).collect()).collect();
    let (phi, psi) = recover(&c2, p).unwrap();
    assert_eq!(class_of(&transport(&phi, &psi), &aff), class_of(&id, &aff));
}

#[test]
fn a_cost_that_is_not_bilinear_is_refused() {
    let p = 5;
    let c: Vec<Vec<i64>> = (0..p).map(|x| (0..p).map(|u| md((x * x * u) as i64, p)).collect()).collect();
    // x² u is bilinear in (x², u), but x ↦ x² is not a permutation of Z/5.
    assert!(recover(&c, p).is_none());
}

#[test]
fn p5_mass_keepers_by_transport_class() {
    use checks_g02::ruler_transport::dephased_mass_keepers;
    let p = 5;
    let aff = affine(p);
    let tables = dephased_mass_keepers(p);
    assert_eq!(tables.len(), 144);
    let mut by_class = std::collections::BTreeMap::new();
    let mut not_bilinear = 0;
    for c in &tables {
        match recover(c, p) {
            Some((phi, psi)) => *by_class.entry(class_of(&transport(&phi, &psi), &aff)).or_insert(0) += 1,
            None => not_bilinear += 1,
        }
    }
    // Every p = 5 mass keeper is bilinear after dephasing, so its transport is defined; 24 are
    // in the trivial class and 120 in the other one.
    assert_eq!(not_bilinear, 0);
    let identity: Vec<usize> = (0..p).collect();
    assert_eq!(by_class.len(), 2);
    assert_eq!(by_class[&class_of(&identity, &aff)], 24);
    assert_eq!(by_class.values().sum::<usize>(), 144);
}

#[test]
fn p5_self_composers_are_transported_relabellings() {
    // PR #293's census: the 480 self-composing representatives are
    // W = k u(x)u(y) + c u(y)^2 + d u(y), u fixing 0 and 1, k, c != 0. Each is in the trivial
    // class, and their dephased parts are exactly the 24 trivial-class mass keepers.
    use checks_g02::ruler_transport::dephased_mass_keepers;
    let p = 5;
    let aff = affine(p);
    let identity: Vec<usize> = (0..p).collect();
    let us: Vec<Vec<usize>> = all_perms(p).into_iter().filter(|u| u[0] == 0 && u[1] == 1).collect();
    assert_eq!(us.len(), 6);
    let mut count = 0;
    let mut dephased = std::collections::BTreeSet::new();
    for u in &us {
        for k in 1..5i64 {
            for c in 1..5i64 {
                for d in 0..5i64 {
                    let w: Vec<Vec<i64>> = (0..p)
                        .map(|x| (0..p).map(|y| md(k * (u[x] * u[y]) as i64 + c * (u[y] * u[y]) as i64 + d * u[y] as i64, p)).collect())
                        .collect();
                    let (phi, psi) = recover(&w, p).unwrap();
                    assert_eq!(class_of(&transport(&phi, &psi), &aff), class_of(&identity, &aff));
                    let a: Vec<Vec<i64>> = (0..p).map(|x| (0..p).map(|y| md(w[x][y] - w[x][0] - w[0][y] + w[0][0], p)).collect()).collect();
                    dephased.insert(a);
                    count += 1;
                }
            }
        }
    }
    assert_eq!(count, 480);
    let trivial: std::collections::BTreeSet<Vec<Vec<i64>>> = dephased_mass_keepers(p)
        .into_iter()
        .filter(|t| {
            let (phi, psi) = recover(t, p).unwrap();
            class_of(&transport(&phi, &psi), &aff) == class_of(&identity, &aff)
        })
        .collect();
    assert_eq!(dephased, trivial);
}
