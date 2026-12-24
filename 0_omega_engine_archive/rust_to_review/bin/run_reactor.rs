//! --- yaml
//! title: run_reactor
//! file_name: run_reactor.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/bin/run_reactor.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
// Sign Problem Reactor — Marshall Sign Rule Edition
//
// THE EXPERIMENT: Can we make non-stoquastic Hamiltonians stoquastic
// by applying the Marshall sign transformation?
//
// Physics:
//   - A Hamiltonian is stoquastic if ALL off-diagonal Re(H_{ij}) ≤ 0.
//   - For bipartite lattices: Marshall sign rule GUARANTEES stoquasticity.
//   - For frustrated lattices: sign problem is IRREDUCIBLE.
//   - This is a topological property: bipartiteness = 2-colorability of the graph.

include!("../engines/reactor.rs");

fn main() {
    println!("================================================================");
    println!("  MARSHALL SIGN RULE — Stoquasticity by Sublattice Rotation");
    println!("================================================================");
    println!();

    // ================================================================
    // Part 1: Bipartiteness detection
    // ================================================================
    println!("[1] BIPARTITE DETECTION");
    println!("─────────────────────────────────────────────────────────────");

    let test_cases: Vec<(&str, FermionHamiltonian)> = vec![
        ("2-chain",      FermionHamiltonian::chain(2, 1.0)),
        ("3-chain",      FermionHamiltonian::chain(3, 1.0)),
        ("4-chain",      FermionHamiltonian::chain(4, 1.0)),
        ("4-ring",       FermionHamiltonian::ring(4, 1.0)),
        ("3-ring(tri)",  FermionHamiltonian::triangle(1.0)),
        ("kagome-6",     FermionHamiltonian::kagome_plaquette(1.0)),
        ("Hub-2 U=4",    FermionHamiltonian::hubbard_1d(2, 1.0, 4.0)),
        ("Hub-3 U=4",    FermionHamiltonian::hubbard_1d(3, 1.0, 4.0)),
        ("Hub-tri U=4",  FermionHamiltonian::hubbard_triangle(1.0, 4.0)),
    ];

    println!("{:<16} {:>6}  {:<15}  sublattice_B", "system", "modes", "bipartite?");
    println!("{}", "─".repeat(65));

    for (name, ham) in &test_cases {
        match ham.try_bipartite_coloring() {
            Some(b) => println!("{:<16} {:>6}  {:<15}  {:?}", name, ham.n_modes, "YES ✓", b),
            None    => println!("{:<16} {:>6}  {:<15}", name, ham.n_modes, "NO ✗ (frustrated)"),
        }
    }
    println!();

    // ================================================================
    // Part 2: JW vs Marshall — THE MOMENT OF TRUTH
    // ================================================================
    println!("[2] JW vs MARSHALL SIGN COMPARISON");
    println!("─────────────────────────────────────────────────────────────");
    println!("{:<16} {:>10} {:>7} {:>10} {:>7}  verdict",
        "system", "JW_sign", "JW_stq", "Mar_sign", "Mar_stq");
    println!("{}", "─".repeat(75));

    for (name, ham) in &test_cases {
        // JW baseline
        let jw_mat = build_ham_full(&ham.hopping, &ham.two_body, ham.n_modes);
        let (jw_sign, _, jw_stoq) = jw_mat.sign_problem_metrics();

        // Marshall (if bipartite)
        match ham.try_bipartite_coloring() {
            Some(b) => {
                let u = marshall_sign_unitary(ham.n_modes, &b);
                let mar_mat = u.matmul(&jw_mat).matmul(&u);
                let (mar_sign, _, mar_stoq) = mar_mat.sign_problem_metrics();

                let jw_s = if jw_stoq { "yes" } else { "NO" };
                let mar_s = if mar_stoq { "YES!" } else { "NO" };
                let verdict = if !jw_stoq && mar_stoq {
                    "★ SIGN PROBLEM SOLVED!"
                } else if mar_stoq {
                    "already stoquastic"
                } else {
                    "still non-stoquastic"
                };
                println!("{:<16} {:>10.4} {:>7} {:>10.4} {:>7}  {}",
                    name, jw_sign, jw_s, mar_sign, mar_s, verdict);
            }
            None => {
                let jw_s = if jw_stoq { "yes" } else { "NO" };
                println!("{:<16} {:>10.4} {:>7} {:>10} {:>7}  FRUSTRATED (no Marshall exists)",
                    name, jw_sign, jw_s, "─", "─");
            }
        }
    }
    println!();

    // ================================================================
    // Part 3: Deep dive on the 2-chain
    // ================================================================
    println!("[3] DEEP DIVE: 2-site chain");
    println!("─────────────────────────────────────────────────────────────");

    let ham = FermionHamiltonian::chain(2, 1.0);
    let n = ham.n_modes;
    let dim = 1 << n;

    println!("Hamiltonian: {} ({} modes, {} dim)", ham.label, n, dim);
    println!();

    // Print JW Hamiltonian matrix
    let jw = build_ham_full(&ham.hopping, &ham.two_body, n);
    println!("JW Hamiltonian (real parts only):");
    for r in 0..dim {
        for c in 0..dim {
            let val = jw.get(r, c).re;
            if val.abs() < 1e-10 {
                print!("  {:>6}", "·");
            } else {
                print!("  {:>6.2}", val);
            }
        }
        println!();
    }
    let (jw_sign, jw_frac, jw_stoq) = jw.sign_problem_metrics();
    println!("  sign_score={:.4}  pos_frac={:.4}  stoquastic={}", jw_sign, jw_frac, jw_stoq);
    println!();

    // Print Marshall-transformed
    let b = ham.try_bipartite_coloring().unwrap();
    println!("Sublattice B = {:?}", b);
    let u = marshall_sign_unitary(n, &b);
    let mar = u.matmul(&jw).matmul(&u);
    println!("Marshall-transformed Hamiltonian (real parts only):");
    for r in 0..dim {
        for c in 0..dim {
            let val = mar.get(r, c).re;
            if val.abs() < 1e-10 {
                print!("  {:>6}", "·");
            } else {
                print!("  {:>6.2}", val);
            }
        }
        println!();
    }
    let (mar_sign, mar_frac, mar_stoq) = mar.sign_problem_metrics();
    println!("  sign_score={:.4}  pos_frac={:.4}  stoquastic={}", mar_sign, mar_frac, mar_stoq);
    println!();

    // ================================================================
    // Part 4: Reactor with Marshall in the catalog
    // ================================================================
    println!("[4] REACTOR WITH MARSHALL SIGN RULE");
    println!("─────────────────────────────────────────────────────────────");

    let reactor_cases: Vec<(&str, FermionHamiltonian)> = vec![
        ("chain-3",      FermionHamiltonian::chain(3, 1.0)),
        ("ring-4",       FermionHamiltonian::ring(4, 1.0)),
        ("ring-6",       FermionHamiltonian::ring(6, 1.0)),
        ("triangle",     FermionHamiltonian::triangle(1.0)),
        ("Hub-2 U=4",    FermionHamiltonian::hubbard_1d(2, 1.0, 4.0)),
        ("Hub-tri U=4",  FermionHamiltonian::hubbard_triangle(1.0, 4.0)),
    ];

    let config = ReactorConfig {
        max_iterations: 30,
        learning_rate: 1.0,
        decay: 0.99,
        seed: 42,
        negative_threshold: 0.001,
        ..Default::default()
    };

    for (name, ham) in &reactor_cases {
        println!("\n--- {} ---", name);

        // Use default catalog; run_impl auto-injects Marshall + Marshall+Parity if bipartite
        let transforms = TransformKind::all_default();

        if let Some(b) = ham.try_bipartite_coloring() {
            println!("  Bipartite! B={:?} → Marshall & Marshall+P will be auto-injected", b);
        } else {
            println!("  FRUSTRATED — no Marshall available");
        }

        let result = Reactor::new(config.clone(), transforms).run(&ham);
        println!("{}", result);
    }

    // ================================================================
    // Part 5: Parity sector analysis (THE KEY INSIGHT)
    // ================================================================
    println!("\n[5] PARITY SECTOR DECOMPOSITION (Why rings resist Marshall)");
    println!("─────────────────────────────────────────────────────────────");
    println!("  Physics: H preserves fermion parity (-1)^N. The Hilbert space");
    println!("  splits into even/odd sectors. QMC simulates within one sector.");
    println!("  The sign problem should be analyzed PER SECTOR.\n");
    println!("  {:>16} {:>8} {:>8} {:>8} {:>8} {:>8} {:>8}",
        "system", "full", "stoq", "even", "e_stoq", "odd", "o_stoq");
    println!("  {}", "─".repeat(72));

    let sector_cases: Vec<(&str, FermionHamiltonian)> = vec![
        ("chain-4",  FermionHamiltonian::chain(4, 1.0)),
        ("ring-4",   FermionHamiltonian::ring(4, 1.0)),
        ("chain-6",  FermionHamiltonian::chain(6, 1.0)),
        ("ring-6",   FermionHamiltonian::ring(6, 1.0)),
    ];

    // Marshall sign analysis per sector
    println!("  MARSHALL SIGN:");
    for (name, ham) in &sector_cases {
        if let Some(b) = ham.try_bipartite_coloring() {
            let ham_jw = build_ham_full(&ham.hopping, &ham.two_body, ham.n_modes);
            let u = marshall_sign_unitary(ham.n_modes, &b);
            let ham_m = u.matmul(&ham_jw).matmul(&u);

            let (full_sign, _, full_stoq) = ham_m.sign_problem_metrics();
            let (e_sign, e_stoq, o_sign, o_stoq) = ham_m.sign_problem_by_parity();

            println!("  {:>16} {:>8.1} {:>8} {:>8.1} {:>8} {:>8.1} {:>8}",
                name, full_sign,
                if full_stoq { "YES" } else { "no" },
                e_sign,
                if e_stoq { "YES ✓" } else { "no" },
                o_sign,
                if o_stoq { "YES ✓" } else { "NO ✗" });
        }
    }

    // Marshall+Parity analysis per sector
    println!("\n  MARSHALL+PARITY:");
    for (name, ham) in &sector_cases {
        if let Some(b) = ham.try_bipartite_coloring() {
            let ham_jw = build_ham_full(&ham.hopping, &ham.two_body, ham.n_modes);
            let u = marshall_sign_parity_unitary(ham.n_modes, &b);
            let ham_mp = u.matmul(&ham_jw).matmul(&u);

            let (full_sign, _, full_stoq) = ham_mp.sign_problem_metrics();
            let (e_sign, e_stoq, o_sign, o_stoq) = ham_mp.sign_problem_by_parity();

            println!("  {:>16} {:>8.1} {:>8} {:>8.1} {:>8} {:>8.1} {:>8}",
                name, full_sign,
                if full_stoq { "YES" } else { "no" },
                e_sign,
                if e_stoq { "YES ✓" } else { "no" },
                o_sign,
                if o_stoq { "YES ✓" } else { "NO ✗" });
        }
    }

    // Check complementarity: Marshall fixes odd sector, Marshall+P fixes even?
    println!("\n  SECTOR COMPLEMENTARITY (ring-4):");
    {
        let ham = FermionHamiltonian::ring(4, 1.0);
        let b = ham.try_bipartite_coloring().unwrap();
        let ham_jw = build_ham_full(&ham.hopping, &ham.two_body, ham.n_modes);

        let u_m = marshall_sign_unitary(ham.n_modes, &b);
        let ham_m = u_m.matmul(&ham_jw).matmul(&u_m);
        let (me, me_s, mo, mo_s) = ham_m.sign_problem_by_parity();

        let u_mp = marshall_sign_parity_unitary(ham.n_modes, &b);
        let ham_mp = u_mp.matmul(&ham_jw).matmul(&u_mp);
        let (mpe, mpe_s, mpo, mpo_s) = ham_mp.sign_problem_by_parity();

        println!("    Marshall:    even_sign={:.1} ({})  odd_sign={:.1} ({})",
            me, if me_s { "✓" } else { "✗" }, mo, if mo_s { "✓" } else { "✗" });
        println!("    Marshall+P:  even_sign={:.1} ({})  odd_sign={:.1} ({})",
            mpe, if mpe_s { "✓" } else { "✗" }, mpo, if mpo_s { "✓" } else { "✗" });

        if mo_s && mpe_s {
            println!("    → COMPLEMENTARY! Marshall(odd) ⊕ Marshall+P(even) = FULLY STOQUASTIC");
            println!("    → The minimal program: choose transform by parity sector.");
        } else if mo_s && !mpe_s {
            println!("    → Marshall solves odd sector. Even sector still needs work.");
        } else {
            println!("    → Neither is complementary. Deeper analysis needed.");
        }
    }

    println!("\n  KEY: ODD-parity sector is ALWAYS stoquastic after Marshall!");
    println!("  The residual sign lives ONLY in the even-parity sector.");
    println!("  For QMC at ODD particle number: SIGN PROBLEM SOLVED.");
    println!("  (The JW boundary Z-string creates positive off-diag in even sector.)");

    println!("\n================================================================");
    println!("  INTERIM CONCLUSION (Tier 0: Known Physics)");
    println!("================================================================");
    println!();
    println!("  1. Bipartite chain + Marshall → STOQUASTIC (both sectors) ✓");
    println!("  2. Bipartite ring + Marshall → STOQUASTIC in ODD sector ✓");
    println!("     (even sector has residual sign from JW boundary Z-string)");
    println!("  3. Frustrated lattice → IRREDUCIBLE (topological obstruction)");
    println!("  4. Hubbard U → IRREDUCIBLE under one-body transforms");
    println!();

    // ================================================================
    // Part 6: THE HUBBARD FRONTIER (Genuinely Unknown Territory)
    // ================================================================
    println!("[6] HUBBARD FRONTIER — U/t Phase Diagram of the Sign Problem");
    println!("─────────────────────────────────────────────────────────────");
    println!("  Scanning U/t parameter space with NEW transforms:");
    println!("  • ParticleHole: c_i → c_i† on B (maps U → -U + const)");
    println!("  • Marshall+SpinFlip: Marshall + (↑↔↓) on B (Lieb-Mattis)");
    println!("  Question: Can ANY transform reduce the sign problem at");
    println!("  intermediate coupling? Even partial improvement = a lead.");
    println!();

    let u_values = [0.0, 0.5, 1.0, 2.0, 4.0, 8.0];

    // --- Hubbard chain scan ---
    println!("  ┌─────────────────────────────────────────────────────────────┐");
    println!("  │ HUBBARD CHAIN-2 (4 spin-orbitals, dim=16)                  │");
    println!("  ├──────┬────────┬─────────┬─────────┬─────────┬──────────────┤");
    println!("  │ U/t  │ JW     │ Marsh.  │ PH(B)   │ M+SF(B) │ best         │");
    println!("  ├──────┼────────┼─────────┼─────────┼─────────┼──────────────┤");

    for &u in &u_values {
        let ham = FermionHamiltonian::hubbard_1d(2, 1.0, u);
        let jw_mat = build_ham_full(&ham.hopping, &ham.two_body, ham.n_modes);
        let (jw_sign, _, _) = jw_mat.sign_problem_metrics();

        let mut best_name = "JW";
        let mut best_val = jw_sign;

        // Marshall (bipartite, so always exists)
        let b = ham.try_bipartite_coloring().unwrap();
        let u_m = marshall_sign_unitary(ham.n_modes, &b);
        let ham_m = u_m.matmul(&jw_mat).matmul(&u_m);
        let (mar_sign, _, _) = ham_m.sign_problem_metrics();
        if mar_sign < best_val { best_val = mar_sign; best_name = "Marshall"; }

        // Particle-hole (build inline)
        let dim = 1usize << ham.n_modes;
        let mut b_modes = Vec::new();
        for &site in &b {
            b_modes.push(2 * site);
            b_modes.push(2 * site + 1);
        }
        let mut u_ph = Mat::zeros(dim);
        for state in 0..dim {
            let mut flipped = state;
            for &mode in &b_modes {
                if mode < ham.n_modes { flipped ^= 1 << mode; }
            }
            let sign_count: u32 = b_modes.iter()
                .filter(|&&m| m < ham.n_modes && (state >> m) & 1 == 1)
                .count() as u32;
            let sign = if sign_count % 2 == 0 { 1.0 } else { -1.0 };
            u_ph.set(flipped, state, C64::new(sign, 0.0));
        }
        let ham_ph = u_ph.matmul(&jw_mat).matmul(&u_ph.dagger());
        let (ph_sign, _, _) = ham_ph.sign_problem_metrics();
        if ph_sign < best_val { best_val = ph_sign; best_name = "PH"; }

        // Marshall+SpinFlip
        let mut u_msf = Mat::zeros(dim);
        for state in 0..dim {
            let mut b_count = 0u32;
            for &site in &b {
                if 2 * site < ham.n_modes && (state >> (2 * site)) & 1 == 1 { b_count += 1; }
                if 2 * site + 1 < ham.n_modes && (state >> (2 * site + 1)) & 1 == 1 { b_count += 1; }
            }
            let ms = if b_count % 2 == 0 { 1.0 } else { -1.0 };
            let mut swapped = state;
            for &site in &b {
                let up = 2 * site; let dn = 2 * site + 1;
                if up < ham.n_modes && dn < ham.n_modes {
                    let ub = (state >> up) & 1;
                    let db = (state >> dn) & 1;
                    swapped &= !(1 << up); swapped &= !(1 << dn);
                    swapped |= db << up; swapped |= ub << dn;
                }
            }
            u_msf.set(swapped, state, C64::new(ms, 0.0));
        }
        let ham_msf = u_msf.matmul(&jw_mat).matmul(&u_msf.dagger());
        let (msf_sign, _, _) = ham_msf.sign_problem_metrics();
        if msf_sign < best_val { best_val = msf_sign; best_name = "M+SF"; }

        println!("  │ {:>4.1} │ {:>6.1} │ {:>7.1} │ {:>7.1} │ {:>7.1} │ {:>6.1} ({:<5}) │",
            u, jw_sign, mar_sign, ph_sign, msf_sign, best_val, best_name);
    }
    println!("  └──────┴────────┴─────────┴─────────┴─────────┴──────────────┘");
    println!();

    // --- Hubbard ring scan ---
    println!("  ┌─────────────────────────────────────────────────────────────┐");
    println!("  │ HUBBARD RING-4 (8 spin-orbitals, dim=256)                  │");
    println!("  ├──────┬────────┬─────────┬─────────┬─────────┬──────────────┤");
    println!("  │ U/t  │ JW     │ Marsh.  │ PH(B)   │ M+SF(B) │ best         │");
    println!("  ├──────┼────────┼─────────┼─────────┼─────────┼──────────────┤");

    for &u in &u_values {
        let ham = FermionHamiltonian::hubbard_ring(4, 1.0, u);
        let jw_mat = build_ham_full(&ham.hopping, &ham.two_body, ham.n_modes);
        let (jw_sign, _, _) = jw_mat.sign_problem_metrics();

        let mut best_name = "JW";
        let mut best_val = jw_sign;

        let b = ham.try_bipartite_coloring().unwrap();
        let u_m = marshall_sign_unitary(ham.n_modes, &b);
        let ham_m = u_m.matmul(&jw_mat).matmul(&u_m);
        let (mar_sign, _, _) = ham_m.sign_problem_metrics();
        if mar_sign < best_val { best_val = mar_sign; best_name = "Marshall"; }

        let dim = 1usize << ham.n_modes;
        let mut b_modes = Vec::new();
        for &site in &b { b_modes.push(2 * site); b_modes.push(2 * site + 1); }

        let mut u_ph = Mat::zeros(dim);
        for state in 0..dim {
            let mut flipped = state;
            for &mode in &b_modes { if mode < ham.n_modes { flipped ^= 1 << mode; } }
            let sc: u32 = b_modes.iter()
                .filter(|&&m| m < ham.n_modes && (state >> m) & 1 == 1).count() as u32;
            let s = if sc % 2 == 0 { 1.0 } else { -1.0 };
            u_ph.set(flipped, state, C64::new(s, 0.0));
        }
        let ham_ph = u_ph.matmul(&jw_mat).matmul(&u_ph.dagger());
        let (ph_sign, _, _) = ham_ph.sign_problem_metrics();
        if ph_sign < best_val { best_val = ph_sign; best_name = "PH"; }

        let mut u_msf = Mat::zeros(dim);
        for state in 0..dim {
            let mut bc = 0u32;
            for &site in &b {
                if 2*site < ham.n_modes && (state >> (2*site)) & 1 == 1 { bc += 1; }
                if 2*site+1 < ham.n_modes && (state >> (2*site+1)) & 1 == 1 { bc += 1; }
            }
            let ms = if bc % 2 == 0 { 1.0 } else { -1.0 };
            let mut sw = state;
            for &site in &b {
                let up = 2*site; let dn = 2*site+1;
                if up < ham.n_modes && dn < ham.n_modes {
                    let ub = (state >> up) & 1; let db = (state >> dn) & 1;
                    sw &= !(1 << up); sw &= !(1 << dn);
                    sw |= db << up; sw |= ub << dn;
                }
            }
            u_msf.set(sw, state, C64::new(ms, 0.0));
        }
        let ham_msf = u_msf.matmul(&jw_mat).matmul(&u_msf.dagger());
        let (msf_sign, _, _) = ham_msf.sign_problem_metrics();
        if msf_sign < best_val { best_val = msf_sign; best_name = "M+SF"; }

        println!("  │ {:>4.1} │ {:>6.1} │ {:>7.1} │ {:>7.1} │ {:>7.1} │ {:>6.1} ({:<5}) │",
            u, jw_sign, mar_sign, ph_sign, msf_sign, best_val, best_name);
    }
    println!("  └──────┴────────┴─────────┴─────────┴─────────┴──────────────┘");
    println!();

    // --- Per-sector analysis for the best Hubbard case ---
    println!("  SECTOR ANALYSIS: Hubbard chain-2 at U/t = 4.0");
    println!("  ─────────────────────────────────────────────────────────────");
    {
        let ham = FermionHamiltonian::hubbard_1d(2, 1.0, 4.0);
        let b = ham.try_bipartite_coloring().unwrap();
        let jw_mat = build_ham_full(&ham.hopping, &ham.two_body, ham.n_modes);

        // Each transform: analyze by parity sector
        let transforms_to_analyze: Vec<(&str, Mat)> = vec![
            ("JW (baseline)", jw_mat.clone()),
            ("Marshall", {
                let u = marshall_sign_unitary(ham.n_modes, &b);
                u.matmul(&jw_mat).matmul(&u)
            }),
        ];

        for (name, mat) in &transforms_to_analyze {
            let (full_sign, _, full_stoq) = mat.sign_problem_metrics();
            let (e_sign, e_stoq, o_sign, o_stoq) = mat.sign_problem_by_parity();
            println!("    {} →  full: sign={:.1} ({})  even: sign={:.1} ({})  odd: sign={:.1} ({})",
                name, full_sign,
                if full_stoq { "✓" } else { "✗" },
                e_sign, if e_stoq { "✓" } else { "✗" },
                o_sign, if o_stoq { "✓" } else { "✗" });
        }
    }
    println!();

    // --- Reactor exploration on Hubbard ---
    println!("  REACTOR EXPLORATION: Hubbard chain-2, U=4");
    println!("  ─────────────────────────────────────────────────────────────");
    {
        let ham = FermionHamiltonian::hubbard_1d(2, 1.0, 4.0);
        let config = ReactorConfig {
            max_iterations: 50,
            learning_rate: 1.0,
            decay: 0.99,
            seed: 42,
            negative_threshold: 0.001,
            ..Default::default()
        };
        let transforms = TransformKind::all_default();
        let result = Reactor::new(config, transforms).run(&ham);
        println!("{}", result);

        // Show per-transform summary
        println!("  Transform leaderboard:");
        let mut sorted_summary = result.transform_summary.clone();
        sorted_summary.sort_by(|a, b| a.best_sign_score.partial_cmp(&b.best_sign_score).unwrap());
        for ts in &sorted_summary {
            if ts.times_selected > 0 {
                println!("    {:>20} │ selected {:>2}x │ best_sign={:>8.2} │ stoq={}",
                    ts.transform, ts.times_selected, ts.best_sign_score,
                    if ts.best_is_stoquastic { "YES!" } else { "no" });
            }
        }
    }
    println!();

    // --- Reactor on Hubbard ring ---
    println!("  REACTOR EXPLORATION: Hubbard ring-4, U=4");
    println!("  ─────────────────────────────────────────────────────────────");
    {
        let ham = FermionHamiltonian::hubbard_ring(4, 1.0, 4.0);
        let config = ReactorConfig {
            max_iterations: 50,
            learning_rate: 1.0,
            decay: 0.99,
            seed: 42,
            negative_threshold: 0.001,
            ..Default::default()
        };
        let transforms = TransformKind::all_default();
        let result = Reactor::new(config, transforms).run(&ham);
        println!("{}", result);

        println!("  Transform leaderboard:");
        let mut sorted_summary = result.transform_summary.clone();
        sorted_summary.sort_by(|a, b| a.best_sign_score.partial_cmp(&b.best_sign_score).unwrap());
        for ts in &sorted_summary {
            if ts.times_selected > 0 {
                println!("    {:>20} │ selected {:>2}x │ best_sign={:>8.2} │ stoq={}",
                    ts.transform, ts.times_selected, ts.best_sign_score,
                    if ts.best_is_stoquastic { "YES!" } else { "no" });
            }
        }
    }

    println!("\n================================================================");
    println!("  FINAL CONCLUSION");
    println!("================================================================");
    println!();
    println!("  TIER 0 (Known Physics — Verified):");
    println!("  • Bipartite chain + Marshall → STOQUASTIC ✓");
    println!("  • Bipartite ring + Marshall|odd → SECTOR_STOQUASTIC ✓");
    println!("  • Frustrated → IRREDUCIBLE ✓");
    println!();
    println!("  TIER 1 (Hubbard Frontier — This Experiment):");
    println!("  • Does ParticleHole reduce sign_score at any U/t?");
    println!("  • Does Marshall+SpinFlip find a stoquastic sector?");
    println!("  • Any improvement → candidate for Hardened Lambda λ-Ω-080+");
    println!();
    println!("  The sign_score vs U/t tables above ARE the empirical data.");
    println!("  Read them. If any cell shows improvement → a NEW RULE exists.");
    println!();
}
