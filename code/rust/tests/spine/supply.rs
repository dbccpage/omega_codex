//! Rung 1-2 supply and pricing tests (DER-400, DER-401, DER-402, DER-403).
//!
//! Each test is named `<node>_<theorem>` after the Lean theorem it compares
//! against (the module is named in `code/rust/src/spine/supply.rs`). The
//! tests do the quantification: they enumerate the finite class stated in
//! each comment and assert the Lean statement on it. A test named
//! `<node>_mutation_*` shows that a deliberately wrong variant of a check
//! fails. The Rust checks finite instances only; passing is evidence on the
//! enumerated cases and not a proof of the Lean statement.

use omega_codex_kernels::spine::floor::{homs, is_hom, maps, Ptd, Rel};
use omega_codex_kernels::spine::supply::{der_400, der_401, der_402, der_403};

fn preds(n: usize) -> Vec<Vec<bool>> {
    (0u32..(1 << n)).map(|bits| (0..n).map(|i| bits >> i & 1 == 1).collect()).collect()
}

fn permutations(n: usize) -> Vec<Vec<usize>> {
    maps(n, n)
        .into_iter()
        .filter(|f| (0..n).all(|v| f.contains(&v)))
        .collect()
}

/// Every setting on `1..=3` points with `ret` and `prot` each empty or full.
fn settings() -> Vec<der_400::Setting> {
    let mut out = Vec::new();
    for n in 1..=3 {
        for rel in Rel::all(n) {
            for a in 0..n {
                for b in 0..n {
                    for ret in [Rel::empty(n), Rel::full(n)] {
                        for prot in [Rel::empty(n), Rel::full(n)] {
                            out.push(der_400::Setting { rel, a, b, ret, prot });
                        }
                    }
                }
            }
        }
    }
    out
}

// ---------------------------------------------------------------------------
// DER-400  fm/lean/Math/WitnessedDifference/LocatedCellPrices.lean

/// `located_of_boolComp`, `bl_iff_located_of_a` and the four cells
/// `cell_a_bl_iff`, `cell_bs_bl_iff`, `cell_bc_bl_iff`, `cell_f_bl_iff` on
/// decidable relations: every setting on at most 3 points. Finite instances
/// only; here the cells hold because the table locates the relation.
#[test]
fn der_400_four_cells_hold_on_finite_settings() {
    for s in settings() {
        assert!(der_400::locates(&der_400::locating_table(&s.rel), &s.rel));
        assert_eq!(der_400::reading_bl(&s), der_400::reading_a(&s));
        assert!(!der_400::reading_a(&s) || der_400::reading_bl(&s));
        assert!(!der_400::reading_bs(&s) || der_400::reading_bl(&s));
        assert!(!der_400::reading_bc(&s) || der_400::reading_bl(&s));
        assert!(!der_400::reading_f(&s) || der_400::reading_bl(&s));
    }
}

/// `encO_a`, `encO_f`, `encS_bs`, `lvlR_cotrans`, `char_of_located_lvlR`,
/// `char_of_located_lvlS`: every predicate on at most 4 points.
#[test]
fn der_400_encoding_reads_the_predicate_back() {
    for n in 0..=4 {
        for p in preds(n) {
            let o = der_400::enc_o(&p);
            let s = der_400::enc_s(&p);
            assert!(der_400::reading_a(&o) && der_400::reading_f(&o));
            assert!(der_400::is_cotrans(&o.rel));
            assert!(der_400::reading_bs(&s));
            assert_eq!(der_400::read_back(&der_400::locating_table(&o.rel), n), p);
            assert_eq!(der_400::read_back(&der_400::locating_table(&s.rel), n), p);
        }
    }
}

/// `encTwo_bc`, `cell_bc_bl_em`: the two-point pricing relation is
/// cotransitive and its locating table at `(1, 0)` is the proposition.
#[test]
fn der_400_cell_bc_bl_em() {
    for p in [false, true] {
        let s = der_400::enc_two(p);
        assert!(der_400::reading_bc(&s));
        assert_eq!(der_400::locating_table(&s.rel)[1][0], p);
    }
}

/// `boolComp_uniqueChoice` on finite tables: relations from at most 3 points
/// into `Bool`. A function is returned exactly for the total single-valued
/// ones, and its graph is the relation.
#[test]
fn der_400_unique_choice_bool_finite() {
    for n in 0..=3 {
        for code in maps(n, 4) {
            let rows: Vec<[bool; 2]> = code.iter().map(|&c| [c & 1 == 1, c & 2 == 2]).collect();
            let functional = rows.iter().all(|r| r[0] != r[1]);
            match der_400::unique_choice_bool(&rows) {
                Some(f) => {
                    assert!(functional);
                    assert!((0..n).all(|x| rows[x][f[x] as usize]));
                }
                None => assert!(!functional),
            }
        }
    }
}

/// `edge_located_iff`: on at most 4 points the least relation on a pair is
/// located by the product of the two characteristic functions.
#[test]
fn der_400_edge_located_iff() {
    for n in 1..=4 {
        for a in 0..n {
            for b in 0..n {
                let f: Vec<bool> = (0..n).map(|x| x == a).collect();
                let g: Vec<bool> = (0..n).map(|y| y == b).collect();
                let table = der_400::edge_table_from_chars(&f, &g);
                assert!(der_400::locates(&table, &Rel::edge(n, a, b)));
            }
        }
    }
}

/// Wrong variants fail: reading the other bit's row does not return the
/// predicate, and a table for the converse does not locate the relation.
#[test]
fn der_400_mutation_wrong_variants_fail() {
    let p = vec![true, false];
    let o = der_400::enc_o(&p);
    let table = der_400::locating_table(&o.rel);
    let wrong_row: Vec<bool> = (0..2).map(|x| table[3][x]).collect();
    assert_ne!(wrong_row, p);
    let d2 = Rel::edge(2, 0, 1);
    assert!(!der_400::locates(&der_400::locating_table(&d2.converse()), &d2));
}

// ---------------------------------------------------------------------------
// DER-401  fm/lean/Math/WitnessedDifference/TwonessSupply.lean

/// `ne_iff_pred_separates`, `ne_iff_irrefl_related`, `ne_iff_readout`,
/// `ne_iff_bool_embeds`: every pair of every carrier of at most 3 points.
#[test]
fn der_401_five_forms_agree() {
    for n in 1..=3 {
        for a in 0..n {
            for b in 0..n {
                let ne = der_401::ne(a, b);
                assert_eq!(der_401::pred_separates(n, a, b), ne);
                assert_eq!(der_401::irrefl_related(n, a, b), ne);
                assert_eq!(der_401::readout_separates(n, a, b, 3), ne);
                assert_eq!(der_401::bool_embeds_at(n, a, b), ne);
            }
        }
    }
}

/// `floor_supply_iff_bool_embeds`, `two_iff_bool_embeds`: carriers of 0 to 3 points.
#[test]
fn der_401_floor_supply_iff_bool_embeds() {
    for n in 0..=3 {
        assert_eq!(der_401::has_floor_supply(n), der_401::bool_embeds(n));
        assert_eq!(der_401::bool_embeds(n), n >= 2);
    }
}

/// `atMostOne_image`, `atMostOne_of_onto`, `two_of_onto`: maps between
/// carriers of at most 3 points.
#[test]
fn der_401_maps_do_not_create_two() {
    for n in 0..=3 {
        for m in 0..=3 {
            for f in maps(n, m) {
                let image = der_401::image_size(&f);
                if n <= 1 {
                    assert!(image <= 1);
                }
                if image == m && m >= 2 {
                    assert!(n >= 2);
                }
            }
        }
    }
}

/// `loop_terminal`, `one_point_quotient`, `two_reflected_by_hom`: pointed
/// witnessed relations on at most 3 points collapse onto the one-point
/// reflexive object by exactly one morphism; inequality of the designated
/// points is reflected along every morphism between objects on at most 3 and
/// at most 2 points.
#[test]
fn der_401_one_point_quotient() {
    let point = Ptd::new(Rel::full(1), 0, 0).unwrap();
    assert_eq!(point.a, point.b);
    for n in 1..=3 {
        for s in Ptd::all(n) {
            assert!(is_hom(&s, &point, &der_401::collapse(n)));
            assert_eq!(homs(&s, &point).len(), 1);
            for m in 1..=2 {
                for t in Ptd::all(m) {
                    if t.a != t.b && !homs(&s, &t).is_empty() {
                        assert_ne!(s.a, s.b);
                    }
                }
            }
        }
    }
}

/// `interp_atMostOne`, `atMostOne_subtype`, `sum_two`: for a supplied sort
/// with 0 or 1 point every code of depth at most 2 names a carrier with at
/// most one point, by cardinality; the product and function counts agree
/// with explicit enumeration on small carriers; a subtype of a carrier with
/// at most one point has at most one point; the sum `1 + 1` has two.
#[test]
fn der_401_at_most_one_closure() {
    for x in 0..=1u64 {
        for c in der_401::codes(2) {
            assert!(der_401::card(&c, x) <= 1, "{c:?} over {x}");
        }
    }
    for n in 0..=3usize {
        for m in 0..=3usize {
            let arrow = der_401::Code::Arrow(Box::new(der_401::Code::Atom), Box::new(der_401::Code::Atom));
            if n == m {
                assert_eq!(der_401::card(&arrow, n as u64) as usize, maps(n, n).len());
                let prod = der_401::Code::Prod(Box::new(der_401::Code::Atom), Box::new(der_401::Code::Atom));
                assert_eq!(der_401::card(&prod, n as u64) as usize, der_402::pairs(&(0..n).collect::<Vec<_>>()).len());
            }
            assert_eq!(maps(n, m).len(), m.pow(n as u32));
        }
    }
    for n in 0..=1 {
        for p in preds(n) {
            assert!(der_401::subtype_card(&p) <= 1);
        }
    }
    assert_eq!(der_401::sum_card(1, 1), 2);
    assert_eq!(der_401::card(&der_401::Code::Atom, 2), 2);
}

/// `label_ends_irrefl_iff`, `label_ends_need_two`: up to 2 occurrences and 3 labels.
#[test]
fn der_401_label_ends_irrefl_iff() {
    for k in 0..=2 {
        for m in 1..=3 {
            for e0 in 0..m {
                for e1 in 0..m {
                    let r = der_401::label_ends(k, m, e0, e1);
                    assert_eq!(r.is_irrefl(), k == 0 || e0 != e1);
                    if k > 0 && r.is_irrefl() {
                        assert!(m >= 2);
                    }
                }
            }
        }
    }
}

/// `bool_separates_of_decidableEq`: carriers of at most 4 points.
#[test]
fn der_401_bool_separates_of_decidable_eq() {
    for n in 1..=4 {
        for a in 0..n {
            for b in 0..n {
                let f = der_401::separating_map(n, a);
                assert_eq!(f[a] != f[b], a != b);
            }
        }
    }
}

/// Wrong variants fail: without irreflexivity form 3 holds of an equal pair,
/// and a non-injective map from `Bool` exists into the one-point carrier.
#[test]
fn der_401_mutation_wrong_variants_fail() {
    assert!(Rel::all(1).any(|r| r.holds(0, 0)));
    assert!(!der_401::irrefl_related(1, 0, 0));
    assert!(!maps(2, 1).is_empty());
    assert!(!der_401::bool_embeds(1));
}

// ---------------------------------------------------------------------------
// DER-402  fm/lean/Math/WitnessedDifference/PointingExtraction.lean

/// `singleEdge_irrefl`, `firstEdge_finds`, `firstEdge_is_pointing`: every
/// relation on at most 3 points, every enumeration order of the carrier.
#[test]
fn der_402_first_edge_returns_the_pointing() {
    for n in 1..=3 {
        for r in Rel::all(n) {
            for l in permutations(n) {
                match der_402::first_edge(&r, &l) {
                    Some((x, y)) => assert!(r.holds(x, y)),
                    None => assert!(r.pairs().is_empty()),
                }
                if let Some(pointing) = der_402::single_edge(&r) {
                    assert!(r.is_irrefl());
                    assert_eq!(der_402::first_edge(&r, &l), Some(pointing));
                }
            }
        }
    }
}

/// `one_occurrence_pointing`, `one_occurrence_singleEdge_iff`: carriers of at most 4 points.
#[test]
fn der_402_one_occurrence_pointing() {
    for n in 1..=4 {
        for s in 0..n {
            for t in 0..n {
                let r = der_402::one_occurrence(n, s, t);
                assert_eq!(r.pairs(), vec![(s, t)]);
                assert_eq!(der_402::single_edge(&r).is_some(), s != t);
            }
        }
    }
}

/// `optR_singleEdge`, `getSome_spec`, `uniqueChoice_of_pointingExtraction`:
/// rows over at most 4 values. A value is returned exactly when the row has
/// one `true` entry, and it is that entry.
#[test]
fn der_402_choice_via_pointing() {
    for m in 0..=4 {
        for row in preds(m) {
            let hits: Vec<usize> = (0..m).filter(|&y| row[y]).collect();
            let expected = if hits.len() == 1 { Some(hits[0]) } else { None };
            assert_eq!(der_402::choice_via_pointing(&row), expected);
        }
    }
}

/// Wrong variant fails: without the single-edge hypothesis the search result
/// depends on the enumeration order.
#[test]
fn der_402_mutation_two_edges_depend_on_order() {
    let r = Rel::from_pairs(2, &[(0, 1), (1, 0)]);
    assert_eq!(der_402::single_edge(&r), None);
    assert_ne!(der_402::first_edge(&r, &[0, 1]), der_402::first_edge(&r, &[1, 0]));
}

// ---------------------------------------------------------------------------
// DER-403  fm/lean/Math/WitnessedDifference/HornAbovePointConverse.lean

/// Clause sets enumerated: every single clause and every unordered pair of
/// distinct clauses of the 192-clause grammar (18,528 sets). Larger sets are
/// not enumerated.
fn clause_sets() -> Vec<Vec<der_403::Clause>> {
    let all = der_403::all_clauses();
    let mut out: Vec<Vec<der_403::Clause>> = all.iter().map(|&c| vec![c]).collect();
    for i in 0..all.len() {
        for j in (i + 1)..all.len() {
            out.push(vec![all[i], all[j]]);
        }
    }
    out
}

/// Grammar size and the fixtures of DER-112 used by DER-403.
#[test]
fn der_403_grammar_and_fixtures() {
    assert_eq!(der_403::all_clauses().len(), 192);
    assert!(der_403::transfers_above_point_up_to(&[der_403::IRREFL_CLAUSE], 3));
    assert!(der_403::transfers_above_point_up_to(&[der_403::FORCES_SINGLETON], 3));
    assert!(!der_403::transfers_above_point_up_to(&[], 3));
}

/// `search_ends`, `falseCount_upd_lt`, `exists_violation`: on every
/// enumerated clause set the search stops with at most 4 entries in at most
/// 4 rounds, and it stops at a head (identity or falsum) exactly when the
/// set transfers above the point on the two-point carrier. The bound of 4
/// entries is attained.
#[test]
fn der_403_search_bound_and_outcome() {
    let point = Rel::full(1);
    let mut max_entries = 0;
    for phi in clause_sets() {
        let run = der_403::search(&phi, &point, 0, 0);
        assert!(run.entries <= 4 && run.rounds <= 4, "{phi:?}");
        max_entries = max_entries.max(run.entries);
        let transfers = der_403::transfers_above_point_up_to(&phi, 2);
        assert_eq!(run.outcome != der_403::Outcome::TableIsModel, transfers, "{phi:?}");
    }
    assert_eq!(max_entries, 4);
}

/// `transfers_above_point_imp_entails_forces_singleton` and
/// `transfers_above_point_iff_entails_forces_singleton` on finite carriers:
/// for every enumerated clause set, transfer on the two-point carrier holds
/// exactly when every model on 1, 2 and 3 points satisfies `r x x -> x = y`.
#[test]
fn der_403_converse_on_finite_carriers() {
    let all = der_403::all_clauses();
    let rels: Vec<Rel> = (1..=3).flat_map(Rel::all).collect();
    let models: Vec<Vec<bool>> = all
        .iter()
        .map(|c| rels.iter().map(|r| der_403::clause_holds(r, c)).collect())
        .collect();
    let forces: Vec<bool> = rels.iter().map(|r| der_403::clause_holds(r, &der_403::FORCES_SINGLETON)).collect();
    let check = |idx: &[usize]| {
        let phi: Vec<der_403::Clause> = idx.iter().map(|&i| all[i]).collect();
        let transfers = der_403::transfers_above_point_up_to(&phi, 2);
        let entails = (0..rels.len()).all(|k| !idx.iter().all(|&i| models[i][k]) || forces[k]);
        assert_eq!(transfers, entails, "{phi:?}");
    };
    for i in 0..all.len() {
        check(&[i]);
        for j in (i + 1)..all.len() {
            check(&[i, j]);
        }
    }
}

/// `atom_transfer`, `below_upd`, `one_round`: for every enumerated clause
/// set, every model on at most 2 points and every `x`, `y` with `r x x`, the
/// tables of the search stay below the model, the search never stops at
/// falsum, and when it stops at the identity head `x = y`.
#[test]
fn der_403_tables_stay_below_models() {
    let rels: Vec<Rel> = (1..=2).flat_map(Rel::all).collect();
    for phi in clause_sets() {
        for r in &rels {
            if !der_403::holds(r, &phi) {
                continue;
            }
            for x in 0..r.n() {
                if !r.holds(x, x) {
                    continue;
                }
                for y in 0..r.n() {
                    let run = der_403::search(&phi, r, x, y);
                    assert!(run.below, "{phi:?}");
                    assert_ne!(run.outcome, der_403::Outcome::Absurd, "{phi:?}");
                    if run.outcome == der_403::Outcome::Equal {
                        assert_eq!(x, y, "{phi:?}");
                    }
                }
            }
        }
    }
}

/// Wrong variant fails: "transfers above the point exactly when some clause
/// has head falsum" (the statement for pure sets, DER-112) is false once the
/// identity atom is allowed.
#[test]
fn der_403_mutation_falsum_criterion_fails_with_identity() {
    let phi = [der_403::FORCES_SINGLETON];
    assert!(der_403::transfers_above_point_up_to(&phi, 3));
    assert!(phi.iter().all(|c| c.head != der_403::FALSUM));
    assert_eq!(der_403::search(&phi, &Rel::full(1), 0, 0).outcome, der_403::Outcome::Equal);
}
