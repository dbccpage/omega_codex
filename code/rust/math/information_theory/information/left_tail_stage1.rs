//! DER-14100, DER-14101, and DER-14102. Stage 1 finite censuses for the R1 floor
//! comparison class `C_left_tail`, one-point carrier-former closure (`OWE-201`),
//! and `Z/2`-equivariant fibre selector separation (`OWE-200`).
//!
//! Lean modules mirrored:
//! - `WitnessedDifference.LeftTailMinimality`
//!   (`fm/lean/WitnessedDifference/LeftTailMinimality.lean`)
//! - `WitnessedDifference.FormerTwonessBoundary`
//!   (`fm/lean/Math/WitnessedDifference/FormerTwonessBoundary.lean`)
//! - `WitnessedDifference.ChoicePrinciplePrices`
//!   (`fm/lean/Math/WitnessedDifference/ChoicePrinciplePrices.lean`)
//!
//! Legacy source: none. Integers only, zero floats, 100% checked arithmetic and
//! `try_from` conversions returning [`Refused`]. Finite censuses check bounded
//! models and countermodels; they are an executable mirror on declared bounds,
//! not a replacement for the Lean core statements.

/// Typed refusal returned whenever an integer operation overflows, a cast leaves
/// its target width, a bounded census parameter exceeds its declared cap, or a
/// finite model input violates structural arity invariants.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refused {
    Overflow { op: &'static str },
    DomainBound { param: &'static str, given: usize, max: usize },
    InvalidModel { reason: &'static str },
}

/// Checked `usize` addition with explicit refusal tag.
pub fn ck_add(a: usize, b: usize, op: &'static str) -> Result<usize, Refused> {
    a.checked_add(b).ok_or(Refused::Overflow { op })
}

/// Checked `usize` subtraction with explicit refusal tag.
pub fn ck_sub(a: usize, b: usize, op: &'static str) -> Result<usize, Refused> {
    a.checked_sub(b).ok_or(Refused::Overflow { op })
}

/// Checked `usize` multiplication with explicit refusal tag.
pub fn ck_mul(a: usize, b: usize, op: &'static str) -> Result<usize, Refused> {
    a.checked_mul(b).ok_or(Refused::Overflow { op })
}

/// Checked `usize` division with explicit refusal tag.
pub fn ck_div(a: usize, b: usize, op: &'static str) -> Result<usize, Refused> {
    a.checked_div(b).ok_or(Refused::Overflow { op })
}

/// Checked `usize` remainder with explicit refusal tag.
pub fn ck_rem(a: usize, b: usize, op: &'static str) -> Result<usize, Refused> {
    a.checked_rem(b).ok_or(Refused::Overflow { op })
}

/// Checked `usize` exponentiation with explicit refusal tag.
pub fn ck_pow(base: usize, exp: u32, op: &'static str) -> Result<usize, Refused> {
    base.checked_pow(exp).ok_or(Refused::Overflow { op })
}

/// Checked `usize -> u32` conversion with explicit refusal tag.
pub fn ck_u32(val: usize, op: &'static str) -> Result<u32, Refused> {
    u32::try_from(val).map_err(|_| Refused::Overflow { op })
}

/// Checked `u32 -> usize` conversion with explicit refusal tag.
pub fn ck_usize_from_u32(val: u32, op: &'static str) -> Result<usize, Refused> {
    usize::try_from(val).map_err(|_| Refused::Overflow { op })
}

/// Checked `i64` addition with explicit refusal tag.
pub fn ck_add_i64(a: i64, b: i64, op: &'static str) -> Result<i64, Refused> {
    a.checked_add(b).ok_or(Refused::Overflow { op })
}

/// Checked `i64` negation with explicit refusal tag.
pub fn ck_neg_i64(a: i64, op: &'static str) -> Result<i64, Refused> {
    a.checked_neg().ok_or(Refused::Overflow { op })
}

/// Checked `usize -> i64` conversion with explicit refusal tag.
pub fn ck_i64_from_usize(val: usize, op: &'static str) -> Result<i64, Refused> {
    i64::try_from(val).map_err(|_| Refused::Overflow { op })
}

/// Checked `u32` left shift with explicit refusal tag (rejecting both shift-width
/// overflow and nonzero high-bit truncation).
pub fn ck_shl_u32(val: u32, shift: u32, op: &'static str) -> Result<u32, Refused> {
    if shift >= u32::BITS || (val != 0 && shift > val.leading_zeros()) {
        return Err(Refused::Overflow { op });
    }
    val.checked_shl(shift).ok_or(Refused::Overflow { op })
}

/// Checked `u32` right shift with explicit refusal tag.
pub fn ck_shr_u32(val: u32, shift: u32, op: &'static str) -> Result<u32, Refused> {
    val.checked_shr(shift).ok_or(Refused::Overflow { op })
}

fn slice_ref<'a, T>(xs: &'a [T], idx: usize, reason: &'static str) -> Result<&'a T, Refused> {
    xs.get(idx).ok_or(Refused::InvalidModel { reason })
}

fn slice_mut<'a, T>(xs: &'a mut [T], idx: usize, reason: &'static str) -> Result<&'a mut T, Refused> {
    xs.get_mut(idx).ok_or(Refused::InvalidModel { reason })
}

fn matrix_entry(table: &[Vec<bool>], x: usize, y: usize) -> Result<bool, Refused> {
    let row = slice_ref(table, x, "matrix row out of bounds")?;
    let cell = slice_ref(row, y, "matrix col out of bounds")?;
    Ok(*cell)
}

fn set_matrix_entry(table: &mut [Vec<bool>], x: usize, y: usize, val: bool) -> Result<(), Refused> {
    let row = slice_mut(table, x, "matrix row mut out of bounds")?;
    let cell = slice_mut(row, y, "matrix col mut out of bounds")?;
    *cell = val;
    Ok(())
}

fn validate_square_table(table: &[Vec<bool>], reason: &'static str) -> Result<usize, Refused> {
    let n = table.len();
    for row in table {
        if row.len() != n {
            return Err(Refused::InvalidModel { reason });
        }
    }
    Ok(n)
}

/// Enumerate all maps `{0..domain-1} -> {0..codomain-1}` using checked arithmetic.
pub fn all_maps(domain: usize, codomain: usize) -> Result<Vec<Vec<usize>>, Refused> {
    if domain > 6 {
        return Err(Refused::DomainBound { param: "domain", given: domain, max: 6 });
    }
    if codomain > 6 {
        return Err(Refused::DomainBound { param: "codomain", given: codomain, max: 6 });
    }
    if domain == 0 {
        return Ok(vec![Vec::new()]);
    }
    if codomain == 0 {
        return Ok(Vec::new());
    }
    let dom_u32 = ck_u32(domain, "all_maps domain u32")?;
    let total = ck_pow(codomain, dom_u32, "all_maps total")?;
    let mut out = Vec::with_capacity(total);
    for code in 0..total {
        let mut rem = code;
        let mut map = Vec::with_capacity(domain);
        for _ in 0..domain {
            let digit = ck_rem(rem, codomain, "all_maps digit")?;
            rem = ck_div(rem, codomain, "all_maps quotient")?;
            map.push(digit);
        }
        out.push(map);
    }
    Ok(out)
}

/// Enumerate all symmetric irreflexive binary tables on `{0..n-1}`.
pub fn all_symm_irrefl_tables(n: usize) -> Result<Vec<Vec<Vec<bool>>>, Refused> {
    if n > 4 {
        return Err(Refused::DomainBound { param: "n", given: n, max: 4 });
    }
    let mut off_diag_pairs: Vec<(usize, usize)> = Vec::new();
    for x in 0..n {
        let start = ck_add(x, 1, "off_diag start")?;
        for y in start..n {
            off_diag_pairs.push((x, y));
        }
    }
    let pair_count = ck_u32(off_diag_pairs.len(), "off_diag pair_count")?;
    let total = ck_pow(2, pair_count, "symm_irrefl total")?;
    let mut tables = Vec::with_capacity(total);
    for mask in 0..total {
        let mask_u32 = ck_u32(mask, "symm_irrefl mask")?;
        let mut table = vec![vec![false; n]; n];
        for (bit_idx, &(x, y)) in off_diag_pairs.iter().enumerate() {
            let bit_u32 = ck_u32(bit_idx, "symm_irrefl bit_idx")?;
            let shifted = ck_shr_u32(mask_u32, bit_u32, "symm_irrefl shr")?;
            let active = (shifted & 1) == 1;
            if active {
                set_matrix_entry(&mut table, x, y, true)?;
                set_matrix_entry(&mut table, y, x, true)?;
            }
        }
        tables.push(table);
    }
    Ok(tables)
}

// ============================================================================
// Candidate 1 (`C_apart`, n = 0..=4): witnessed apartness vs `Ends` (`U0`)
// ============================================================================

/// Exact counts at carrier size `n` for Candidate 1 (`C_apart`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ApartCensusRow {
    pub n: usize,
    pub total_tables: usize,
    pub total_swaps: usize,
    pub total_table_swap_pairs: usize,
    /// Endomaps `swap` satisfying `Ends` (`invol`, `free`, `oneOrbit`).
    pub ends_swaps: usize,
    /// Pairs `(apart, swap)` where `Ends(swap)` holds and `apart(x, y) <=> y == swap(x)`.
    pub ends_table_swap_pairs: usize,
    /// Pairs `(apart, swap)` satisfying `W0Prop` (`apartSwap`, `returnSame`, `oneOrbit`).
    pub w0_prop_pairs: usize,
    /// Pairs `(apart, swap)` satisfying `W0Prop` plus cotransitivity of `apart`.
    pub w0_prop_cotrans_pairs: usize,
    /// Pairs `(apart, swap)` satisfying `W0Prop` plus `Tight` (`!apart(x, y) -> x == y`).
    pub w0_prop_tight_pairs: usize,
    /// Symmetric irreflexive tables `apart` admitting a `W0Type` witness `(a, b)`.
    pub w0_type_tables: usize,
    /// Pointed witnesses `(apart, a, b)` satisfying `W0Type`.
    pub w0_type_pointed_models: usize,
    /// Pairs `(apart, swap)` where `apart` admits `W0Type` and `swap` satisfies `W0Prop`.
    pub w0_type_swap_pairs: usize,
    /// Negative control: cotransitive tables with `>= 3` sameness fibres that satisfy
    /// either `W0Prop` (for some `swap`) or `W0Type`. Expected `0` for every `n`.
    pub three_or_more_fibre_models: usize,
}

/// Check `Ends` (`U0`) on an endomap `swap : {0..n-1} -> {0..n-1}`.
pub fn is_ends_swap(swap: &[usize]) -> Result<bool, Refused> {
    let n = swap.len();
    for x in 0..n {
        let sx = *slice_ref(swap, x, "is_ends_swap sx")?;
        if sx >= n || sx == x {
            return Ok(false);
        }
        let ssx = *slice_ref(swap, sx, "is_ends_swap ssx")?;
        if ssx != x {
            return Ok(false);
        }
    }
    for a in 0..n {
        let sa = *slice_ref(swap, a, "is_ends_swap sa")?;
        let mut covers = true;
        for x in 0..n {
            if x != a && x != sa {
                covers = false;
                break;
            }
        }
        if covers {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Check `Cotrans` (`apart(x, y) -> apart(x, z) || apart(z, y)`) on a binary table.
pub fn is_cotransitive(apart: &[Vec<bool>]) -> Result<bool, Refused> {
    let n = validate_square_table(apart, "apart table must be square in is_cotransitive")?;
    for x in 0..n {
        for y in 0..n {
            if matrix_entry(apart, x, y)? {
                for z in 0..n {
                    let xz = matrix_entry(apart, x, z)?;
                    let zy = matrix_entry(apart, z, y)?;
                    if !xz && !zy {
                        return Ok(false);
                    }
                }
            }
        }
    }
    Ok(true)
}

/// Check `Tight` (`!apart(x, y) -> x == y`) on a binary table.
pub fn is_tight(apart: &[Vec<bool>]) -> Result<bool, Refused> {
    let n = validate_square_table(apart, "apart table must be square in is_tight")?;
    for x in 0..n {
        for y in 0..n {
            if !matrix_entry(apart, x, y)? && x != y {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// Check `TypeApart` (`irrefl` and `symm`) on a square binary table.
pub fn is_symm_irrefl(apart: &[Vec<bool>]) -> Result<bool, Refused> {
    let n = validate_square_table(apart, "apart table must be square in is_symm_irrefl")?;
    for x in 0..n {
        if matrix_entry(apart, x, x)? {
            return Ok(false);
        }
        for y in 0..n {
            if matrix_entry(apart, x, y)? != matrix_entry(apart, y, x)? {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// Count equivalence classes of `same(x, y) := !apart(x, y)` when `apart` is a
/// symmetric, irreflexive, cotransitive apartness relation.
pub fn count_same_fibres(apart: &[Vec<bool>]) -> Result<usize, Refused> {
    let n = validate_square_table(apart, "apart table must be square in count_same_fibres")?;
    if !is_symm_irrefl(apart)? || !is_cotransitive(apart)? {
        return Err(Refused::InvalidModel {
            reason: "count_same_fibres requires symmetric irreflexive cotransitive apart table",
        });
    }
    let mut visited = vec![false; n];
    let mut fibres: usize = 0;
    for x in 0..n {
        if *slice_ref(&visited, x, "count_same_fibres visited x")? {
            continue;
        }
        fibres = ck_add(fibres, 1, "count_same_fibres inc")?;
        for y in 0..n {
            if !matrix_entry(apart, x, y)? {
                *slice_mut(&mut visited, y, "count_same_fibres mark y")? = true;
            }
        }
    }
    Ok(fibres)
}

/// Check `W0Prop` (`TypeApart` + `apartSwap`, `returnSame`, `oneOrbit`) on `(apart, swap)`.
pub fn is_w0_prop(apart: &[Vec<bool>], swap: &[usize]) -> Result<bool, Refused> {
    let n = validate_square_table(apart, "apart table must be square in is_w0_prop")?;
    if swap.len() != n {
        return Err(Refused::InvalidModel { reason: "swap length mismatch in is_w0_prop" });
    }
    for x in 0..n {
        let sx = *slice_ref(swap, x, "is_w0_prop sx")?;
        if sx >= n {
            return Err(Refused::InvalidModel { reason: "swap target out of range" });
        }
    }
    if !is_symm_irrefl(apart)? {
        return Ok(false);
    }
    for x in 0..n {
        let sx = *slice_ref(swap, x, "is_w0_prop sx")?;
        if !matrix_entry(apart, x, sx)? {
            return Ok(false);
        }
        let ssx = *slice_ref(swap, sx, "is_w0_prop ssx")?;
        if matrix_entry(apart, ssx, x)? {
            return Ok(false);
        }
    }
    for a in 0..n {
        let sa = *slice_ref(swap, a, "is_w0_prop sa")?;
        let mut covers = true;
        for x in 0..n {
            let same_a = !matrix_entry(apart, x, a)?;
            let same_sa = !matrix_entry(apart, x, sa)?;
            if !same_a && !same_sa {
                covers = false;
                break;
            }
        }
        if covers {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Count pointed pairs `(a, b)` making `(apart, a, b)` a `W0Type` model:
/// `TypeApart(apart)`, `apart(a, b)`, `Cotrans(apart)`, and
/// `twoFibre: forall z, !(apart(a, z) && apart(z, b))`.
pub fn count_w0_type_pointed(apart: &[Vec<bool>]) -> Result<usize, Refused> {
    let n = validate_square_table(apart, "apart table must be square in count_w0_type_pointed")?;
    if !is_symm_irrefl(apart)? || !is_cotransitive(apart)? {
        return Ok(0);
    }
    let mut count: usize = 0;
    for a in 0..n {
        for b in 0..n {
            if !matrix_entry(apart, a, b)? {
                continue;
            }
            let mut two_fibre_ok = true;
            for z in 0..n {
                if matrix_entry(apart, a, z)? && matrix_entry(apart, z, b)? {
                    two_fibre_ok = false;
                    break;
                }
            }
            if two_fibre_ok {
                count = ck_add(count, 1, "count_w0_type_pointed inc")?;
            }
        }
    }
    Ok(count)
}

/// Induce the canonical `Bool` readout `read : {0..n-1} -> bool` from a `W0Type`
/// pointed witness `(apart, a, b)` via cotransitivity (`false` on `a`'s fibre,
/// `true` on `b`'s fibre).
pub fn w0_type_bool_readout(apart: &[Vec<bool>], a: usize, b: usize) -> Result<Vec<bool>, Refused> {
    let n = validate_square_table(apart, "apart table must be square in w0_type_bool_readout")?;
    if a >= n || b >= n {
        return Err(Refused::InvalidModel { reason: "w0_type_bool_readout endpoint out of bounds" });
    }
    if !is_symm_irrefl(apart)? || !matrix_entry(apart, a, b)? || !is_cotransitive(apart)? {
        return Err(Refused::InvalidModel { reason: "w0_type_bool_readout requires cotransitive apart(a, b)" });
    }
    let mut out = Vec::with_capacity(n);
    for z in 0..n {
        let az = matrix_entry(apart, a, z)?;
        let zb = matrix_entry(apart, z, b)?;
        if az && zb {
            return Err(Refused::InvalidModel { reason: "w0_type_bool_readout violates twoFibre" });
        }
        if !az && !zb {
            return Err(Refused::InvalidModel { reason: "w0_type_bool_readout violates cotransitivity" });
        }
        out.push(az);
    }
    Ok(out)
}

/// Run the exhaustive Candidate 1 (`C_apart`) census at carrier size `n` (`0..=4`).
pub fn apart_census_at(n: usize) -> Result<ApartCensusRow, Refused> {
    if n > 4 {
        return Err(Refused::DomainBound { param: "n", given: n, max: 4 });
    }
    let tables = all_symm_irrefl_tables(n)?;
    let swaps = all_maps(n, n)?;
    let total_tables = tables.len();
    let total_swaps = swaps.len();
    let total_table_swap_pairs = ck_mul(total_tables, total_swaps, "apart total_table_swap_pairs")?;

    let mut ends_swaps: usize = 0;
    let mut ends_flags = Vec::with_capacity(total_swaps);
    for swap in &swaps {
        let ok = is_ends_swap(swap)?;
        ends_flags.push(ok);
        if ok {
            ends_swaps = ck_add(ends_swaps, 1, "apart ends_swaps")?;
        }
    }

    let mut ends_table_swap_pairs: usize = 0;
    let mut w0_prop_pairs: usize = 0;
    let mut w0_prop_cotrans_pairs: usize = 0;
    let mut w0_prop_tight_pairs: usize = 0;
    let mut w0_type_tables: usize = 0;
    let mut w0_type_pointed_models: usize = 0;
    let mut w0_type_swap_pairs: usize = 0;
    let mut three_or_more_fibre_models: usize = 0;

    for apart in &tables {
        let cotrans = is_cotransitive(apart)?;
        let tight = is_tight(apart)?;
        let pointed = count_w0_type_pointed(apart)?;
        let has_w0_type = pointed > 0;
        if has_w0_type {
            w0_type_tables = ck_add(w0_type_tables, 1, "apart w0_type_tables")?;
            w0_type_pointed_models = ck_add(w0_type_pointed_models, pointed, "apart w0_type_pointed")?;
        }
        let fibres = if cotrans { count_same_fibres(apart)? } else { 0 };

        let mut any_w0_prop_on_table = false;
        for (s_idx, swap) in swaps.iter().enumerate() {
            let ends_ok = *slice_ref(&ends_flags, s_idx, "apart ends_flags")?;
            if ends_ok {
                let mut matches_graph = true;
                for x in 0..n {
                    let sx = *slice_ref(swap, x, "apart matches_graph sx")?;
                    for y in 0..n {
                        if matrix_entry(apart, x, y)? != (y == sx) {
                            matches_graph = false;
                            break;
                        }
                    }
                    if !matches_graph {
                        break;
                    }
                }
                if matches_graph {
                    ends_table_swap_pairs = ck_add(ends_table_swap_pairs, 1, "apart ends_table_swap_pairs")?;
                }
            }
            if is_w0_prop(apart, swap)? {
                any_w0_prop_on_table = true;
                w0_prop_pairs = ck_add(w0_prop_pairs, 1, "apart w0_prop_pairs")?;
                if cotrans {
                    w0_prop_cotrans_pairs = ck_add(w0_prop_cotrans_pairs, 1, "apart w0_prop_cotrans_pairs")?;
                }
                if tight {
                    w0_prop_tight_pairs = ck_add(w0_prop_tight_pairs, 1, "apart w0_prop_tight_pairs")?;
                }
                if has_w0_type {
                    w0_type_swap_pairs = ck_add(w0_type_swap_pairs, 1, "apart w0_type_swap_pairs")?;
                }
            }
        }
        if cotrans && fibres >= 3 && (any_w0_prop_on_table || has_w0_type) {
            three_or_more_fibre_models = ck_add(three_or_more_fibre_models, 1, "apart three_or_more_fibre_models")?;
        }
    }

    Ok(ApartCensusRow {
        n,
        total_tables,
        total_swaps,
        total_table_swap_pairs,
        ends_swaps,
        ends_table_swap_pairs,
        w0_prop_pairs,
        w0_prop_cotrans_pairs,
        w0_prop_tight_pairs,
        w0_type_tables,
        w0_type_pointed_models,
        w0_type_swap_pairs,
        three_or_more_fibre_models,
    })
}

/// Run Candidate 1 (`C_apart`) census across `n = 0..=4`.
pub fn apart_census_all() -> Result<Vec<ApartCensusRow>, Refused> {
    let mut rows = Vec::with_capacity(5);
    for n in 0..=4 {
        rows.push(apart_census_at(n)?);
    }
    Ok(rows)
}

// ============================================================================
// Candidate 2 (`C_partner`, n = 0..=4): symmetric partner relation vs involution
// ============================================================================

/// Exact counts at carrier size `n` for Candidate 2 (`C_partner`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PartnerCensusRow {
    pub n: usize,
    /// Total binary relations on `{0..n-1}` (`2^(n^2)`).
    pub total_relations: usize,
    /// Symmetric irreflexive relations (`2^(n(n-1)/2)`).
    pub symm_irrefl_relations: usize,
    /// Symmetric irreflexive total relations (`forall x, exists y, partner(x, y)`).
    pub symm_irrefl_total: usize,
    /// `RelPartner`: symmetric, irreflexive, total, and 1-step star-covered from some `a`.
    pub rel_partner_one_step: usize,
    /// Symmetric, irreflexive, total, and 2-step connected single-component from some `a`.
    pub rel_partner_two_step_connected: usize,
    /// Symmetric, irreflexive, total, and `PartnerUnique` (functional free involutions, any orbit count).
    pub functional_involutions_any_orbit: usize,
    /// Single-orbit functional involutions (`RelPartner` + `PartnerUnique`).
    pub unique_single_orbit: usize,
    /// Count of `K_{1,2}` star countermodels (nonzero at `n = 3`: `3`).
    pub k12_star_models: usize,
    /// Count of `K_{2,2}` regular non-functional countermodels (nonzero at `n = 4`: `3`).
    pub k22_bipartite_models: usize,
    /// Count of `K_4` all-off-diagonal countermodels (nonzero at `n = 4`: `1`).
    pub k4_complete_models: usize,
}

fn partner_degrees(rel: &[Vec<bool>]) -> Result<Vec<usize>, Refused> {
    let n = rel.len();
    let mut degs = Vec::with_capacity(n);
    for x in 0..n {
        let mut d: usize = 0;
        for y in 0..n {
            if matrix_entry(rel, x, y)? {
                d = ck_add(d, 1, "partner_degrees inc")?;
            }
        }
        degs.push(d);
    }
    Ok(degs)
}

/// Run the exhaustive Candidate 2 (`C_partner`) census over all `2^(n^2)` binary relations at `n` (`0..=4`).
pub fn partner_census_at(n: usize) -> Result<PartnerCensusRow, Refused> {
    if n > 4 {
        return Err(Refused::DomainBound { param: "n", given: n, max: 4 });
    }
    let cells = ck_mul(n, n, "partner cells")?;
    let cells_u32 = ck_u32(cells, "partner cells u32")?;
    let total_relations = ck_pow(2, cells_u32, "partner total_relations")?;

    let mut symm_irrefl_relations: usize = 0;
    let mut symm_irrefl_total: usize = 0;
    let mut rel_partner_one_step: usize = 0;
    let mut rel_partner_two_step_connected: usize = 0;
    let mut functional_involutions_any_orbit: usize = 0;
    let mut unique_single_orbit: usize = 0;
    let mut k12_star_models: usize = 0;
    let mut k22_bipartite_models: usize = 0;
    let mut k4_complete_models: usize = 0;

    for mask in 0..total_relations {
        let mask_u32 = ck_u32(mask, "partner mask u32")?;
        let mut rel = vec![vec![false; n]; n];
        for x in 0..n {
            let row_base = ck_mul(x, n, "partner row_base")?;
            for y in 0..n {
                let bit_pos = ck_add(row_base, y, "partner bit_pos")?;
                let bit_u32 = ck_u32(bit_pos, "partner bit_u32")?;
                let shifted = ck_shr_u32(mask_u32, bit_u32, "partner shr")?;
                if (shifted & 1) == 1 {
                    set_matrix_entry(&mut rel, x, y, true)?;
                }
            }
        }

        let mut symm_irrefl = true;
        for x in 0..n {
            if matrix_entry(&rel, x, x)? {
                symm_irrefl = false;
                break;
            }
            for y in 0..n {
                if matrix_entry(&rel, x, y)? != matrix_entry(&rel, y, x)? {
                    symm_irrefl = false;
                    break;
                }
            }
            if !symm_irrefl {
                break;
            }
        }
        if !symm_irrefl {
            continue;
        }
        symm_irrefl_relations = ck_add(symm_irrefl_relations, 1, "partner symm_irrefl_relations")?;

        let degs = partner_degrees(&rel)?;
        let is_total = degs.iter().all(|&d| d >= 1);
        if !is_total {
            continue;
        }
        symm_irrefl_total = ck_add(symm_irrefl_total, 1, "partner symm_irrefl_total")?;

        let is_unique = degs.iter().all(|&d| d == 1);
        if is_unique {
            functional_involutions_any_orbit =
                ck_add(functional_involutions_any_orbit, 1, "partner functional_involutions")?;
        }

        let mut one_step = false;
        for a in 0..n {
            let mut covers = true;
            for x in 0..n {
                if x != a && !matrix_entry(&rel, a, x)? {
                    covers = false;
                    break;
                }
            }
            if covers {
                one_step = true;
                break;
            }
        }
        if one_step {
            rel_partner_one_step = ck_add(rel_partner_one_step, 1, "partner one_step")?;
        }

        let mut two_step = false;
        for a in 0..n {
            let mut covers = true;
            for x in 0..n {
                if x == a || matrix_entry(&rel, a, x)? {
                    continue;
                }
                let mut hop = false;
                for y in 0..n {
                    if matrix_entry(&rel, a, y)? && matrix_entry(&rel, y, x)? {
                        hop = true;
                        break;
                    }
                }
                if !hop {
                    covers = false;
                    break;
                }
            }
            if covers {
                two_step = true;
                break;
            }
        }
        if two_step {
            rel_partner_two_step_connected =
                ck_add(rel_partner_two_step_connected, 1, "partner two_step")?;
        }

        if is_unique && (one_step || two_step) {
            unique_single_orbit = ck_add(unique_single_orbit, 1, "partner unique_single_orbit")?;
        }

        if n == 3 {
            let mut sorted_degs = degs.clone();
            sorted_degs.sort_unstable();
            if sorted_degs == [1, 1, 2] {
                k12_star_models = ck_add(k12_star_models, 1, "partner k12")?;
            }
        }
        if n == 4 {
            if degs.iter().all(|&d| d == 2) && two_step {
                k22_bipartite_models = ck_add(k22_bipartite_models, 1, "partner k22")?;
            }
            if degs.iter().all(|&d| d == 3) {
                k4_complete_models = ck_add(k4_complete_models, 1, "partner k4")?;
            }
        }
    }

    Ok(PartnerCensusRow {
        n,
        total_relations,
        symm_irrefl_relations,
        symm_irrefl_total,
        rel_partner_one_step,
        rel_partner_two_step_connected,
        functional_involutions_any_orbit,
        unique_single_orbit,
        k12_star_models,
        k22_bipartite_models,
        k4_complete_models,
    })
}

/// Run Candidate 2 (`C_partner`) census across `n = 0..=4`.
pub fn partner_census_all() -> Result<Vec<PartnerCensusRow>, Refused> {
    let mut rows = Vec::with_capacity(5);
    for n in 0..=4 {
        rows.push(partner_census_at(n)?);
    }
    Ok(rows)
}

// ============================================================================
// Candidate 3 (`C_descent`, C_2..C_4): local two-place descent & cycle holonomy
// ============================================================================

/// Summary of global section counts across all `2^k` link-flip assignments on cycle `C_k`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CycleDescentSummary {
    pub cycle_len: usize,
    pub total_flip_assignments: usize,
    pub even_parity_assignments: usize,
    pub odd_parity_assignments: usize,
    pub two_section_assignments: usize,
    pub zero_section_assignments: usize,
    /// Whether every assignment satisfies `(global_sections == 2) <=> !odd_parity`
    /// and `(global_sections == 0) <=> odd_parity`, with the two sections swapped by
    /// vertexwise negation.
    pub parity_exact_match: bool,
}

/// Count compatible global sections `s : {0..k-1} -> bool` for a link-flip vector `flips` on `C_k`.
pub fn cycle_global_sections(flips: &[bool]) -> Result<Vec<Vec<bool>>, Refused> {
    let k = flips.len();
    if k < 2 {
        return Err(Refused::InvalidModel { reason: "cycle_global_sections requires cycle_len >= 2" });
    }
    if k > 8 {
        return Err(Refused::DomainBound { param: "cycle_len", given: k, max: 8 });
    }
    let k_u32 = ck_u32(k, "cycle_global_sections k u32")?;
    let total_sections = ck_pow(2, k_u32, "cycle_global_sections 2^k")?;
    let mut valid = Vec::new();
    for mask in 0..total_sections {
        let mask_u32 = ck_u32(mask, "cycle_global_sections mask u32")?;
        let mut sec = Vec::with_capacity(k);
        for v in 0..k {
            let v_u32 = ck_u32(v, "cycle_global_sections v u32")?;
            let shifted = ck_shr_u32(mask_u32, v_u32, "cycle_global_sections shr")?;
            sec.push((shifted & 1) == 1);
        }
        let mut compatible = true;
        for l in 0..k {
            let next_l = ck_rem(ck_add(l, 1, "cycle next vertex")?, k, "cycle next vertex mod k")?;
            let sv = *slice_ref(&sec, l, "cycle sec[l]")?;
            let sn = *slice_ref(&sec, next_l, "cycle sec[next_l]")?;
            let flip = *slice_ref(flips, l, "cycle flips[l]")?;
            let transported = sv ^ flip;
            if transported != sn {
                compatible = false;
                break;
            }
        }
        if compatible {
            valid.push(sec);
        }
    }
    Ok(valid)
}

/// Exhaustively check link-flip holonomy vs global sections on cycle `C_k` (`2 <= k <= 8`).
pub fn cycle_descent_census(cycle_len: usize) -> Result<CycleDescentSummary, Refused> {
    if cycle_len < 2 {
        return Err(Refused::InvalidModel { reason: "cycle_len must be at least 2" });
    }
    if cycle_len > 8 {
        return Err(Refused::DomainBound { param: "cycle_len", given: cycle_len, max: 8 });
    }
    let k_u32 = ck_u32(cycle_len, "cycle_descent_census k u32")?;
    let total_flip_assignments = ck_pow(2, k_u32, "cycle_descent_census 2^k")?;

    let mut even_parity_assignments: usize = 0;
    let mut odd_parity_assignments: usize = 0;
    let mut two_section_assignments: usize = 0;
    let mut zero_section_assignments: usize = 0;
    let mut parity_exact_match = true;

    for mask in 0..total_flip_assignments {
        let mask_u32 = ck_u32(mask, "cycle flip mask u32")?;
        let mut flips = Vec::with_capacity(cycle_len);
        let mut odd_parity = false;
        for l in 0..cycle_len {
            let l_u32 = ck_u32(l, "cycle l u32")?;
            let shifted = ck_shr_u32(mask_u32, l_u32, "cycle flip shr")?;
            let bit = (shifted & 1) == 1;
            odd_parity ^= bit;
            flips.push(bit);
        }
        if odd_parity {
            odd_parity_assignments = ck_add(odd_parity_assignments, 1, "cycle odd_parity")?;
        } else {
            even_parity_assignments = ck_add(even_parity_assignments, 1, "cycle even_parity")?;
        }

        let sections = cycle_global_sections(&flips)?;
        if sections.len() == 2 {
            two_section_assignments = ck_add(two_section_assignments, 1, "cycle two_section")?;
            let s0 = slice_ref(&sections, 0, "cycle s0")?;
            let s1 = slice_ref(&sections, 1, "cycle s1")?;
            let mut opposite = true;
            for v in 0..cycle_len {
                let b0 = *slice_ref(s0, v, "cycle s0[v]")?;
                let b1 = *slice_ref(s1, v, "cycle s1[v]")?;
                if b0 == b1 {
                    opposite = false;
                    break;
                }
            }
            if odd_parity || !opposite {
                parity_exact_match = false;
            }
        } else if sections.is_empty() {
            zero_section_assignments = ck_add(zero_section_assignments, 1, "cycle zero_section")?;
            if !odd_parity {
                parity_exact_match = false;
            }
        } else {
            parity_exact_match = false;
        }
    }

    Ok(CycleDescentSummary {
        cycle_len,
        total_flip_assignments,
        even_parity_assignments,
        odd_parity_assignments,
        two_section_assignments,
        zero_section_assignments,
        parity_exact_match,
    })
}

// ============================================================================
// Candidate 4 (`C_rewrite`): bounded one-mark word rewrite census over `{M}`
// ============================================================================

/// One unary rewrite rule `M^lhs -> M^rhs` over the single mark `{M}`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct UnaryRule {
    pub lhs: usize,
    pub rhs: usize,
}

/// Application discipline for unary word rewriting.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RewriteMode {
    /// Rule `lhs -> rhs` fires only when the entire word has length `lhs`.
    FullWord,
    /// Rule `lhs -> rhs` fires whenever word length `w >= lhs`, producing `w - lhs + rhs`.
    Factor,
}

/// Behavior class from seed `"M"` (length `1`) under bounded reachability up to `cap = 6`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RewriteClass {
    /// Halts at a dead word or admits a self-loop `w -> w`.
    FixedOrAbsorbing,
    /// Reaches a word of length `> 3` (including growth past cap `6`).
    Growing,
    /// Stays within length `<= 3`, free of dead ends and self-loops, yet reaches `>= 3` words
    /// or branches nondeterministically.
    MultiState,
    /// Clean deterministic period-two exchange `l1 <-> l2` with `l1 != l2`.
    TwoStateOscillation { len_a: usize, len_b: usize },
}

/// Census summary for bounded 1-mark rewrite systems.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RewriteCensusSummary {
    /// Total unordered rule sets of `<= 2` rules with `lhs in 1..=3`, `rhs in 0..=3` (`79`).
    pub total_rule_sets_le2: usize,
    pub factor_fixed_or_absorbing: usize,
    pub factor_growing: usize,
    pub factor_multi_state: usize,
    pub factor_two_state_oscillation: usize,
    pub full_word_fixed_or_absorbing: usize,
    pub full_word_growing: usize,
    pub full_word_multi_state: usize,
    pub full_word_two_state_oscillation: usize,
    /// Unordered rule sets of `<= 2` rules with total rule word length `lhs + rhs <= 3` (`22`).
    pub short_rule_sets_le2: usize,
    /// Clean period-two oscillations among `short_rule_sets_le2` (`1`: `M <-> MM`).
    pub short_full_word_two_state: usize,
    /// Whether every `TwoStateOscillation` in all modes uses two distinct unary lengths,
    /// and in the `lhs + rhs <= 3` class uses exact lengths `(1, 2)`.
    pub oscillation_requires_distinct_lengths: bool,
    /// Count of full-word rule sets of `<= 3` rules (`lhs in 1..=3, rhs in 0..=3`) that induce
    /// a deterministic free single-orbit involution on some 2-word invariant subset of `{1, 2, 3}`.
    pub le3_invariant_two_word_involutions: usize,
}

/// Classify one rule set from seed length `1` up to length cap `cap` (`cap >= 3`).
pub fn classify_unary_rewrite(
    rules: &[UnaryRule],
    mode: RewriteMode,
    cap: usize,
) -> Result<RewriteClass, Refused> {
    if cap < 3 || cap > 12 {
        return Err(Refused::DomainBound { param: "cap", given: cap, max: 12 });
    }
    for r in rules {
        if r.lhs == 0 || r.lhs > 3 || r.rhs > 3 {
            return Err(Refused::InvalidModel { reason: "rule length outside lhs in 1..=3, rhs in 0..=3" });
        }
    }

    let state_slots = ck_add(cap, 1, "classify_unary_rewrite state_slots")?;
    let mut reachable = vec![false; state_slots];
    *slice_mut(&mut reachable, 1, "seed length 1")? = true;
    let mut queue: Vec<usize> = vec![1];
    let mut exceeded_three = false;

    for step_idx in 0..state_slots {
        let Some(&w) = queue.get(step_idx) else {
            break;
        };
        for r in rules {
            let fires = match mode {
                RewriteMode::FullWord => w == r.lhs,
                RewriteMode::Factor => w >= r.lhs,
            };
            if !fires {
                continue;
            }
            let next_w = match mode {
                RewriteMode::FullWord => r.rhs,
                RewriteMode::Factor => {
                    let rest = ck_sub(w, r.lhs, "factor w - lhs")?;
                    ck_add(rest, r.rhs, "factor rest + rhs")?
                }
            };
            if next_w > 3 {
                exceeded_three = true;
            }
            if next_w <= cap && !*slice_ref(&reachable, next_w, "reachable[next_w]")? {
                *slice_mut(&mut reachable, next_w, "mark reachable[next_w]")? = true;
                queue.push(next_w);
            }
        }
    }

    if exceeded_three {
        return Ok(RewriteClass::Growing);
    }

    // Check dead ends and self-loops on reachable words (all of which now lie in 0..=3).
    let mut has_halt_or_self_loop = false;
    let mut all_deterministic_deg_one = true;
    for &w in &queue {
        let mut targets: Vec<usize> = Vec::new();
        for r in rules {
            let fires = match mode {
                RewriteMode::FullWord => w == r.lhs,
                RewriteMode::Factor => w >= r.lhs,
            };
            if fires {
                let next_w = match mode {
                    RewriteMode::FullWord => r.rhs,
                    RewriteMode::Factor => ck_add(ck_sub(w, r.lhs, "factor sub2")?, r.rhs, "factor add2")?,
                };
                if !targets.contains(&next_w) {
                    targets.push(next_w);
                }
            }
        }
        if targets.is_empty() || targets.contains(&w) {
            has_halt_or_self_loop = true;
        }
        if targets.len() != 1 {
            all_deterministic_deg_one = false;
        }
    }

    if has_halt_or_self_loop {
        return Ok(RewriteClass::FixedOrAbsorbing);
    }

    if queue.len() == 2 && all_deterministic_deg_one {
        let a = *slice_ref(&queue, 0, "oscillation queue[0]")?;
        let b = *slice_ref(&queue, 1, "oscillation queue[1]")?;
        let (len_a, len_b) = if a <= b { (a, b) } else { (b, a) };
        return Ok(RewriteClass::TwoStateOscillation { len_a, len_b });
    }

    Ok(RewriteClass::MultiState)
}

/// Run the exhaustive Candidate 4 (`C_rewrite`) census.
pub fn rewrite_census() -> Result<RewriteCensusSummary, Refused> {
    let mut base_rules: Vec<UnaryRule> = Vec::new();
    for lhs in 1..=3 {
        for rhs in 0..=3 {
            base_rules.push(UnaryRule { lhs, rhs });
        }
    }
    let m = base_rules.len();

    let mut rule_sets_le2: Vec<Vec<UnaryRule>> = vec![Vec::new()];
    for i in 0..m {
        let ri = *slice_ref(&base_rules, i, "base_rules[i]")?;
        rule_sets_le2.push(vec![ri]);
        let next_i = ck_add(i, 1, "rewrite next_i")?;
        for j in next_i..m {
            let rj = *slice_ref(&base_rules, j, "base_rules[j]")?;
            rule_sets_le2.push(vec![ri, rj]);
        }
    }

    let mut factor_fixed_or_absorbing: usize = 0;
    let mut factor_growing: usize = 0;
    let mut factor_multi_state: usize = 0;
    let mut factor_two_state_oscillation: usize = 0;

    let mut full_word_fixed_or_absorbing: usize = 0;
    let mut full_word_growing: usize = 0;
    let mut full_word_multi_state: usize = 0;
    let mut full_word_two_state_oscillation: usize = 0;

    let mut short_rule_sets_le2: usize = 0;
    let mut short_full_word_two_state: usize = 0;
    let mut oscillation_requires_distinct_lengths = true;

    for rules in &rule_sets_le2 {
        match classify_unary_rewrite(rules, RewriteMode::Factor, 6)? {
            RewriteClass::FixedOrAbsorbing => {
                factor_fixed_or_absorbing = ck_add(factor_fixed_or_absorbing, 1, "factor fixed")?;
            }
            RewriteClass::Growing => {
                factor_growing = ck_add(factor_growing, 1, "factor growing")?;
            }
            RewriteClass::MultiState => {
                factor_multi_state = ck_add(factor_multi_state, 1, "factor multi")?;
            }
            RewriteClass::TwoStateOscillation { len_a, len_b } => {
                factor_two_state_oscillation = ck_add(factor_two_state_oscillation, 1, "factor osc")?;
                if len_a == len_b {
                    oscillation_requires_distinct_lengths = false;
                }
            }
        }

        let mut is_short = true;
        for r in rules {
            let rule_total = ck_add(r.lhs, r.rhs, "short rule lhs + rhs")?;
            if rule_total > 3 {
                is_short = false;
                break;
            }
        }
        if is_short {
            short_rule_sets_le2 = ck_add(short_rule_sets_le2, 1, "short_rule_sets_le2")?;
        }

        match classify_unary_rewrite(rules, RewriteMode::FullWord, 6)? {
            RewriteClass::FixedOrAbsorbing => {
                full_word_fixed_or_absorbing = ck_add(full_word_fixed_or_absorbing, 1, "full fixed")?;
            }
            RewriteClass::Growing => {
                full_word_growing = ck_add(full_word_growing, 1, "full growing")?;
            }
            RewriteClass::MultiState => {
                full_word_multi_state = ck_add(full_word_multi_state, 1, "full multi")?;
            }
            RewriteClass::TwoStateOscillation { len_a, len_b } => {
                full_word_two_state_oscillation = ck_add(full_word_two_state_oscillation, 1, "full osc")?;
                if len_a == len_b {
                    oscillation_requires_distinct_lengths = false;
                }
                if is_short {
                    short_full_word_two_state = ck_add(short_full_word_two_state, 1, "short osc")?;
                    if !(len_a == 1 && len_b == 2) {
                        oscillation_requires_distinct_lengths = false;
                    }
                }
            }
        }
    }

    // Also count unordered rule sets of <= 3 full-word rules inducing a deterministic
    // free single-orbit involution on some 2-element invariant subset of {1, 2, 3}.
    let mut rule_sets_le3: Vec<Vec<UnaryRule>> = rule_sets_le2.clone();
    for i in 0..m {
        let ri = *slice_ref(&base_rules, i, "le3 i")?;
        let next_i = ck_add(i, 1, "le3 next_i")?;
        for j in next_i..m {
            let rj = *slice_ref(&base_rules, j, "le3 j")?;
            let next_j = ck_add(j, 1, "le3 next_j")?;
            for k in next_j..m {
                let rk = *slice_ref(&base_rules, k, "le3 k")?;
                rule_sets_le3.push(vec![ri, rj, rk]);
            }
        }
    }

    let candidate_pairs: [(usize, usize); 3] = [(1, 2), (1, 3), (2, 3)];
    let mut le3_invariant_two_word_involutions: usize = 0;
    for rules in &rule_sets_le3 {
        let mut induces_pair_involution = false;
        for &(u, v) in &candidate_pairs {
            let mut u_targets: Vec<usize> = Vec::new();
            let mut v_targets: Vec<usize> = Vec::new();
            for r in rules {
                if r.lhs == u && !u_targets.contains(&r.rhs) {
                    u_targets.push(r.rhs);
                }
                if r.lhs == v && !v_targets.contains(&r.rhs) {
                    v_targets.push(r.rhs);
                }
            }
            if u_targets == [v] && v_targets == [u] {
                induces_pair_involution = true;
                break;
            }
        }
        if induces_pair_involution {
            le3_invariant_two_word_involutions =
                ck_add(le3_invariant_two_word_involutions, 1, "le3_invariant_two_word_involutions")?;
        }
    }

    Ok(RewriteCensusSummary {
        total_rule_sets_le2: rule_sets_le2.len(),
        factor_fixed_or_absorbing,
        factor_growing,
        factor_multi_state,
        factor_two_state_oscillation,
        full_word_fixed_or_absorbing,
        full_word_growing,
        full_word_multi_state,
        full_word_two_state_oscillation,
        short_rule_sets_le2,
        short_full_word_two_state,
        oscillation_requires_distinct_lengths,
        le3_invariant_two_word_involutions,
    })
}

// ============================================================================
// Candidate 5 (`C_left_tail`): finite bill table & yardstick minimality of `U0`
// ============================================================================

/// Bills in the 14-entry comparison class `C_left_tail` (matching `LeftTailCandidate` in Lean).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LeftTailBill {
    BTrivial,
    BApartProp,
    BApartType,
    BApartTight,
    BPartnerRel,
    BPartnerUnique,
    BPartnerFunc,
    BLocalBundle,
    BLocalTrivialHolonomy,
    BOneMarkStep,
    BTwoWordOrbit,
    BU0,
    BU0FieldEliminated,
    BOriented,
}

/// Constructive classification verdict matching `LeftTailVerdict` in `LeftTailMinimality.lean`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LeftTailVerdict {
    RefutedCountermodel,
    RequiresChoicePrice,
    ConstructivelyInterprets,
}

/// Canonical finite fixtures separating the bills in `C_left_tail`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LeftTailFixture {
    UnitCollapse,
    BoolEnds,
    TriTwoFibre,
    StarK12,
    BipartiteK22,
    TwistedC3Bundle,
    OneMarkGrowing,
    PointedD2,
}

pub const ALL_LEFT_TAIL_BILLS: [LeftTailBill; 14] = [
    LeftTailBill::BTrivial,
    LeftTailBill::BApartProp,
    LeftTailBill::BApartType,
    LeftTailBill::BApartTight,
    LeftTailBill::BPartnerRel,
    LeftTailBill::BPartnerUnique,
    LeftTailBill::BPartnerFunc,
    LeftTailBill::BLocalBundle,
    LeftTailBill::BLocalTrivialHolonomy,
    LeftTailBill::BOneMarkStep,
    LeftTailBill::BTwoWordOrbit,
    LeftTailBill::BU0,
    LeftTailBill::BU0FieldEliminated,
    LeftTailBill::BOriented,
];

pub const ALL_LEFT_TAIL_FIXTURES: [LeftTailFixture; 8] = [
    LeftTailFixture::UnitCollapse,
    LeftTailFixture::BoolEnds,
    LeftTailFixture::TriTwoFibre,
    LeftTailFixture::StarK12,
    LeftTailFixture::BipartiteK22,
    LeftTailFixture::TwistedC3Bundle,
    LeftTailFixture::OneMarkGrowing,
    LeftTailFixture::PointedD2,
];

/// Exact constructor name in `LeftTailMinimality.LeftTailCandidate`.
pub fn bill_lean_constructor(bill: LeftTailBill) -> &'static str {
    match bill {
        LeftTailBill::BTrivial => "trivial",
        LeftTailBill::BApartProp => "cand1ApartProp",
        LeftTailBill::BApartType => "cand1ApartType",
        LeftTailBill::BApartTight => "cand1ApartTight",
        LeftTailBill::BPartnerRel => "cand2PartnerRel",
        LeftTailBill::BPartnerUnique => "cand2PartnerUnique",
        LeftTailBill::BPartnerFunc => "cand2PartnerFunc",
        LeftTailBill::BLocalBundle => "cand3LocalBundle",
        LeftTailBill::BLocalTrivialHolonomy => "cand3LocalTrivialHolonomy",
        LeftTailBill::BOneMarkStep => "cand4OneMarkRewrite",
        LeftTailBill::BTwoWordOrbit => "cand4TwoWordOrbit",
        LeftTailBill::BU0 => "u0Floor",
        LeftTailBill::BU0FieldEliminated => "u0FieldEliminated",
        LeftTailBill::BOriented => "orientedInitial",
    }
}

/// Raw syntactic field count matching `LeftTailCandidate.fieldSize` in `LeftTailMinimality.lean`.
pub fn bill_field_size(bill: LeftTailBill) -> usize {
    match bill {
        LeftTailBill::BTrivial => 1,
        LeftTailBill::BApartProp => 7,
        LeftTailBill::BApartType => 8,
        LeftTailBill::BApartTight => 8,
        LeftTailBill::BPartnerRel => 5,
        LeftTailBill::BPartnerUnique => 6,
        LeftTailBill::BPartnerFunc => 7,
        LeftTailBill::BLocalBundle => 11,
        LeftTailBill::BLocalTrivialHolonomy => 12,
        LeftTailBill::BOneMarkStep => 2,
        LeftTailBill::BTwoWordOrbit => 4,
        LeftTailBill::BU0 => 4,
        LeftTailBill::BU0FieldEliminated => 3,
        LeftTailBill::BOriented => 5,
    }
}

/// Pre-frozen two-component cost `(twoness_rank, extra_price_count)` on `C_left_tail`.
/// `twoness_rank` is `0` when satisfiable on `Unit`, `1` when every model embeds `Bool`.
/// `extra_price_count` counts extra structural or choice terms beyond `S0_lean_core_host + U0`.
pub fn bill_cost(bill: LeftTailBill) -> (usize, usize) {
    match bill {
        LeftTailBill::BTrivial => (0, 0),
        LeftTailBill::BApartProp => (1, 1),
        LeftTailBill::BApartType => (1, 2),
        LeftTailBill::BApartTight => (1, 1),
        LeftTailBill::BPartnerRel => (1, 2),
        LeftTailBill::BPartnerUnique => (1, 1),
        LeftTailBill::BPartnerFunc => (1, 2),
        LeftTailBill::BLocalBundle => (1, 2),
        LeftTailBill::BLocalTrivialHolonomy => (1, 2),
        LeftTailBill::BOneMarkStep => (1, 2),
        LeftTailBill::BTwoWordOrbit => (1, 2),
        LeftTailBill::BU0 => (1, 0),
        LeftTailBill::BU0FieldEliminated => (1, 0),
        LeftTailBill::BOriented => (1, 2),
    }
}

/// Constructive classification verdict matching `LeftTailCandidate.verdict` in Lean.
pub fn bill_verdict(bill: LeftTailBill) -> LeftTailVerdict {
    match bill {
        LeftTailBill::BTrivial
        | LeftTailBill::BApartProp
        | LeftTailBill::BApartType
        | LeftTailBill::BPartnerRel
        | LeftTailBill::BLocalBundle
        | LeftTailBill::BOneMarkStep => LeftTailVerdict::RefutedCountermodel,
        LeftTailBill::BPartnerUnique => LeftTailVerdict::RequiresChoicePrice,
        LeftTailBill::BApartTight
        | LeftTailBill::BPartnerFunc
        | LeftTailBill::BLocalTrivialHolonomy
        | LeftTailBill::BTwoWordOrbit
        | LeftTailBill::BU0
        | LeftTailBill::BU0FieldEliminated
        | LeftTailBill::BOriented => LeftTailVerdict::ConstructivelyInterprets,
    }
}

/// Whether `bill` constructively interprets `BU0` in Lean core without extra unbilled choice.
pub fn bill_interprets_u0_in_core(bill: LeftTailBill) -> bool {
    bill_verdict(bill) == LeftTailVerdict::ConstructivelyInterprets
}

/// Model-satisfaction matrix across the canonical finite Stage 1 fixtures.
pub fn fixture_satisfies_bill(fixture: LeftTailFixture, bill: LeftTailBill) -> bool {
    match bill {
        LeftTailBill::BTrivial => matches!(fixture, LeftTailFixture::UnitCollapse),
        LeftTailBill::BApartProp => matches!(
            fixture,
            LeftTailFixture::BoolEnds | LeftTailFixture::TriTwoFibre | LeftTailFixture::PointedD2
        ),
        LeftTailBill::BApartType => {
            matches!(fixture, LeftTailFixture::TriTwoFibre | LeftTailFixture::PointedD2)
        }
        LeftTailBill::BApartTight => {
            matches!(fixture, LeftTailFixture::BoolEnds | LeftTailFixture::PointedD2)
        }
        LeftTailBill::BPartnerRel => matches!(
            fixture,
            LeftTailFixture::BoolEnds
                | LeftTailFixture::StarK12
                | LeftTailFixture::BipartiteK22
                | LeftTailFixture::PointedD2
        ),
        LeftTailBill::BPartnerUnique => {
            matches!(fixture, LeftTailFixture::BoolEnds | LeftTailFixture::PointedD2)
        }
        LeftTailBill::BPartnerFunc => {
            matches!(fixture, LeftTailFixture::BoolEnds | LeftTailFixture::PointedD2)
        }
        LeftTailBill::BLocalBundle => matches!(
            fixture,
            LeftTailFixture::BoolEnds
                | LeftTailFixture::TwistedC3Bundle
                | LeftTailFixture::PointedD2
        ),
        LeftTailBill::BLocalTrivialHolonomy => {
            matches!(fixture, LeftTailFixture::BoolEnds | LeftTailFixture::PointedD2)
        }
        LeftTailBill::BOneMarkStep => matches!(
            fixture,
            LeftTailFixture::BoolEnds
                | LeftTailFixture::OneMarkGrowing
                | LeftTailFixture::PointedD2
        ),
        LeftTailBill::BTwoWordOrbit => {
            matches!(fixture, LeftTailFixture::BoolEnds | LeftTailFixture::PointedD2)
        }
        LeftTailBill::BU0 | LeftTailBill::BU0FieldEliminated => {
            matches!(fixture, LeftTailFixture::BoolEnds | LeftTailFixture::PointedD2)
        }
        LeftTailBill::BOriented => matches!(fixture, LeftTailFixture::PointedD2),
    }
}

/// Audit result for the master `C_left_tail` bill table.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LeftTailYardstickAudit {
    /// Bills with `twoness_rank == 0` that interpret `BU0` (`0`).
    pub rank_zero_interpreting_u0: usize,
    /// Weaker candidate bills refuted on finite fixtures (`BApartProp`, `BApartType`,
    /// `BPartnerRel`, `BLocalBundle`, `BOneMarkStep`).
    pub refuted_candidate_bills: Vec<LeftTailBill>,
    /// Bills that interpret `BU0` in Lean core and achieve minimal `(twoness_rank, extra_price_count)`.
    pub minimal_u0_interpreting_bills: Vec<LeftTailBill>,
}

/// Evaluate the `C_left_tail` yardstick table and check fixture countermodels.
pub fn audit_left_tail_yardstick() -> Result<LeftTailYardstickAudit, Refused> {
    let mut rank_zero_interpreting_u0: usize = 0;
    let mut refuted_candidate_bills: Vec<LeftTailBill> = Vec::new();
    let mut best_cost: Option<(usize, usize)> = None;
    let mut minimal_u0_interpreting_bills: Vec<LeftTailBill> = Vec::new();

    for &bill in &ALL_LEFT_TAIL_BILLS {
        let cost = bill_cost(bill);
        let interp = bill_interprets_u0_in_core(bill);
        if cost.0 == 0 && interp {
            rank_zero_interpreting_u0 = ck_add(rank_zero_interpreting_u0, 1, "yardstick rank_zero")?;
        }
        let has_fixture_countermodel = ALL_LEFT_TAIL_FIXTURES
            .iter()
            .any(|&fx| fixture_satisfies_bill(fx, bill) && !fixture_satisfies_bill(fx, LeftTailBill::BU0));
        if has_fixture_countermodel && bill != LeftTailBill::BTrivial {
            refuted_candidate_bills.push(bill);
        }
        if interp {
            match best_cost {
                None => {
                    best_cost = Some(cost);
                    minimal_u0_interpreting_bills.push(bill);
                }
                Some(prev) if cost < prev => {
                    best_cost = Some(cost);
                    minimal_u0_interpreting_bills.clear();
                    minimal_u0_interpreting_bills.push(bill);
                }
                Some(prev) if cost == prev => {
                    minimal_u0_interpreting_bills.push(bill);
                }
                Some(_) => {}
            }
        }
    }

    Ok(LeftTailYardstickAudit {
        rank_zero_interpreting_u0,
        refuted_candidate_bills,
        minimal_u0_interpreting_bills,
    })
}

// ============================================================================
// `OWE-201`: Extended carrier-former AST finite cardinality evaluator
// ============================================================================

/// Finite model AST for the extended carrier-former grammar (`OWE-201`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FormerAst {
    Empty,
    Unit,
    PliftProp(bool),
    Prod(Box<FormerAst>, Box<FormerAst>),
    Sigma { base: Box<FormerAst>, fibres: Vec<FormerAst> },
    Pi { domain_card: usize, fibres: Vec<FormerAst> },
    Subtype { base: Box<FormerAst>, kept_mask: u32 },
    Quot { base: Box<FormerAst>, num_classes: usize },
    /// Two-ness entry via `S1_off_diagonal_pair_witness`.
    PairWitness,
    /// Two-ness entry via `Bool`.
    BoolCarrier,
    /// Two-ness entry via `Option A`.
    OptionFormer(Box<FormerAst>),
    /// Two-ness entry via `Sum A B`.
    SumFormer(Box<FormerAst>, Box<FormerAst>),
}

/// Syntactic membership in `OneClosed`: closed under `Empty`, `Unit`, `PliftProp`,
/// `Prod`, `Sigma` (with `OneClosed` index and fibres), `Pi` (arbitrary finite domain,
/// `OneClosed` fibres), `Subtype`, and `Quot`, excluding `PairWitness`, `BoolCarrier`,
/// `OptionFormer`, and `SumFormer`.
pub fn is_one_closed_ast(ast: &FormerAst) -> bool {
    match ast {
        FormerAst::Empty | FormerAst::Unit | FormerAst::PliftProp(_) => true,
        FormerAst::Prod(a, b) => is_one_closed_ast(a) && is_one_closed_ast(b),
        FormerAst::Sigma { base, fibres } => {
            is_one_closed_ast(base) && fibres.iter().all(is_one_closed_ast)
        }
        FormerAst::Pi { fibres, .. } => fibres.iter().all(is_one_closed_ast),
        FormerAst::Subtype { base, .. } => is_one_closed_ast(base),
        FormerAst::Quot { base, .. } => is_one_closed_ast(base),
        FormerAst::PairWitness
        | FormerAst::BoolCarrier
        | FormerAst::OptionFormer(_)
        | FormerAst::SumFormer(_, _) => false,
    }
}

/// Evaluate exact finite cardinality of `ast` using 100% checked arithmetic.
pub fn eval_former_card(ast: &FormerAst) -> Result<usize, Refused> {
    match ast {
        FormerAst::Empty => Ok(0),
        FormerAst::Unit => Ok(1),
        FormerAst::PliftProp(holds) => Ok(if *holds { 1 } else { 0 }),
        FormerAst::Prod(a, b) => {
            let ca = eval_former_card(a)?;
            let cb = eval_former_card(b)?;
            ck_mul(ca, cb, "eval_former_card Prod")
        }
        FormerAst::Sigma { base, fibres } => {
            let cb = eval_former_card(base)?;
            if fibres.len() != cb {
                return Err(Refused::InvalidModel {
                    reason: "Sigma fibres length must match base cardinality",
                });
            }
            let mut sum: usize = 0;
            for f in fibres {
                let cf = eval_former_card(f)?;
                sum = ck_add(sum, cf, "eval_former_card Sigma")?;
            }
            Ok(sum)
        }
        FormerAst::Pi { domain_card, fibres } => {
            if fibres.len() != *domain_card {
                return Err(Refused::InvalidModel {
                    reason: "Pi fibres length must match domain_card",
                });
            }
            let mut prod: usize = 1;
            for f in fibres {
                let cf = eval_former_card(f)?;
                prod = ck_mul(prod, cf, "eval_former_card Pi")?;
            }
            Ok(prod)
        }
        FormerAst::Subtype { base, kept_mask } => {
            let cb = eval_former_card(base)?;
            if cb > 32 {
                return Err(Refused::DomainBound { param: "Subtype base", given: cb, max: 32 });
            }
            let mut kept: usize = 0;
            for idx in 0..cb {
                let idx_u32 = ck_u32(idx, "eval_former_card Subtype idx")?;
                let shifted = ck_shr_u32(*kept_mask, idx_u32, "eval_former_card Subtype shr")?;
                if (shifted & 1) == 1 {
                    kept = ck_add(kept, 1, "eval_former_card Subtype inc")?;
                }
            }
            Ok(kept)
        }
        FormerAst::Quot { base, num_classes } => {
            let cb = eval_former_card(base)?;
            if cb == 0 {
                if *num_classes != 0 {
                    return Err(Refused::InvalidModel {
                        reason: "Quot over empty base must have 0 classes",
                    });
                }
                Ok(0)
            } else {
                if *num_classes == 0 || *num_classes > cb {
                    return Err(Refused::InvalidModel {
                        reason: "Quot over inhabited base requires 1..=base_card classes",
                    });
                }
                Ok(*num_classes)
            }
        }
        FormerAst::PairWitness | FormerAst::BoolCarrier => Ok(2),
        FormerAst::OptionFormer(a) => {
            let ca = eval_former_card(a)?;
            ck_add(ca, 1, "eval_former_card OptionFormer")
        }
        FormerAst::SumFormer(a, b) => {
            let ca = eval_former_card(a)?;
            let cb = eval_former_card(b)?;
            ck_add(ca, cb, "eval_former_card SumFormer")
        }
    }
}

/// Exact tree height of `ast` using checked integer addition (`0` at leaves).
pub fn former_ast_depth(ast: &FormerAst) -> Result<usize, Refused> {
    match ast {
        FormerAst::Empty
        | FormerAst::Unit
        | FormerAst::PliftProp(_)
        | FormerAst::PairWitness
        | FormerAst::BoolCarrier => Ok(0),
        FormerAst::OptionFormer(a)
        | FormerAst::Subtype { base: a, .. }
        | FormerAst::Quot { base: a, .. } => {
            let d = former_ast_depth(a)?;
            ck_add(d, 1, "former_ast_depth unary")
        }
        FormerAst::Prod(a, b) | FormerAst::SumFormer(a, b) => {
            let da = former_ast_depth(a)?;
            let db = former_ast_depth(b)?;
            ck_add(da.max(db), 1, "former_ast_depth binary")
        }
        FormerAst::Sigma { base, fibres } => {
            let mut m = former_ast_depth(base)?;
            for f in fibres {
                let df = former_ast_depth(f)?;
                if df > m {
                    m = df;
                }
            }
            ck_add(m, 1, "former_ast_depth Sigma")
        }
        FormerAst::Pi { fibres, .. } => {
            let mut m: usize = 0;
            for f in fibres {
                let df = former_ast_depth(f)?;
                if df > m {
                    m = df;
                }
            }
            ck_add(m, 1, "former_ast_depth Pi")
        }
    }
}

/// Summary of the bounded `OWE-201` former-AST census up to depth `3`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FormerCensusSummary {
    pub total_asts_evaluated: usize,
    pub max_depth_evaluated: usize,
    pub depth_three_asts: usize,
    pub one_closed_asts: usize,
    pub one_closed_exceeding_one: usize,
    pub twoness_asts_reaching_two_or_more: usize,
    pub all_two_or_more_outside_one_closed: bool,
}

/// Generate a systematic family of valid `FormerAst` trees up to depth `3` and check
/// the `OneClosed` `{0, 1}` invariant against two-ness entry formers.
pub fn former_ast_census() -> Result<FormerCensusSummary, Refused> {
    // Depth 0 leaves (both OneClosed and two-ness entry leaves)
    let depth0: Vec<FormerAst> = vec![
        FormerAst::Empty,
        FormerAst::Unit,
        FormerAst::PliftProp(false),
        FormerAst::PliftProp(true),
        FormerAst::PairWitness,
        FormerAst::BoolCarrier,
    ];

    let expand_step = |pool: &[FormerAst]| -> Result<Vec<FormerAst>, Refused> {
        let mut next: Vec<FormerAst> = pool.to_vec();
        for a in pool {
            let ca = eval_former_card(a)?;
            next.push(FormerAst::OptionFormer(Box::new(a.clone())));
            if ca <= 2 {
                let mask_cap = ck_pow(2, ck_u32(ca, "former mask_cap u32")?, "former mask_cap")?;
                for m in 0..mask_cap {
                    let m_u32 = ck_u32(m, "former m_u32")?;
                    next.push(FormerAst::Subtype { base: Box::new(a.clone()), kept_mask: m_u32 });
                }
                if ca == 0 {
                    next.push(FormerAst::Quot { base: Box::new(a.clone()), num_classes: 0 });
                } else {
                    for c in 1..=ca {
                        next.push(FormerAst::Quot { base: Box::new(a.clone()), num_classes: c });
                    }
                }
            }
            next.push(FormerAst::Pi { domain_card: 0, fibres: Vec::new() });
            next.push(FormerAst::Pi { domain_card: 1, fibres: vec![a.clone()] });
            next.push(FormerAst::Pi { domain_card: 2, fibres: vec![a.clone(), a.clone()] });
            for b in pool {
                next.push(FormerAst::Prod(Box::new(a.clone()), Box::new(b.clone())));
                next.push(FormerAst::SumFormer(Box::new(a.clone()), Box::new(b.clone())));
                next.push(FormerAst::Pi { domain_card: 2, fibres: vec![a.clone(), b.clone()] });
                if ca == 0 {
                    next.push(FormerAst::Sigma { base: Box::new(a.clone()), fibres: Vec::new() });
                } else if ca == 1 {
                    next.push(FormerAst::Sigma { base: Box::new(a.clone()), fibres: vec![b.clone()] });
                } else if ca == 2 {
                    next.push(FormerAst::Sigma {
                        base: Box::new(a.clone()),
                        fibres: vec![b.clone(), b.clone()],
                    });
                }
            }
        }
        Ok(next)
    };

    let depth1 = expand_step(&depth0)?;
    // Take 4 depth-0 anchors plus 14 distinct depth-1 trees so `depth2` creates rich depth-2 trees.
    let mut reps1: Vec<FormerAst> = Vec::new();
    for ast in &depth1 {
        if reps1.len() >= 4 {
            break;
        }
        if former_ast_depth(ast)? == 0 && !reps1.contains(ast) {
            reps1.push(ast.clone());
        }
    }
    for ast in &depth1 {
        if reps1.len() >= 18 {
            break;
        }
        if former_ast_depth(ast)? == 1 && !reps1.contains(ast) {
            reps1.push(ast.clone());
        }
    }
    let depth2 = expand_step(&reps1)?;
    // Select 4 shallow anchors (`depth <= 1`) plus 5 `OneClosed` depth-2 trees and 5 non-`OneClosed`
    // depth-2 trees (with cardinality `<= 2`) so `expand_step(&reps2)` builds genuine depth-3 trees.
    let mut reps2: Vec<FormerAst> = Vec::new();
    for ast in &depth2 {
        if reps2.len() >= 4 {
            break;
        }
        if former_ast_depth(ast)? <= 1 && !reps2.contains(ast) {
            reps2.push(ast.clone());
        }
    }
    let mut closed_d2: usize = 0;
    for ast in &depth2 {
        if closed_d2 >= 5 {
            break;
        }
        if former_ast_depth(ast)? == 2 && is_one_closed_ast(ast) && !reps2.contains(ast) {
            reps2.push(ast.clone());
            closed_d2 = ck_add(closed_d2, 1, "former closed_d2")?;
        }
    }
    let mut open_d2: usize = 0;
    for ast in &depth2 {
        if open_d2 >= 5 {
            break;
        }
        if former_ast_depth(ast)? == 2
            && !is_one_closed_ast(ast)
            && eval_former_card(ast)? <= 2
            && !reps2.contains(ast)
        {
            reps2.push(ast.clone());
            open_d2 = ck_add(open_d2, 1, "former open_d2")?;
        }
    }
    let depth3 = expand_step(&reps2)?;

    let mut all_asts: Vec<FormerAst> = Vec::new();
    all_asts.extend(depth1);
    all_asts.extend(depth2);
    all_asts.extend(depth3);

    let mut max_depth_evaluated: usize = 0;
    let mut depth_three_asts: usize = 0;
    let mut one_closed_asts: usize = 0;
    let mut one_closed_exceeding_one: usize = 0;
    let mut twoness_asts_reaching_two_or_more: usize = 0;
    let mut all_two_or_more_outside_one_closed = true;

    for ast in &all_asts {
        let d = former_ast_depth(ast)?;
        if d > max_depth_evaluated {
            max_depth_evaluated = d;
        }
        if d == 3 {
            depth_three_asts = ck_add(depth_three_asts, 1, "former depth_three_asts")?;
        }
        let card = eval_former_card(ast)?;
        let closed = is_one_closed_ast(ast);
        if closed {
            one_closed_asts = ck_add(one_closed_asts, 1, "former one_closed_asts")?;
            if card > 1 {
                one_closed_exceeding_one = ck_add(one_closed_exceeding_one, 1, "former exceed_one")?;
            }
        }
        if card >= 2 {
            if closed {
                all_two_or_more_outside_one_closed = false;
            } else {
                twoness_asts_reaching_two_or_more =
                    ck_add(twoness_asts_reaching_two_or_more, 1, "former two_or_more")?;
            }
        }
    }

    Ok(FormerCensusSummary {
        total_asts_evaluated: all_asts.len(),
        max_depth_evaluated,
        depth_three_asts,
        one_closed_asts,
        one_closed_exceeding_one,
        twoness_asts_reaching_two_or_more,
        all_two_or_more_outside_one_closed,
    })
}

// ============================================================================
// `OWE-200`: Exhaustive `Z/2`-equivariant fibre selector separation
// ============================================================================

/// A finite `Z/2`-set on `{0..n-1}` represented by an involution `act`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Z2Set {
    pub size: usize,
    pub act: Vec<usize>,
}

/// Enumerate all `Z/2`-actions (involutions `act(act(x)) == x`) on `{0..n-1}` (`1 <= n <= 4`).
pub fn all_z2_sets(n: usize) -> Result<Vec<Z2Set>, Refused> {
    if n == 0 || n > 4 {
        return Err(Refused::DomainBound { param: "n", given: n, max: 4 });
    }
    let maps = all_maps(n, n)?;
    let mut out = Vec::new();
    for act in maps {
        let mut is_invol = true;
        for x in 0..n {
            let ax = *slice_ref(&act, x, "all_z2_sets ax")?;
            let aax = *slice_ref(&act, ax, "all_z2_sets aax")?;
            if aax != x {
                is_invol = false;
                break;
            }
        }
        if is_invol {
            out.push(Z2Set { size: n, act });
        }
    }
    Ok(out)
}

fn validate_z2_set(z: &Z2Set, reason: &'static str) -> Result<(), Refused> {
    if z.act.len() != z.size {
        return Err(Refused::InvalidModel { reason });
    }
    for x in 0..z.size {
        let ax = *slice_ref(&z.act, x, reason)?;
        if ax >= z.size {
            return Err(Refused::InvalidModel { reason });
        }
        let aax = *slice_ref(&z.act, ax, reason)?;
        if aax != x {
            return Err(Refused::InvalidModel { reason });
        }
    }
    Ok(())
}

/// Count `Z/2`-equivariant selectors `f : I -> Y` (`f(act_I(i)) == act_Y(f(i))` and `R(i, f(i))`).
pub fn count_equivariant_selectors(
    dom: &Z2Set,
    cod: &Z2Set,
    rel: &[Vec<bool>],
) -> Result<usize, Refused> {
    validate_z2_set(dom, "invalid domain Z2Set in count_equivariant_selectors")?;
    validate_z2_set(cod, "invalid codomain Z2Set in count_equivariant_selectors")?;
    if rel.len() != dom.size {
        return Err(Refused::InvalidModel { reason: "relation row count mismatch in count_equivariant_selectors" });
    }
    for row in rel {
        if row.len() != cod.size {
            return Err(Refused::InvalidModel { reason: "relation column count mismatch in count_equivariant_selectors" });
        }
    }
    let maps = all_maps(dom.size, cod.size)?;
    let mut count: usize = 0;
    for f in &maps {
        let mut ok = true;
        for i in 0..dom.size {
            let fi = *slice_ref(f, i, "selector f[i]")?;
            if !matrix_entry(rel, i, fi)? {
                ok = false;
                break;
            }
            let ai = *slice_ref(&dom.act, i, "selector act_I[i]")?;
            let fai = *slice_ref(f, ai, "selector f[act_I[i]]")?;
            let afi = *slice_ref(&cod.act, fi, "selector act_Y[f[i]]")?;
            if fai != afi {
                ok = false;
                break;
            }
        }
        if ok {
            count = ck_add(count, 1, "count_equivariant_selectors inc")?;
        }
    }
    Ok(count)
}

/// Summary of the `OWE-200` `Z/2`-equivariant selector census (`|I| in 1..=2`, `|Y| in 2..=4`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EquivariantChoiceCensus {
    pub z2_pair_contexts: usize,
    pub equivariant_relations: usize,
    /// Equivariant relations where every `i` has exact fibre size `1`.
    pub total_single_valued_relations: usize,
    /// Single-valued equivariant relations that fail to have a unique equivariant selector (`0`).
    pub unique_choice_failures: usize,
    /// Equivariant relations where every `i` has exact fibre size `2`.
    pub unordered_two_fibre_relations: usize,
    /// Unordered two-fibre equivariant relations admitting `>= 1` equivariant selector.
    pub two_fibre_with_selector: usize,
    /// Unordered two-fibre equivariant relations admitting `0` equivariant selectors.
    pub two_fibre_without_selector: usize,
    /// Equivariant relations where every `i` is inhabited and forms a single `Z/2`-orbit in `Y`
    /// (`forall y1 y2 in R[i], y2 == y1 || y2 == act_Y(y1)`) yet `0` equivariant selectors exist.
    pub orbit_unique_without_selector: usize,
}

/// Exhaustively enumerate `Z/2`-equivariant relations from `I` (`|I| in 1..=2`) to
/// `Y` (`|Y| in 2..=4`) and compare equivariant `UniqueChoice` against `BinarySelection`.
pub fn equivariant_choice_census() -> Result<EquivariantChoiceCensus, Refused> {
    let mut domains: Vec<Z2Set> = Vec::new();
    for ni in 1..=2 {
        domains.extend(all_z2_sets(ni)?);
    }
    let mut codomains: Vec<Z2Set> = Vec::new();
    for ny in 2..=4 {
        codomains.extend(all_z2_sets(ny)?);
    }

    let mut z2_pair_contexts: usize = 0;
    let mut equivariant_relations: usize = 0;
    let mut total_single_valued_relations: usize = 0;
    let mut unique_choice_failures: usize = 0;
    let mut unordered_two_fibre_relations: usize = 0;
    let mut two_fibre_with_selector: usize = 0;
    let mut two_fibre_without_selector: usize = 0;
    let mut orbit_unique_without_selector: usize = 0;

    for dom in &domains {
        for cod in &codomains {
            z2_pair_contexts = ck_add(z2_pair_contexts, 1, "z2_pair_contexts")?;
            let cells = ck_mul(dom.size, cod.size, "z2 cells")?;
            let cells_u32 = ck_u32(cells, "z2 cells u32")?;
            let total_rels = ck_pow(2, cells_u32, "z2 total_rels")?;

            for mask in 0..total_rels {
                let mask_u32 = ck_u32(mask, "z2 mask u32")?;
                let mut rel = vec![vec![false; cod.size]; dom.size];
                for i in 0..dom.size {
                    let row_base = ck_mul(i, cod.size, "z2 row_base")?;
                    for y in 0..cod.size {
                        let bit_pos = ck_add(row_base, y, "z2 bit_pos")?;
                        let bit_u32 = ck_u32(bit_pos, "z2 bit_u32")?;
                        let shifted = ck_shr_u32(mask_u32, bit_u32, "z2 shr")?;
                        if (shifted & 1) == 1 {
                            set_matrix_entry(&mut rel, i, y, true)?;
                        }
                    }
                }

                // Check Z/2-equivariance of R: R(act_I(i), act_Y(y)) == R(i, y)
                let mut is_equiv = true;
                for i in 0..dom.size {
                    let ai = *slice_ref(&dom.act, i, "z2 act_I[i]")?;
                    for y in 0..cod.size {
                        let ay = *slice_ref(&cod.act, y, "z2 act_Y[y]")?;
                        if matrix_entry(&rel, ai, ay)? != matrix_entry(&rel, i, y)? {
                            is_equiv = false;
                            break;
                        }
                    }
                    if !is_equiv {
                        break;
                    }
                }
                if !is_equiv {
                    continue;
                }
                equivariant_relations = ck_add(equivariant_relations, 1, "z2 equivariant_relations")?;

                let mut all_fibre_one = true;
                let mut all_fibre_two = true;
                let mut all_orbit_unique = true;
                for i in 0..dom.size {
                    let mut members: Vec<usize> = Vec::new();
                    for y in 0..cod.size {
                        if matrix_entry(&rel, i, y)? {
                            members.push(y);
                        }
                    }
                    if members.len() != 1 {
                        all_fibre_one = false;
                    }
                    if members.len() != 2 {
                        all_fibre_two = false;
                    }
                    if members.is_empty() {
                        all_orbit_unique = false;
                    } else {
                        let y0 = *slice_ref(&members, 0, "z2 y0")?;
                        let ay0 = *slice_ref(&cod.act, y0, "z2 act_Y[y0]")?;
                        for &ym in &members {
                            if ym != y0 && ym != ay0 {
                                all_orbit_unique = false;
                                break;
                            }
                        }
                    }
                }

                if all_fibre_one || all_fibre_two || all_orbit_unique {
                    let selectors = count_equivariant_selectors(dom, cod, &rel)?;
                    if all_fibre_one {
                        total_single_valued_relations =
                            ck_add(total_single_valued_relations, 1, "z2 single_valued")?;
                        if selectors != 1 {
                            unique_choice_failures =
                                ck_add(unique_choice_failures, 1, "z2 unique_choice_failures")?;
                        }
                    }
                    if all_fibre_two {
                        unordered_two_fibre_relations =
                            ck_add(unordered_two_fibre_relations, 1, "z2 two_fibre")?;
                        if selectors >= 1 {
                            two_fibre_with_selector =
                                ck_add(two_fibre_with_selector, 1, "z2 two_fibre_with_selector")?;
                        } else {
                            two_fibre_without_selector =
                                ck_add(two_fibre_without_selector, 1, "z2 two_fibre_without_selector")?;
                        }
                    }
                    if all_orbit_unique && selectors == 0 {
                        orbit_unique_without_selector =
                            ck_add(orbit_unique_without_selector, 1, "z2 orbit_unique_without_selector")?;
                    }
                }
            }
        }
    }

    Ok(EquivariantChoiceCensus {
        z2_pair_contexts,
        equivariant_relations,
        total_single_valued_relations,
        unique_choice_failures,
        unordered_two_fibre_relations,
        two_fibre_with_selector,
        two_fibre_without_selector,
        orbit_unique_without_selector,
    })
}
