//! Protected queries, character extension, annihilator closure and refinement
//! factorization on finite carriers (TFQ-0642, TFQ-0643, TFQ-0644, TFQ-0645).
//!
//! A finite source carrier is the index set `0..len`; a map out of it is a slice.

use crate::ExactRat;

fn same_len(a: usize, b: usize) -> Result<(), &'static str> {
    if a == b {
        Ok(())
    } else {
        Err("carrier length mismatch refused")
    }
}

// ---------------------------------------------------------------------------
// TFQ-0642  WitnessedDifference.PresentationCompletion
// Lean: `imagePresentation`, `RelativeControl`, `relative_control_fiber_constant`,
//       `imageQuery`, `imageQuery_agrees`.
// Provenance: new (written from the Lean module; no legacy Rust source).
// ---------------------------------------------------------------------------

/// TFQ-0642, `RelativeControl` at one tolerance: a `delta > 0` such that
/// `dist_p(p x, p x') < delta` forces `dist_y(q x, q x') < eps` on the carrier,
/// or `None` when no positive `delta` works. The returned `delta` is the least
/// presented distance over the pairs whose answers are at least `eps` apart
/// (`1` when there is no such pair).
pub fn control_delta<P, Y>(
    p: &[P],
    q: &[Y],
    dist_p: impl Fn(&P, &P) -> i128,
    dist_y: impl Fn(&Y, &Y) -> i128,
    eps: i128,
) -> Result<Option<i128>, &'static str> {
    same_len(p.len(), q.len())?;
    if eps <= 0 {
        return Err("non-positive tolerance refused");
    }
    let mut least: Option<i128> = None;
    for x in 0..p.len() {
        for y in 0..p.len() {
            if dist_y(&q[x], &q[y]) >= eps {
                let d = dist_p(&p[x], &p[y]);
                least = Some(match least {
                    Some(m) if m <= d => m,
                    _ => d,
                });
            }
        }
    }
    Ok(match least {
        None => Some(1),
        Some(m) if m > 0 => Some(m),
        Some(_) => None,
    })
}

/// TFQ-0642, `RelativeControl` for every positive integer tolerance. Distances
/// are integers, so the pairs that matter at tolerance `eps >= 1` are among those
/// that matter at tolerance `1`; deciding tolerance `1` decides all of them.
pub fn relative_control<P, Y>(
    p: &[P],
    q: &[Y],
    dist_p: impl Fn(&P, &P) -> i128,
    dist_y: impl Fn(&Y, &Y) -> i128,
) -> Result<bool, &'static str> {
    Ok(control_delta(p, q, dist_p, dist_y, 1)?.is_some())
}

/// First pair `x, x'` with `p x = p x'` and `q x != q x'`, if any.
pub fn separated_fiber<P: PartialEq, Y: PartialEq>(
    p: &[P],
    q: &[Y],
) -> Result<Option<(usize, usize)>, &'static str> {
    same_len(p.len(), q.len())?;
    for x in 0..p.len() {
        for y in 0..p.len() {
            if p[x] == p[y] && q[x] != q[y] {
                return Ok(Some((x, y)));
            }
        }
    }
    Ok(None)
}

/// TFQ-0642, conclusion of `relative_control_fiber_constant`: `q` is constant on
/// the fibres of `p`.
pub fn fiber_constant<P: PartialEq, Y: PartialEq>(p: &[P], q: &[Y]) -> Result<bool, &'static str> {
    Ok(separated_fiber(p, q)?.is_none())
}

/// Hypotheses `distY_pos` and `distP_self` of `relative_control_fiber_constant`,
/// checked on the values that occur.
pub fn distance_hypotheses<P, Y: PartialEq>(
    p: &[P],
    q: &[Y],
    dist_p: impl Fn(&P, &P) -> i128,
    dist_y: impl Fn(&Y, &Y) -> i128,
) -> Result<bool, &'static str> {
    same_len(p.len(), q.len())?;
    for x in 0..p.len() {
        if dist_p(&p[x], &p[x]) != 0 {
            return Ok(false);
        }
        for y in 0..p.len() {
            if q[x] != q[y] && dist_y(&q[x], &q[y]) <= 0 {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// TFQ-0642, the image subtype `{ s // exists x, p x = s }` as the list of
/// distinct presented values in order of first occurrence.
pub fn image_points<P: Clone + PartialEq>(p: &[P]) -> Vec<P> {
    let mut out: Vec<P> = Vec::new();
    for s in p {
        if !out.contains(s) {
            out.push(s.clone());
        }
    }
    out
}

/// The first-witness selector on `image_points(p)`.
pub fn first_witness_selector<P: Clone + PartialEq>(p: &[P]) -> Vec<usize> {
    image_points(p)
        .iter()
        .map(|s| p.iter().position(|t| t == s).unwrap_or(0))
        .collect()
}

/// Hypothesis `hsel` of `imageQuery_agrees`: `p (sel s) = s` for every image point.
pub fn selector_is_section<P: Clone + PartialEq>(p: &[P], sel: &[usize]) -> Result<bool, &'static str> {
    let image = image_points(p);
    same_len(image.len(), sel.len())?;
    for (s, &x) in image.iter().zip(sel) {
        if x >= p.len() {
            return Err("selector leaves the carrier");
        }
        if p[x] != *s {
            return Ok(false);
        }
    }
    Ok(true)
}

/// TFQ-0642, `imageQuery`: the answer `q (sel s)` at every image point.
pub fn image_query<P: Clone + PartialEq, Y: Clone>(
    p: &[P],
    q: &[Y],
    sel: &[usize],
) -> Result<Vec<(P, Y)>, &'static str> {
    same_len(p.len(), q.len())?;
    let image = image_points(p);
    same_len(image.len(), sel.len())?;
    let mut out = Vec::with_capacity(image.len());
    for (s, &x) in image.into_iter().zip(sel) {
        if x >= q.len() {
            return Err("selector leaves the carrier");
        }
        out.push((s, q[x].clone()));
    }
    Ok(out)
}

/// TFQ-0642, conclusion of `imageQuery_agrees`:
/// `imageQuery p q sel (imagePresentation p x) = q x` for every `x`.
pub fn image_query_agrees<P: Clone + PartialEq, Y: Clone + PartialEq>(
    p: &[P],
    q: &[Y],
    sel: &[usize],
) -> Result<bool, &'static str> {
    let table = image_query(p, q, sel)?;
    for x in 0..p.len() {
        match table.iter().find(|(s, _)| *s == p[x]) {
            Some((_, y)) if *y == q[x] => {}
            _ => return Ok(false),
        }
    }
    Ok(true)
}

// ---------------------------------------------------------------------------
// TFQ-0643  WitnessedDifference.PresentationDuality
// Lean: `RelativeControlCircle`, `character_pc_of_lipschitz` (the identity on
//       the control statement; use `relative_control` above),
//       `unique_character_extension_to_completion`.
// Provenance: new (written from the Lean module). The Lean "completion" is the
// image subtype of a discrete presentation; nothing topological is built.
// ---------------------------------------------------------------------------

/// TFQ-0643: `f` is defined exactly once at every image point of `p` and
/// satisfies `f (imagePresentation p x) = chi x` (hypothesis `hf`).
pub fn is_character_extension<P: Clone + PartialEq>(
    p: &[P],
    chi: &[i128],
    f: &[(P, i128)],
) -> Result<bool, &'static str> {
    same_len(p.len(), chi.len())?;
    let image = image_points(p);
    if f.len() != image.len() {
        return Ok(false);
    }
    for s in &image {
        if f.iter().filter(|(t, _)| t == s).count() != 1 {
            return Ok(false);
        }
    }
    for x in 0..p.len() {
        match f.iter().find(|(s, _)| *s == p[x]) {
            Some((_, v)) if *v == chi[x] => {}
            _ => return Ok(false),
        }
    }
    Ok(true)
}

/// TFQ-0643: the extension of `chi` to the image of `p`, refused when `chi`
/// separates a fibre of `p` (then no extension exists). By
/// `unique_character_extension_to_completion` any other extension equals it.
pub fn character_extension<P: Clone + PartialEq>(
    p: &[P],
    chi: &[i128],
) -> Result<Vec<(P, i128)>, &'static str> {
    if !fiber_constant(p, chi)? {
        return Err("character separates a presentation fibre: no extension");
    }
    image_query(p, chi, &first_witness_selector(p))
}

/// TFQ-0643, `unique_character_extension_to_completion` on an instance: two
/// extensions agree at every image point. `Err` when either is not an extension.
pub fn extensions_agree<P: Clone + PartialEq>(
    p: &[P],
    chi: &[i128],
    f: &[(P, i128)],
    g: &[(P, i128)],
) -> Result<bool, &'static str> {
    if !is_character_extension(p, chi, f)? || !is_character_extension(p, chi, g)? {
        return Err("not an extension of the character");
    }
    for (s, v) in f {
        match g.iter().find(|(t, _)| t == s) {
            Some((_, w)) if w == v => {}
            _ => return Ok(false),
        }
    }
    Ok(true)
}

// ---------------------------------------------------------------------------
// TFQ-0644  WitnessedDifference.ProtectedCharacterQuotient
// Lean: `CharacterVanishesOn`, `doubleAnnihilator`, `subgroup_le_doubleAnnihilator`,
//       `characterClosure`, `character_vanishes_closure_iff`.
// Provenance: new (written from the Lean module).
// Difference from Lean, kept explicit: the Lean closure quantifies over every
// function `H -> Rat`. Here the closure is taken relative to an explicit finite
// family of rational-valued functions on a finite carrier. Both Lean statements
// hold verbatim for such a family; with `indicator_family` the relative closure
// is the Lean closure on a finite carrier (and equals the predicate itself).
// ---------------------------------------------------------------------------

/// TFQ-0644, `CharacterVanishesOn`.
pub fn vanishes_on(n: &[bool], chi: &[ExactRat]) -> Result<bool, &'static str> {
    same_len(n.len(), chi.len())?;
    Ok(n.iter().zip(chi).all(|(&inside, v)| !inside || *v == ExactRat::zero()))
}

/// TFQ-0644, `characterClosure` (definitionally `doubleAnnihilator`) relative to
/// `family`: the points killed by every member of the family that kills `n`.
pub fn character_closure(n: &[bool], family: &[Vec<ExactRat>]) -> Result<Vec<bool>, &'static str> {
    let mut closure = vec![true; n.len()];
    for chi in family {
        if vanishes_on(n, chi)? {
            for (slot, v) in closure.iter_mut().zip(chi) {
                if *v != ExactRat::zero() {
                    *slot = false;
                }
            }
        }
    }
    Ok(closure)
}

/// The indicator functions of the points of a finite carrier.
pub fn indicator_family(size: usize) -> Vec<Vec<ExactRat>> {
    (0..size)
        .map(|y| {
            (0..size)
                .map(|x| if x == y { ExactRat::one() } else { ExactRat::zero() })
                .collect()
        })
        .collect()
}

/// TFQ-0644, `subgroup_le_doubleAnnihilator`: `n` is contained in `closure`.
pub fn predicate_le(n: &[bool], closure: &[bool]) -> Result<bool, &'static str> {
    same_len(n.len(), closure.len())?;
    Ok(n.iter().zip(closure).all(|(&a, &b)| !a || b))
}

/// TFQ-0644, `character_vanishes_closure_iff` for every member of `family`
/// against a candidate closure: vanishing on `closure` iff vanishing on `n`.
pub fn vanishes_closure_iff(
    n: &[bool],
    closure: &[bool],
    family: &[Vec<ExactRat>],
) -> Result<bool, &'static str> {
    for chi in family {
        if vanishes_on(closure, chi)? != vanishes_on(n, chi)? {
            return Ok(false);
        }
    }
    Ok(true)
}

// ---------------------------------------------------------------------------
// TFQ-0645  WitnessedDifference.RefinementFactorization
// Lean: `RespectsKernel`, `factorization_requires_kernel`, `section_factorization`,
//       `surjective_factorization_iff`, `separated_fiber_refutes_factorization`,
//       `collapsed_bool_identity_does_not_factor`, `ContextSystem`, `ContextHom`,
//       `ContextCongruent`, `reflecting_unit_requires_source_congruence`,
//       `contextual_factorization`.
// Provenance: new (written from the Lean module). As in Lean, nothing here says
// that a minimal refinement exists or defines a reflector.
// ---------------------------------------------------------------------------

/// TFQ-0645, `RespectsKernel`: `eta x = eta y` forces `f x = f y`.
pub fn respects_kernel<M: PartialEq>(eta: &[usize], f: &[M]) -> Result<bool, &'static str> {
    Ok(separated_fiber(eta, f)?.is_none())
}

/// TFQ-0645: `g (eta x) = f x` for every `x`.
pub fn is_factor<M: PartialEq>(eta: &[usize], f: &[M], g: &[M]) -> Result<bool, &'static str> {
    same_len(eta.len(), f.len())?;
    for x in 0..eta.len() {
        if eta[x] >= g.len() {
            return Err("refinement value outside the declared target");
        }
        if g[eta[x]] != f[x] {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Hypothesis `hsection`: `eta (sect y) = y` for every `y` of the target.
pub fn is_section(eta: &[usize], sect: &[usize]) -> Result<bool, &'static str> {
    for (y, &x) in sect.iter().enumerate() {
        if x >= eta.len() {
            return Err("section leaves the source carrier");
        }
        if eta[x] != y {
            return Ok(false);
        }
    }
    Ok(true)
}

/// TFQ-0645, `section_factorization`: the factor `g y = f (sect y)`. Refused when
/// `sect` is not a section or when `f` does not respect the kernel of `eta`
/// (`separated_fiber_refutes_factorization`: then no factor exists).
pub fn section_factorization<M: Clone + PartialEq>(
    eta: &[usize],
    f: &[M],
    sect: &[usize],
) -> Result<Vec<M>, &'static str> {
    same_len(eta.len(), f.len())?;
    if !is_section(eta, sect)? {
        return Err("declared section is not a section of the refinement");
    }
    if !respects_kernel(eta, f)? {
        return Err("map separates a refinement fibre: no factorization");
    }
    Ok(sect.iter().map(|&x| f[x].clone()).collect())
}

/// TFQ-0645, `ContextSystem` on the carrier `0..size`: a declared profile
/// relation and one action table per context.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ContextSystem {
    same_profile: Vec<Vec<bool>>,
    action: Vec<Vec<usize>>,
}

impl ContextSystem {
    pub fn new(same_profile: Vec<Vec<bool>>, action: Vec<Vec<usize>>) -> Result<Self, &'static str> {
        let size = same_profile.len();
        if same_profile.iter().any(|row| row.len() != size) {
            return Err("profile relation is not square");
        }
        for table in &action {
            if table.len() != size || table.iter().any(|&y| y >= size) {
                return Err("context action leaves the carrier");
            }
        }
        Ok(Self { same_profile, action })
    }

    pub fn size(&self) -> usize {
        self.same_profile.len()
    }

    pub fn contexts(&self) -> usize {
        self.action.len()
    }

    /// TFQ-0645, `ContextCongruent`.
    pub fn context_congruent(&self) -> bool {
        let n = self.size();
        self.action.iter().all(|table| {
            (0..n).all(|x| (0..n).all(|y| !self.same_profile[x][y] || self.same_profile[table[x]][table[y]]))
        })
    }
}

fn check_map(s: &ContextSystem, t: &ContextSystem, map: &[usize]) -> Result<(), &'static str> {
    if s.contexts() != t.contexts() {
        return Err("context sets differ");
    }
    if map.len() != s.size() || map.iter().any(|&y| y >= t.size()) {
        return Err("map does not go between the declared carriers");
    }
    Ok(())
}

/// TFQ-0645, the two fields of `ContextHom`: profile preservation and
/// intertwining with every context action.
pub fn is_context_hom(s: &ContextSystem, t: &ContextSystem, map: &[usize]) -> Result<bool, &'static str> {
    check_map(s, t, map)?;
    let n = s.size();
    for x in 0..n {
        for y in 0..n {
            if s.same_profile[x][y] && !t.same_profile[map[x]][map[y]] {
                return Ok(false);
            }
        }
        for c in 0..s.contexts() {
            if map[s.action[c][x]] != t.action[c][map[x]] {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// Hypothesis `hreflect`: `T.sameProfile (eta x) (eta y)` forces `S.sameProfile x y`.
pub fn reflects_profile(s: &ContextSystem, t: &ContextSystem, map: &[usize]) -> Result<bool, &'static str> {
    check_map(s, t, map)?;
    let n = s.size();
    Ok((0..n).all(|x| (0..n).all(|y| !t.same_profile[map[x]][map[y]] || s.same_profile[x][y])))
}

/// TFQ-0645, `contextual_factorization`: the factor `g = f . sect` as a map of
/// carriers, returned only when every hypothesis of the theorem holds on the
/// instance; the conclusion (`g` is a `ContextHom` and `g . eta = f`) is then
/// rechecked rather than assumed.
pub fn contextual_factorization(
    s: &ContextSystem,
    t: &ContextSystem,
    n: &ContextSystem,
    eta: &[usize],
    f: &[usize],
    sect: &[usize],
) -> Result<Vec<usize>, &'static str> {
    if !is_context_hom(s, t, eta)? || !is_context_hom(s, n, f)? {
        return Err("unit or target map is not a contextual morphism");
    }
    if sect.len() != t.size() {
        return Err("section is not defined on the whole refinement");
    }
    if !reflects_profile(s, t, eta)? {
        return Err("unit does not reflect profiles");
    }
    let g = section_factorization(eta, f, sect)?;
    if !is_context_hom(t, n, &g)? || !is_factor(eta, f, &g)? {
        return Err("factor failed its recheck");
    }
    Ok(g)
}
