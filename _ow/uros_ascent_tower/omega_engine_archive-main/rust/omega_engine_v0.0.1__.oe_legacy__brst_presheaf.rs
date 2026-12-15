
use std::collections::{BTreeMap, BTreeSet};

use crate::ascent::lambdas::l079::presheaf::Presheaf;
use crate::ascent::lambdas::l097::linear::Parity;
use crate::ascent::lambdas::l097_1::bv_algebra::{BVComplex, GhostNumber};
use crate::ascent::lambdas::l161::structcat::{FiniteCategory, Mor, Obj};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct GhostContext {
    pub min_ghost: GhostNumber,
    pub max_ghost: GhostNumber,
}

impl GhostContext {
    pub fn new(min: GhostNumber, max: GhostNumber) -> Self {
        assert!(min <= max, "Invalid context: min > max");
        Self {
            min_ghost: min,
            max_ghost: max,
        }
    }

    pub fn point(n: GhostNumber) -> Self {
        Self::new(n, n)
    }

    pub fn contains(&self, other: &Self) -> bool {
        self.min_ghost <= other.min_ghost && other.max_ghost <= self.max_ghost
    }

    pub fn width(&self) -> usize {
        (self.max_ghost - self.min_ghost + 1) as usize
    }

    pub fn to_obj_name(&self) -> String {
        format!("gh[{},{}]", self.min_ghost, self.max_ghost)
    }
}

pub fn brst_context_category(contexts: &[GhostContext]) -> FiniteCategory {
    let mut cat = FiniteCategory::default();

    {
        let mut __iter = (contexts).into_iter();
        loop {
            match __iter.next() {
                Some(ctx) => {
                    cat.add_object(&ctx.to_obj_name());
                }
                None => break,
            }
        }
    }

    {
        let mut __iter = (contexts.iter().enumerate()).into_iter();
        loop {
            match __iter.next() {
                Some((i, ctx_i)) => {
                    {
                        let mut __iter = (contexts.iter().enumerate()).into_iter();
                        loop {
                            match __iter.next() {
                                Some((j, ctx_j)) => {
                                    if i != j && ctx_j.contains(ctx_i) {
                                        let mor_name = format!("incl_{}_{}", i, j);
                                        cat.add_morphism(
                                            &mor_name,
                                            &ctx_j.to_obj_name(),
                                            &ctx_i.to_obj_name(),
                                        );
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                }
                None => break,
            }
        }
    }

    let all_mors: Vec<Mor> = cat.morphisms.iter().cloned().collect();
    {
        let mut __iter = (&all_mors).into_iter();
        loop {
            match __iter.next() {
                Some(m1) => {
                    {
                        let mut __iter = (&all_mors).into_iter();
                        loop {
                            match __iter.next() {
                                Some(m2) => {
                                    if m1.tgt != m2.src {
                                        continue;
                                    }
                                    let result = all_mors
                                        .iter()
                                        .find(|m| m.src == m1.src && m.tgt == m2.tgt);
                                    if let Some(r) = result {
                                        cat.set_composition(&m1.name, &m2.name, &r.name);
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                }
                None => break,
            }
        }
    }

    {
        let mut __iter = (contexts).into_iter();
        loop {
            match __iter.next() {
                Some(ctx) => {
                    let _id_name = format!("id_{}", ctx.to_obj_name());
                    if let Some(id) = cat.id_of.get(&ctx.to_obj_name()).cloned() {
                        cat.set_composition(&id, &id, &id);
                    }
                }
                None => break,
            }
        }
    }

    cat
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BRSTCohomologyElement {
    pub id: String,
    pub ghost_number: GhostNumber,
    pub parity: Parity,
}

impl BRSTCohomologyElement {
    pub fn new(id: &str, ghost_number: GhostNumber, parity: Parity) -> Self {
        Self {
            id: id.to_string(),
            ghost_number,
            parity,
        }
    }
}

pub struct BRSTPresheaf {
    complex: BVComplex,
    cohomology: BTreeMap<GhostNumber, BTreeSet<BRSTCohomologyElement>>,
    contexts: Vec<GhostContext>,
}

impl BRSTPresheaf {
    pub fn from_complex(complex: BVComplex) -> Self {
        let mut cohomology: BTreeMap<GhostNumber, BTreeSet<BRSTCohomologyElement>> =
            BTreeMap::new();

        {
            let mut __iter = (&complex.fields).into_iter();
            loop {
                match __iter.next() {
                    Some(field) => {
                        let elem = BRSTCohomologyElement::new(
                            &format!("[{}]", field.name),
                            field.grading.ghost_number,
                            field.grading.total_parity(),
                        );
                        cohomology
                            .entry(field.grading.ghost_number)
                            .or_default()
                            .insert(elem);
                    }
                    None => break,
                }
            }
        }

        let ghost_nums: Vec<GhostNumber> = cohomology.keys().cloned().collect();
        let mut contexts = Vec::new();

        {
            let mut __iter = (&ghost_nums).into_iter();
            loop {
                match __iter.next() {
                    Some(&n) => {
                        contexts.push(GhostContext::point(n));
                    }
                    None => break,
                }
            }
        }

        if let (Some(&min), Some(&max)) = (ghost_nums.iter().min(), ghost_nums.iter().max()) {
            contexts.push(GhostContext::new(min, max));
        }

        Self {
            complex,
            cohomology,
            contexts,
        }
    }

    pub fn context_category(&self) -> FiniteCategory {
        brst_context_category(&self.contexts)
    }

    pub fn contexts(&self) -> &[GhostContext] {
        &self.contexts
    }

    pub fn cohomology_at(&self, n: GhostNumber) -> &BTreeSet<BRSTCohomologyElement> {
        static EMPTY: BTreeSet<BRSTCohomologyElement> = BTreeSet::new();
        self.cohomology.get(&n).unwrap_or(&EMPTY)
    }

    pub fn complex(&self) -> &BVComplex {
        &self.complex
    }
}

impl Presheaf for BRSTPresheaf {
    type Element = BRSTCohomologyElement;

    fn ob_map(&self, c: &Obj) -> BTreeSet<Self::Element> {
        let name = &c.0;
        if let Some(ctx) = self.contexts.iter().find(|ctx| ctx.to_obj_name() == *name) {
            let mut result = BTreeSet::new();
            {
                let mut __iter = (ctx.min_ghost..=ctx.max_ghost).into_iter();
                loop {
                    match __iter.next() {
                        Some(n) => {
                            if let Some(elems) = self.cohomology.get(&n) {
                                result.extend(elems.iter().cloned());
                            }
                        }
                        None => break,
                    }
                }
            }
            result
        } else {
            BTreeSet::new()
        }
    }

    fn mor_map(&self, f: &Mor, y: &Self::Element) -> Option<Self::Element> {
        let tgt_name = &f.tgt.0;
        if let Some(tgt_ctx) = self
            .contexts
            .iter()
            .find(|ctx| ctx.to_obj_name() == *tgt_name)
        {
            if y.ghost_number >= tgt_ctx.min_ghost && y.ghost_number <= tgt_ctx.max_ghost {
                Some(y.clone())
            } else {
                None // Element not in restricted context
            }
        } else {
            None
        }
    }
}

pub fn brst_cohomology_dimension(presheaf: &BRSTPresheaf) -> BTreeMap<GhostNumber, usize> {
    presheaf
        .cohomology
        .iter()
        .map(|(n, elems)| (*n, elems.len()))
        .collect()
}

pub fn check_presheaf_identity(presheaf: &BRSTPresheaf) -> bool {
    let cat = presheaf.context_category();

    {
        let mut __iter = (presheaf.contexts()).into_iter();
        loop {
            match __iter.next() {
                Some(ctx) => {
                    let obj = Obj(ctx.to_obj_name());
                    let elements = presheaf.ob_map(&obj);

                    if let Some(id_name) = cat.id_of.get(&ctx.to_obj_name()) {
                        let id_mor = cat.morphisms.iter().find(|m| &m.name == id_name);
                        if let Some(id) = id_mor {
                            {
                                let mut __iter = (&elements).into_iter();
                                loop {
                                    match __iter.next() {
                                        Some(elem) => {
                                            let mapped = presheaf.mor_map(id, elem);
                                            if mapped.as_ref() != Some(elem) {
                                                return false;
                                            }
                                        }
                                        None => break,
                                    }
                                }
                            }
                        }
                    }
                }
                None => break,
            }
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_ghost_context_creation() {
        let ctx = GhostContext::new(-1, 2);
        assert_eq!(ctx.min_ghost, -1);
        assert_eq!(ctx.max_ghost, 2);
        assert_eq!(ctx.width(), 4);
    }

    #[test]
    fn test_ghost_context_containment() {
        let big = GhostContext::new(-2, 2);
        let small = GhostContext::new(0, 1);
        let point = GhostContext::point(0);

        assert!(big.contains(&small));
        assert!(big.contains(&point));
        assert!(small.contains(&point));
        assert!(!small.contains(&big));
    }

    #[test]
    fn test_brst_presheaf_from_yang_mills() {
        let complex = BVComplex::yang_mills();
        let presheaf = BRSTPresheaf::from_complex(complex);

        assert!(!presheaf.cohomology.is_empty());

        assert!(
            !presheaf.cohomology_at(0).is_empty(),
            "Should have gh=0 elements"
        );
        assert!(
            !presheaf.cohomology_at(1).is_empty(),
            "Should have gh=1 elements"
        );
    }

    #[test]
    fn test_brst_presheaf_satisfies_identity() {
        let complex = BVComplex::yang_mills();
        let presheaf = BRSTPresheaf::from_complex(complex);

        assert!(
            check_presheaf_identity(&presheaf),
            "BRST presheaf must satisfy P(id) = id"
        );
    }

    #[test]
    fn test_brst_presheaf_ob_map() {
        let complex = BVComplex::yang_mills();
        let presheaf = BRSTPresheaf::from_complex(complex);

        let ctx_0 = GhostContext::point(0);
        let obj = Obj(ctx_0.to_obj_name());
        let elements = presheaf.ob_map(&obj);

        assert!(!elements.is_empty());
        assert!(elements.iter().all(|e| e.ghost_number == 0));
    }

    #[test]
    fn test_brst_presheaf_restriction() {
        let complex = BVComplex::yang_mills();
        let presheaf = BRSTPresheaf::from_complex(complex);

        let elem = BRSTCohomologyElement::new("test", 0, Parity::Even);

        let mor = Mor {
            name: "test_incl".to_string(),
            src: Obj("gh[-2,2]".to_string()),
            tgt: Obj("gh[0,0]".to_string()),
        };

        let restricted = presheaf.mor_map(&mor, &elem);
        assert_eq!(
            restricted,
            Some(elem.clone()),
            "Element at gh=0 should survive restriction to gh=0"
        );

        let elem_1 = BRSTCohomologyElement::new("test", 1, Parity::Odd);
        let restricted_1 = presheaf.mor_map(&mor, &elem_1);
        assert_eq!(
            restricted_1, None,
            "Element at gh=1 should not survive restriction to gh=0"
        );
    }

    #[test]
    fn test_brst_cohomology_dimension() {
        let complex = BVComplex::yang_mills();
        let presheaf = BRSTPresheaf::from_complex(complex);
        let dims = brst_cohomology_dimension(&presheaf);

        assert!(dims.contains_key(&0), "Should have dimension at gh=0");
        assert!(dims.contains_key(&1), "Should have dimension at gh=1");

        let complex_counts = presheaf.complex().field_count_by_ghost_number();
        {
            let mut __iter = (&dims).into_iter();
            loop {
                match __iter.next() {
                    Some((n, &dim)) => {
                        assert_eq!(dim, complex_counts.get(n).copied().unwrap_or(0));
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_context_category_structure() {
        let contexts = vec![
            GhostContext::point(0),
            GhostContext::point(1),
            GhostContext::new(0, 1),
        ];
        let cat = brst_context_category(&contexts);

        assert_eq!(cat.objects.len(), 3);

        assert!(cat.morphisms.len() >= 5); // 3 identities + 2 inclusions
    }
}
