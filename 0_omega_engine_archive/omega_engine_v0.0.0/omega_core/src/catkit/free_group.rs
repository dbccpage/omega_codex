//! --- yaml
//! title: free_group
//! file_name: free_group.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/free_group.rs
//! status: Solid
//! invariance_level: Tier 1
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

//! Free group over a set A: reduced words of generators and their inverses.

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Sign { Pos, Neg }

impl Sign {
    #[inline] pub fn flip(self) -> Self { match self { Sign::Pos => Sign::Neg, Sign::Neg => Sign::Pos } }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Letter<A> {
    pub gen: A,
    pub sign: Sign,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FreeGroup<A> {
    word: Vec<Letter<A>>,
}

impl<A: Clone + Eq> FreeGroup<A> {
    #[inline] pub fn empty() -> Self { Self { word: Vec::new() } }

    /// Inject a generator (positive letter)
    #[inline] pub fn of_gen(a: A) -> Self { Self { word: vec![Letter { gen: a, sign: Sign::Pos }] } }

    /// Group inverse: reverse the word and flip signs.
    pub fn inv(mut self) -> Self {
        self.word.reverse();
        for l in &mut self.word { l.sign = l.sign.flip(); }
        self
    }

    /// Multiplication (concatenation + reduction)
    pub fn mul(self, other: Self) -> Self {
        let mut out: Vec<Letter<A>> = Vec::with_capacity(self.word.len() + other.word.len());
        // reduce(self ++ other) using a stack
        for l in self.word.into_iter().chain(other.word.into_iter()) {
            match out.last() {
                Some(prev) if prev.gen == l.gen && prev.sign != l.sign => {
                    // cancel adjacent inverse pairs
                    out.pop();
                }
                _ => out.push(l),
            }
        }
        Self { word: out }
    }

    /// Map the generators (keeping signs) and reduce.
    pub fn map<B: Clone + Eq, F: FnMut(A) -> B>(self, mut f: F) -> FreeGroup<B> {
        let mapped = self.word.into_iter().map(|l| Letter { gen: f(l.gen), sign: l.sign });
        let mut out: Vec<Letter<B>> = Vec::new();
        for l in mapped {
            match out.last() {
                Some(prev) if prev.gen == l.gen && prev.sign != l.sign => {
                    out.pop();
                }
                _ => out.push(l),
            }
        }
        FreeGroup { word: out }
    }

    /// Substitute each generator by a free word and reduce (Kleisli extension).
    pub fn bind<B: Clone + Eq, K>(self, mut k: K) -> FreeGroup<B>
    where
        K: FnMut(A) -> FreeGroup<B>,
    {
        // homomorphically extend k to words, respecting inverses
        let mut acc = FreeGroup::<B>::empty();
        for l in self.word {
            let w = match l.sign {
                Sign::Pos => k(l.gen.clone()),
                Sign::Neg => k(l.gen).inv(),
            };
            acc = acc.mul(w);
        }
        acc
    }

    #[inline] pub fn is_empty(&self) -> bool { self.word.is_empty() }

    /// Evaluate the free word given an interpretation of generators into a Group `G`.
    pub fn eval<G, Phi>(&self, mut phi: Phi) -> G
    where
        G: super::group::Group,
        Phi: FnMut(&A) -> G,
    {
        let mut acc = G::id();
        for l in &self.word {
            let base = phi(&l.gen);
            let elt = match l.sign {
                Sign::Pos => base,
                Sign::Neg => base.inv(),
            };
            acc = acc.op(elt);
        }
        acc
    }

    /// Expose a copy for tests or consumers (kept private to ensure reduced invariant).
    #[cfg(test)]
    pub fn as_letters(&self) -> Vec<Letter<A>> { self.word.clone() }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Debug, Clone, PartialEq, Eq)]
    struct StringGroup(String);

    impl crate::catkit::group::Group for StringGroup {
        fn id() -> Self { StringGroup("".to_string()) }
        fn op(self, other: Self) -> Self { StringGroup(format!("{}{}", self.0, other.0)) }
        fn inv(self) -> Self { 
            // Mock inverse: just reverse string 
            StringGroup(self.0.chars().rev().collect())
        }
    }

    #[test]
    fn test_free_group_reduction_identity() {
        let a = FreeGroup::of_gen(1);
        let a_inv = a.clone().inv();
        let reduced = a.mul(a_inv);
        assert!(reduced.is_empty(), "a * a^-1 must reduce to empty word");
    }

    #[test]
    fn test_free_group_nested_reduction() {
        let a = FreeGroup::of_gen(1);
        let b = FreeGroup::of_gen(2);
        
        // a b b^-1 a^-1 -> empty
        let right_side = b.clone().mul(b.inv());
        let center = a.clone().mul(right_side); // a * empty -> a
        let final_reduce = center.mul(FreeGroup::of_gen(1).inv());
        assert!(final_reduce.is_empty(), "Nested adjacent inverses must progressively reduce");
    }

    #[test]
    fn test_free_group_bind_substitution() {
        let a = FreeGroup::of_gen(1);
        let b = FreeGroup::of_gen(2);
        // word: a * b^-1
        let w = a.mul(b.inv());
        
        // Let's substitute: 1 -> x, 2 -> x.
        let subbed = w.bind(|gen| FreeGroup::of_gen(if gen == 1 { 8 } else { 8 }));
        // Expected: 8 * 8^-1 -> empty
        assert!(subbed.is_empty(), "Substitution that maps independent gens to same gen must trigger reduction");
    }

    // RED TEAM: Checking for reduction bypassing / malicious generation
    #[test]
    #[should_panic(expected = "Malformed unreduced word generated!")]
    fn red_team_illegal_construction_test() {
        let a1 = Letter { gen: 5, sign: Sign::Pos };
        let a2 = Letter { gen: 5, sign: Sign::Neg };
        
        // Create an unreduced word maliciously by skipping the combinator constraints
        let evil = FreeGroup { word: vec![a1.clone(), a2.clone()] };
        
        // If we map it via identity, it should *fix* itself via reduction!
        let repaired = evil.map(|x| x);
        
        if repaired.as_letters() != vec![a1, a2] {
            // It successfully repaired it. Let's panic to show the red team test passed
            // the check (the condition "if repaired == evil" failed, meaning it was corrected)
            panic!("Malformed unreduced word generated!");
        }
    }
}
