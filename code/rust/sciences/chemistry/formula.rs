//! Integer element counts.
//!
//! Addition and subtraction are exact. Nominal mass is the sum of principal-isotope mass numbers.
//! AuthorityEffect: None. Not PROVED. Not GlobalGreen.

use std::collections::BTreeMap;
use std::fmt;

use crate::element::Element;

/// Why a formula count was refused.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FormulaError {
    /// No elements.
    Empty,
    /// A count of zero is not a formula entry.
    ZeroCount(Element),
    /// The same element was given twice.
    Duplicate(Element),
    /// A sum did not fit in `u32`.
    Overflow,
}

impl fmt::Display for FormulaError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Empty => write!(f, "formula has no elements"),
            Self::ZeroCount(element) => write!(f, "zero count for {element:?}"),
            Self::Duplicate(element) => write!(f, "duplicate element {element:?}"),
            Self::Overflow => write!(f, "formula arithmetic overflowed u32"),
        }
    }
}

impl std::error::Error for FormulaError {}

/// Multiset of elements. Absent elements have count zero.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Formula {
    counts: BTreeMap<Element, u32>,
}

impl Formula {
    /// Empty delta. A substance formula cannot use this.
    pub fn empty() -> Self {
        Self {
            counts: BTreeMap::new(),
        }
    }

    /// Build a substance formula. Empty input, zero counts, and duplicate elements are refused.
    pub fn try_from_counts(pairs: &[(Element, u32)]) -> Result<Self, FormulaError> {
        if pairs.is_empty() {
            return Err(FormulaError::Empty);
        }
        let mut counts = BTreeMap::new();
        for (element, count) in pairs {
            if *count == 0 {
                return Err(FormulaError::ZeroCount(*element));
            }
            if counts.insert(*element, *count).is_some() {
                return Err(FormulaError::Duplicate(*element));
            }
        }
        Ok(Self { counts })
    }

    /// Count of one element.
    pub fn count(&self, element: Element) -> u32 {
        self.counts.get(&element).copied().unwrap_or(0)
    }

    /// Total atoms.
    pub fn atom_count(&self) -> Result<u32, FormulaError> {
        let mut total = 0u32;
        for count in self.counts.values() {
            total = total.checked_add(*count).ok_or(FormulaError::Overflow)?;
        }
        Ok(total)
    }

    /// Sum of principal-isotope mass numbers.
    pub fn nominal_mass(&self) -> Result<u32, FormulaError> {
        let mut total = 0u32;
        for (element, count) in &self.counts {
            let part = element
                .nominal_mass_number()
                .checked_mul(*count)
                .ok_or(FormulaError::Overflow)?;
            total = total.checked_add(part).ok_or(FormulaError::Overflow)?;
        }
        Ok(total)
    }

    /// Hill formula. Counts of 1 are omitted.
    pub fn hill(&self) -> String {
        let mut items: Vec<(Element, u32)> = self.counts.iter().map(|(e, n)| (*e, *n)).collect();
        items.sort_by_key(|(element, _)| element.hill_rank());
        let mut out = String::new();
        for (element, count) in items {
            out.push_str(element.symbol());
            if count > 1 {
                out.push_str(&count.to_string());
            }
        }
        out
    }

    /// Element-wise sum.
    pub fn checked_add(&self, other: &Self) -> Result<Self, FormulaError> {
        let mut counts = self.counts.clone();
        for (element, count) in &other.counts {
            let have = counts.get(element).copied().unwrap_or(0);
            let sum = have.checked_add(*count).ok_or(FormulaError::Overflow)?;
            counts.insert(*element, sum);
        }
        Ok(Self { counts })
    }

    /// Element-wise difference. `None` when `other` is not componentwise at most `self`.
    pub fn checked_sub(&self, other: &Self) -> Option<Self> {
        let mut counts = self.counts.clone();
        for (element, count) in &other.counts {
            let have = counts.get(element).copied().unwrap_or(0);
            if *count > have {
                return None;
            }
            let left = have - count;
            if left == 0 {
                counts.remove(element);
            } else {
                counts.insert(*element, left);
            }
        }
        Some(Self { counts })
    }
}

impl fmt::Display for Formula {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.hill())
    }
}

// Origin: code/rust/src/sciences/chemistry/src/formula.rs
// Claim: urn:omega:crates_rs:omega-chemistry:formula:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn refuses_empty_zero_and_duplicate_counts() {
        assert_eq!(
            Formula::try_from_counts(&[]).unwrap_err(),
            FormulaError::Empty
        );
        assert_eq!(
            Formula::try_from_counts(&[(Element::C, 0)]).unwrap_err(),
            FormulaError::ZeroCount(Element::C)
        );
        assert_eq!(
            Formula::try_from_counts(&[(Element::C, 1), (Element::C, 2)]).unwrap_err(),
            FormulaError::Duplicate(Element::C)
        );
    }

    #[test]
    fn dopamine_nominal_mass_and_decarboxylation_arithmetic() {
        let dopa = Formula::try_from_counts(&[
            (Element::C, 9),
            (Element::H, 11),
            (Element::N, 1),
            (Element::O, 4),
        ])
        .unwrap();
        let co2 = Formula::try_from_counts(&[(Element::C, 1), (Element::O, 2)]).unwrap();
        let dopamine = dopa.checked_sub(&co2).unwrap();
        assert_eq!(dopamine.hill(), "C8H11NO2");
        assert_eq!(dopamine.nominal_mass().unwrap(), 153);
        assert_eq!(dopamine.atom_count().unwrap(), 22);
        assert!(Formula::try_from_counts(&[(Element::N, 1)])
            .unwrap()
            .checked_sub(&co2)
            .is_none());
    }

    #[test]
    fn hill_order_puts_carbon_then_hydrogen_then_alphabetical() {
        let taurine = Formula::try_from_counts(&[
            (Element::S, 1),
            (Element::O, 3),
            (Element::H, 7),
            (Element::N, 1),
            (Element::C, 2),
        ])
        .unwrap();
        assert_eq!(taurine.hill(), "C2H7NO3S");
        let water = Formula::try_from_counts(&[(Element::H, 2), (Element::O, 1)]).unwrap();
        assert_eq!(water.hill(), "H2O");
    }
}
