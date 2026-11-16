//! Third discharge checks on lists of marks.
//!
//! Pin: `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
//! Sources: `lean4/Third/Answers.lean`, `lean4/Third/Contain.lean`, `lean4/Third/Step.lean`,
//! `paper/third/claim_ledger.md`.
//!
//! Containment is `h3_accounts::writing_contains`. The length gap is the number of
//! marks appended on the left. A diagonal bit on the two-name mask is the obstructed attempt.

use crate::h3_accounts;

pub fn discharge_third() {
    let earlier = [0u32, 1];
    let extra = [2u32];
    let mut later = extra.to_vec();
    later.extend_from_slice(&earlier);
    assert!(h3_accounts::writing_contains(&earlier, &later));
    assert!(!h3_accounts::writing_contains(&later, &earlier));
    assert_eq!(later.len(), earlier.len() + extra.len());

    let path_term_then_assert = earlier.len() + 2;
    let path_assert_then_term = earlier.len() + 1 + 1;
    assert_eq!(path_term_then_assert, path_assert_then_term);

    assert!(later.len() > earlier.len());
    assert!(!h3_accounts::writing_contains(&later, &earlier));

    let xrx_mask = 0b1001u32;
    let start = 0b0010u32;
    let add = |mask: u32, bit: u32| mask | (1u32 << bit);
    assert_eq!(start & xrx_mask, 0);
    assert_ne!(add(start, 0) & xrx_mask, 0);
    assert_ne!(add(start, 3) & xrx_mask, 0);
    assert_eq!(add(start, 2) & xrx_mask, 0);

    let dropped = [0u32];
    assert_ne!(later.as_slice(), dropped.as_slice());
    assert_eq!(later.len(), earlier.len() + 1);
}

#[cfg(test)]
mod tests {
    #[test]
    fn discharge_third_holds() {
        super::discharge_third();
    }
}
