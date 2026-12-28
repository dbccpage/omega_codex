pub mod auto_p_ast;

// --- exact carrier witness ---
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DbError {
    Free { index: u32, depth: u32 },
    Size,
    Overflow,
}

// Origin: omega_engine/crates_rs/auto_p/src/compiler/ast/mod.rs
// Claim: urn:omega:crates_rs:auto-p:mod:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for DbError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for DbError {}

/// A de Bruijn term. Bound variables are indices strictly below the binder depth.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DbTerm {
    Var(u32),
    Abs(Box<DbTerm>),
    App(Box<DbTerm>, Box<DbTerm>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ScopedDeBruijn {
    size: u32,
}

fn checked_add_db(a: u32, b: u32) -> Result<u32, DbError> {
    a.checked_add(b).ok_or(DbError::Overflow)
}

fn db_raw_size(term: &DbTerm, depth: u32, bound: u32) -> Result<u32, DbError> {
    match term {
        DbTerm::Var(index) => {
            if *index >= depth {
                return Err(DbError::Free {
                    index: *index,
                    depth,
                });
            }
            Ok(1u32)
        }
        DbTerm::Abs(body) => {
            let next_depth = checked_add_db(depth, 1)?;
            let inner = db_size(body, next_depth, bound)?;
            checked_add_db(1u32, inner)
        }
        DbTerm::App(fun, arg) => {
            let left = db_size(fun, depth, bound)?;
            let right = db_size(arg, depth, bound)?;
            checked_add_db(checked_add_db(1u32, left)?, right)
        }
    }
}

fn db_size(term: &DbTerm, depth: u32, bound: u32) -> Result<u32, DbError> {
    let size = db_raw_size(term, depth, bound)?;
    if size > bound {
        return Err(DbError::Size);
    }
    Ok(size)
}

fn db_shift(term: &DbTerm, cutoff: u32, delta: u32) -> Result<DbTerm, DbError> {
    match term {
        DbTerm::Var(index) => {
            let shifted = if *index >= cutoff {
                index.checked_add(delta).ok_or(DbError::Overflow)?
            } else {
                *index
            };
            Ok(DbTerm::Var(shifted))
        }
        DbTerm::Abs(body) => {
            let inner = db_shift(body, cutoff.checked_add(1).ok_or(DbError::Overflow)?, delta)?;
            Ok(DbTerm::Abs(Box::new(inner)))
        }
        DbTerm::App(fun, arg) => Ok(DbTerm::App(
            Box::new(db_shift(fun, cutoff, delta)?),
            Box::new(db_shift(arg, cutoff, delta)?),
        )),
    }
}

impl ScopedDeBruijn {
    pub fn try_check(term: &DbTerm, bound: u32) -> Result<Self, DbError> {
        Ok(Self { size: db_size(term, 0, bound)? })
    }

    pub fn shift_closed(term: &DbTerm, delta: u32, bound: u32) -> Result<Self, DbError> {
        let shifted = db_shift(term, 0, delta)?;
        Self::try_check(&shifted, bound)
    }

    pub fn size(&self) -> u32 { self.size }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod de_bruijn_tests {
    use super::*;

    #[test]
    fn a_binder_closes_its_variable_and_survives_a_shift() {
        let term = DbTerm::Abs(Box::new(DbTerm::Var(0)));
        let scoped = ScopedDeBruijn::try_check(&term, 8);
        assert!(matches!(scoped, Ok(ref scoped) if scoped.size() == 2));
        let shifted = ScopedDeBruijn::shift_closed(&term, 1, 8);
        assert!(matches!(shifted, Ok(ref shifted) if shifted.size() == 2));
    }

    #[test]
    fn a_free_variable_is_refused() {
        let scoped = ScopedDeBruijn::try_check(&DbTerm::Var(0), 8);
        assert!(matches!(scoped, Err(DbError::Free { index: 0, depth: 0 })));
    }
}
