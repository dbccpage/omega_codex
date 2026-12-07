//! Primitive descent for finite Dirichlet characters.
//!
//! In the [compact proof], `exists_isPrimitive_changeLevel_eq` supplies a
//! primitive character inducing the given character. The functional-equation
//! lemma `LFunction_one_sub_eq_zero` uses this descent in `New.zeros_on_line`.
//! Here both characters are explicit tables on residue classes.
//!
//! [compact proof]: https://github.com/user8485720/grh-golf-entry/blob/0640434bd0fee974c3846974437c690b1906588a/src/Lib/General/NumberTheory/ZeroSymmetry.lean

use std::fmt;

/// At root order `m`, `Some(k)` denotes `exp(2πik/m)` and `None` denotes zero.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DirichletCharacter {
    root_order: u32,
    values: Vec<Option<u32>>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CharacterError {
    ZeroModulus,
    ZeroRootOrder,
    InvalidSupport { residue: usize },
    ExponentOutOfRange { residue: usize },
    NotMultiplicative { left: usize, right: usize },
    IncompatibleLevel { modulus: usize, level: usize },
}

impl fmt::Display for CharacterError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ZeroModulus => write!(f, "the modulus must be positive"),
            Self::ZeroRootOrder => write!(f, "the root order must be positive"),
            Self::InvalidSupport { residue } => write!(f, "incorrect support at residue {residue}"),
            Self::ExponentOutOfRange { residue } => {
                write!(f, "noncanonical root exponent at residue {residue}")
            }
            Self::NotMultiplicative { left, right } => {
                write!(f, "multiplicativity fails at residues {left} and {right}")
            }
            Self::IncompatibleLevel { modulus, level } => {
                write!(f, "level {level} must be a positive multiple of {modulus}")
            }
        }
    }
}

impl std::error::Error for CharacterError {}

fn gcd(mut a: usize, mut b: usize) -> usize {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

impl DirichletCharacter {
    /// Validate support on the units and multiplicativity using integer residues.
    /// The length is the modulus. At modulus one the unique unit has residue zero.
    pub fn new(root_order: u32, values: Vec<Option<u32>>) -> Result<Self, CharacterError> {
        let modulus = values.len();
        if modulus == 0 {
            return Err(CharacterError::ZeroModulus);
        }
        if root_order == 0 {
            return Err(CharacterError::ZeroRootOrder);
        }

        let mut units = Vec::new();
        for (residue, &value) in values.iter().enumerate() {
            if (gcd(residue, modulus) == 1) != value.is_some() {
                return Err(CharacterError::InvalidSupport { residue });
            }
            if let Some(k) = value {
                if k >= root_order {
                    return Err(CharacterError::ExponentOutOfRange { residue });
                }
                units.push((residue, k));
            }
        }

        for (i, &(left, x)) in units.iter().enumerate() {
            for &(right, y) in &units[i..] {
                let product = (left as u128 * right as u128 % modulus as u128) as usize;
                let exponent = ((u64::from(x) + u64::from(y)) % u64::from(root_order)) as u32;
                if values[product] != Some(exponent) {
                    return Err(CharacterError::NotMultiplicative { left, right });
                }
            }
        }
        Ok(Self { root_order, values })
    }

    pub fn modulus(&self) -> usize {
        self.values.len()
    }

    /// The character value at `n` in the input exponent convention.
    pub fn value(&self, n: usize) -> Option<u32> {
        self.values[n % self.modulus()]
    }

    /// Evaluate the character induced at a positive multiple of its modulus.
    pub fn induced_value(&self, level: usize, n: usize) -> Result<Option<u32>, CharacterError> {
        let modulus = self.modulus();
        if level == 0 || level % modulus != 0 {
            return Err(CharacterError::IncompatibleLevel { modulus, level });
        }
        Ok(if gcd(n, level) == 1 {
            self.value(n)
        } else {
            None
        })
    }

    /// Compute the least inducing modulus (the conductor) and its character.
    ///
    /// For each divisor `d | N`, reduction on units from modulus `N` to
    /// modulus `d` is surjective. A character descends precisely when its
    /// exponents agree on every fiber of this reduction. The first successful
    /// divisor is primitive because induction composes along divisibility.
    pub fn primitive_character(&self) -> Self {
        let modulus = self.modulus();
        for divisor in 1..modulus {
            if modulus % divisor == 0 {
                if let Some(values) = self.descend_to(divisor) {
                    return Self {
                        root_order: self.root_order,
                        values,
                    };
                }
            }
        }
        self.clone()
    }

    fn descend_to(&self, divisor: usize) -> Option<Vec<Option<u32>>> {
        let mut lower = vec![None; divisor];
        for (residue, &value) in self.values.iter().enumerate() {
            if let Some(k) = value {
                let slot = &mut lower[residue % divisor];
                if slot.is_some_and(|existing| existing != k) {
                    return None;
                }
                *slot = Some(k);
            }
        }
        Some(lower)
    }
}
