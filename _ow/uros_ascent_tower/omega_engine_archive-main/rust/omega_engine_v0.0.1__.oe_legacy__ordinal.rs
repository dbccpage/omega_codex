
use serde::{Deserialize, Serialize};
use std::fmt;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Ordinal {
    pub terms: Vec<(Box<Ordinal>, u64)>,
}

impl Ordinal {
    pub fn zero() -> Self {
        Ordinal { terms: vec![] }
    }

    pub fn finite(n: u64) -> Self {
        if n == 0 {
            return Self::zero();
        }
        Ordinal {
            terms: vec![(Box::new(Self::zero()), n)],
        }
    }

    pub fn omega() -> Self {
        Ordinal {
            terms: vec![(Box::new(Self::finite(1)), 1)],
        }
    }

    pub fn omega_power(alpha: Ordinal) -> Self {
        Ordinal {
            terms: vec![(Box::new(alpha), 1)],
        }
    }

    pub fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    pub fn is_finite(&self) -> bool {
        self.terms.len() <= 1 && self.terms.first().map(|(e, _)| e.is_zero()).unwrap_or(true)
    }

    pub fn is_limit(&self) -> bool {
        if self.is_zero() {
            return false;
        }
        self.terms
            .last()
            .map(|(e, _)| !e.is_zero())
            .unwrap_or(false)
    }

    pub fn is_successor(&self) -> bool {
        !self.is_zero() && !self.is_limit()
    }

    pub fn successor(&self) -> Self {
        if self.is_zero() {
            return Self::finite(1);
        }
        let mut terms = self.terms.clone();
        if let Some(last) = terms.last_mut() {
            if last.0.is_zero() {
                last.1 += 1;
                return Ordinal { terms };
            }
        }
        terms.push((Box::new(Self::zero()), 1));
        Ordinal { terms }
    }

    pub fn to_u64(&self) -> Option<u64> {
        if self.is_finite() {
            Some(self.terms.first().map(|(_, c)| *c).unwrap_or(0))
        } else {
            None
        }
    }

    pub fn epsilon_0() -> Self {
        let omega = Self::omega();
        Self::omega_power(Self::omega_power(omega))
    }
}

impl fmt::Display for Ordinal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_zero() {
            return write!(f, "0");
        }
        let parts: Vec<String> = self
            .terms
            .iter()
            .map(|(e, c)| {
                if e.is_zero() {
                    format!("{}", c)
                } else if *c == 1 {
                    format!("ω^{}", e)
                } else {
                    format!("ω^{}·{}", e, c)
                }
            })
            .collect();
        write!(f, "{}", parts.join(" + "))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_finite() {
        let n = Ordinal::finite(5);
        assert!(n.is_finite());
        assert_eq!(n.to_u64(), Some(5));
        assert!(n.is_successor());
    }

    #[test]
    fn test_omega_is_limit() {
        let w = Ordinal::omega();
        assert!(w.is_limit());
        assert!(!w.is_finite());
        assert!(!w.is_successor());
    }

    #[test]
    fn test_successor() {
        let w = Ordinal::omega();
        let ws = w.successor();
        assert!(ws.is_successor());
        assert!(!ws.is_limit());
    }

    #[test]
    fn test_display() {
        assert_eq!(format!("{}", Ordinal::zero()), "0");
        assert_eq!(format!("{}", Ordinal::finite(3)), "3");
        assert_eq!(format!("{}", Ordinal::omega()), "ω^1");
    }
}
