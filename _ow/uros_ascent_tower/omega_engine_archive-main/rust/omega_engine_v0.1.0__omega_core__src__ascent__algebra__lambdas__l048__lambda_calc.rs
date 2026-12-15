//! # L048 — Lambda Calculus
//! status: Coal
//! Untyped λ-calculus: the core of computation. All computable functions arise here.
//! β-reduction: (λx.M) N → M[N/x].
//! Tower: down → l046 (typed λ), up → l000/comp (composition = λx.g(f(x)))

#[derive(Debug, Clone, PartialEq)]
pub enum Lambda {
    Var(String),
    Abs(String, Box<Lambda>),
    App(Box<Lambda>, Box<Lambda>),
}

impl Lambda {
    pub fn var(x: &str) -> Self {
        Lambda::Var(x.to_string())
    }
    pub fn abs(x: &str, body: Lambda) -> Self {
        Lambda::Abs(x.to_string(), Box::new(body))
    }
    pub fn app(f: Lambda, a: Lambda) -> Self {
        Lambda::App(Box::new(f), Box::new(a))
    }

    pub fn is_value(&self) -> bool {
        matches!(self, Lambda::Abs(..))
    }

    /// Free variables.
    pub fn free_vars(&self) -> std::collections::HashSet<String> {
        match self {
            Lambda::Var(x) => std::iter::once(x.clone()).collect(),
            Lambda::Abs(x, b) => {
                let mut fv = b.free_vars();
                fv.remove(x);
                fv
            }
            Lambda::App(f, a) => {
                let mut fv = f.free_vars();
                fv.extend(a.free_vars());
                fv
            }
        }
    }

    /// Substitution M[N/x]: replace free x with N in self.
    pub fn subst(self, x: &str, n: &Lambda) -> Lambda {
        match self {
            Lambda::Var(y) if y == x => n.clone(),
            Lambda::Var(y) => Lambda::Var(y),
            Lambda::Abs(y, b) if y == x => Lambda::Abs(y, b),
            Lambda::Abs(y, b) => Lambda::abs(&y, b.subst(x, n)),
            Lambda::App(f, a) => Lambda::app(f.subst(x, n), a.subst(x, n)),
        }
    }

    /// One step of β-reduction. Returns None if already in normal form.
    pub fn beta_step(self) -> Option<Lambda> {
        match self {
            Lambda::App(f, a) => {
                if let Lambda::Abs(x, body) = *f {
                    Some(body.subst(&x, &a))
                } else {
                    let f_orig = f.clone();
                    if let Some(f2) = f.beta_step() {
                        Some(Lambda::app(f2, *a))
                    } else if let Some(a2) = a.beta_step() {
                        Some(Lambda::App(f_orig, Box::new(a2)))
                    } else {
                        None
                    }
                }
            }
            _ => None,
        }
    }

    /// Reduce to normal form (call-by-value, up to limit).
    pub fn normalize(self, limit: u32) -> Lambda {
        let mut t = self;
        for _ in 0..limit {
            match t.clone().beta_step() {
                Some(t2) => t = t2,
                None => break,
            }
        }
        t
    }
}

/// Church numeral n = λf.λx. f(f(...f(x)...)) (n times).
pub fn church(n: u32) -> Lambda {
    let mut body = Lambda::var("x");
    for _ in 0..n {
        body = Lambda::app(Lambda::var("f"), body);
    }
    Lambda::abs("f", Lambda::abs("x", body))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_identity_reduces() {
        // (λx.x) y → y
        let id_app = Lambda::app(Lambda::abs("x", Lambda::var("x")), Lambda::var("y"));
        let result = id_app.normalize(10);
        assert_eq!(result, Lambda::var("y"));
    }
}
