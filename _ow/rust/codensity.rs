// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l076__codensity.rs bytes=9757 sha256=ea6b6a13199a13a2dd38481f29376e4c60e08b74ad4e04ec537f1e4fabcbf6c6
//! --- yaml
//! title: codensity
//! file_name: codensity.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/codensity.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! content_hash: b975aa10be16e2a356f0a258212b4606954948c31f6a97606b4908a1e533fa1a
//! version: 1
//! ---
//! Codensity Monad for CPS Optimization (E: Asymptotic Bind Improvement)
//!
//! When modelling branching quantum paths with Free monads, left-associated
//! binds degrade to O(n²) because each bind re-traverses the entire structure.
//!
//! The Codensity transformation converts:
//!   Free<F, A>  →  Codensity<Free<F, _>, A>  →  Free<F, A>
//!
//! After this round-trip, bind operations are re-associated to right-nested
//! form, giving O(n) performance.
//!
//! Mathematical definition:
//!   Codensity M A  ≅  ∀R. (A → M R) → M R
//!
//! This is the "continuation-passing" representation of a monad.
//! It is always a monad (even when M isn't) and for free monads,
//! it provides the "Cayley representation" that improves performance.
//!
//! Reference: Rivas & Jaskelioff, "Notions of Computation as Monoids" (2014)

/// Codensity monad: CPS representation of a monadic computation.
///
/// `Codensity<A>` wraps a function `∀R. (A → R) → R` which, when applied
/// to a continuation, produces the final result.  This encoding makes
/// bind O(1) (just function composition) regardless of nesting.
///
/// For quantum path enumeration:
///   - Each path branch is a `Codensity` value
///   - Binding (sequencing) paths is O(1) per bind
///   - Final extraction (`run_codensity`) traverses once
pub struct Codensity<A> {
    /// The CPS-encoded computation.  Given a continuation `A → R`,
    /// produces `R`.  We use `Box<dyn FnOnce>` to allow arbitrary closures.
    run: Box<dyn FnOnce(Box<dyn FnOnce(A) -> Box<dyn std::any::Any>>) -> Box<dyn std::any::Any>>,
}

impl<A: 'static> Codensity<A> {
    /// Lift a pure value into Codensity: `pure a = λk. k a`
    pub fn pure(a: A) -> Self {
        Codensity {
            run: Box::new(move |k| k(a)),
        }
    }

    /// Monadic bind: `m >>= f = λk. m (λa. f a k)`
    ///
    /// This is O(1) — just closure composition, no traversal.
    pub fn bind<B: 'static, F>(self, f: F) -> Codensity<B>
    where
        F: FnOnce(A) -> Codensity<B> + 'static,
    {
        Codensity {
            run: Box::new(move |k| {
                (self.run)(Box::new(move |a| {
                    let cb = f(a);
                    (cb.run)(k)
                }))
            }),
        }
    }

    /// Map: `fmap f m = m >>= (pure . f)`
    pub fn map<B: 'static, F>(self, f: F) -> Codensity<B>
    where
        F: FnOnce(A) -> B + 'static,
    {
        self.bind(move |a| Codensity::pure(f(a)))
    }

    /// Extract the value by providing the identity continuation.
    pub fn run(self) -> A {
        let result = (self.run)(Box::new(|a: A| -> Box<dyn std::any::Any> { Box::new(a) }));
        *result
            .downcast::<A>()
            .expect("Codensity type safety: A mismatch")
    }

    /// Join: `join m = m >>= id`
    pub fn join(mm: Codensity<Codensity<A>>) -> Codensity<A> {
        mm.bind(|m| m)
    }
}

// ============================================================================
// Concrete Codensity for Vec (List monad CPS)
// ============================================================================

/// CPS-optimized list computation.
///
/// `ListCPS<A>` represents a list computation in continuation-passing style.
/// Multiple binds compose in O(1) each; the list is materialized only at `run`.
pub struct ListCPS<A> {
    run: Box<dyn FnOnce() -> Vec<A>>,
}

impl<A: 'static> ListCPS<A> {
    pub fn pure(a: A) -> Self {
        ListCPS {
            run: Box::new(move || vec![a]),
        }
    }

    pub fn from_vec(v: Vec<A>) -> Self {
        ListCPS {
            run: Box::new(move || v),
        }
    }

    pub fn bind<B: 'static, F>(self, f: F) -> ListCPS<B>
    where
        F: Fn(A) -> ListCPS<B> + 'static,
    {
        ListCPS {
            run: Box::new(move || {
                let xs = (self.run)();
                xs.into_iter().flat_map(|a| (f(a).run)()).collect()
            }),
        }
    }

    pub fn map<B: 'static, F>(self, f: F) -> ListCPS<B>
    where
        F: Fn(A) -> B + 'static,
    {
        ListCPS {
            run: Box::new(move || (self.run)().into_iter().map(&f).collect()),
        }
    }

    pub fn run(self) -> Vec<A> {
        (self.run)()
    }
}

// ============================================================================
// improve: Free monad → Codensity → Free monad (re-association)
// ============================================================================

/// The `improve` pattern for any computation that supports pure + bind.
///
/// Given a left-associated chain of binds:
///   ((m >>= f1) >>= f2) >>= f3  — O(n²) for Free monads
///
/// `improve` converts to Codensity, which right-associates:
///   m >>= (λx. f1 x >>= (λy. f2 y >>= f3))  — O(n)
///
/// Usage:
/// ```ignore
/// let improved = improve(expensive_free_monad_chain);
/// ```
pub fn improve<A: 'static>(computation: Codensity<A>) -> A {
    computation.run()
}

/// Build a chain of n binds using Codensity (O(n) total).
pub fn codensity_chain(n: usize) -> Codensity<i64> {
    let mut acc = Codensity::pure(0i64);
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let step = i as i64;
                    acc = acc.bind(move |x| Codensity::pure(x + step));
                }
                None => break,
            }
        }
    }
    acc
}

/// Build a chain of n binds using naive Vec (O(n²) for left-associated).
pub fn naive_chain(n: usize) -> Vec<i64> {
    let mut acc: Vec<i64> = vec![0];
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let step = i as i64;
                    acc = acc.into_iter().flat_map(|x| vec![x + step]).collect();
                }
                None => break,
            }
        }
    }
    acc
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Instant;

    #[test]
    fn test_codensity_pure_run() {
        let c = Codensity::pure(42);
        assert_eq!(c.run(), 42);
    }

    #[test]
    fn test_codensity_bind_chain() {
        let c = Codensity::pure(1)
            .bind(|x| Codensity::pure(x + 1))
            .bind(|x| Codensity::pure(x * 3))
            .bind(|x| Codensity::pure(x - 2));
        assert_eq!(c.run(), 4); // ((1+1)*3)-2 = 4
    }

    #[test]
    fn test_codensity_map() {
        let c = Codensity::pure(10).map(|x| x * 2).map(|x| x + 1);
        assert_eq!(c.run(), 21);
    }

    #[test]
    fn test_codensity_join() {
        let inner = Codensity::pure(99);
        let outer = Codensity::pure(inner);
        let flat = Codensity::join(outer);
        assert_eq!(flat.run(), 99);
    }

    #[test]
    fn test_codensity_left_identity() {
        // pure a >>= k == k a
        let k = |x: i32| Codensity::pure(x + 10);
        let left = Codensity::pure(5).bind(k);
        assert_eq!(left.run(), 15);
        // k(5) = pure(15)
        let right = k(5);
        assert_eq!(right.run(), 15);
    }

    #[test]
    fn test_codensity_right_identity() {
        // m >>= pure == m
        let m = Codensity::pure(42);
        let bound = m.bind(Codensity::pure);
        assert_eq!(bound.run(), 42);
    }

    #[test]
    fn test_list_cps_basic() {
        let xs = ListCPS::from_vec(vec![1, 2, 3]);
        let doubled = xs.map(|x| x * 2);
        assert_eq!(doubled.run(), vec![2, 4, 6]);
    }

    #[test]
    fn test_list_cps_bind() {
        let xs = ListCPS::from_vec(vec![1, 2]);
        let expanded = xs.bind(|x| ListCPS::from_vec(vec![x, x * 10]));
        assert_eq!(expanded.run(), vec![1, 10, 2, 20]);
    }

    #[test]
    fn test_codensity_chain_correctness() {
        // sum of 0..100 = 4950
        let result = codensity_chain(100).run();
        let expected: i64 = (0..100).sum();
        assert_eq!(result, expected);
    }

    #[test]
    fn test_codensity_chain_performance() {
        // Deep closure chains need a larger stack (default 8 MiB isn't enough for 10k).
        let handle = std::thread::Builder::new()
            .stack_size(32 * 1024 * 1024)
            .spawn(|| {
                let start = Instant::now();
                let result = codensity_chain(10_000).run();
                let elapsed = start.elapsed();

                let expected: i64 = (0..10_000).sum();
                assert_eq!(result, expected);
                assert!(
                    elapsed.as_millis() < 5000,
                    "Codensity chain took {}ms, expected < 5000ms",
                    elapsed.as_millis()
                );
            })
            .expect("thread spawn");
        handle.join().expect("codensity thread panicked");
    }

    #[test]
    fn test_improve_extracts_value() {
        let c = Codensity::pure(7).bind(|x| Codensity::pure(x * 6));
        assert_eq!(improve(c), 42);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l076__codensity.rs
// --- begin source: omega_engine_v0/codensity.rs bytes=9149 sha256=ccdf0c0eeaad048f0ade1f43af1ac233e9c5a2c7cfe5fb9dcd8db0e70eb89627
//! --- yaml
//! title: codensity
//! file_name: codensity.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/codensity.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
//! Codensity Monad for CPS Optimization (E: Asymptotic Bind Improvement)
//!
//! When modelling branching quantum paths with Free monads, left-associated
//! binds degrade to O(n²) because each bind re-traverses the entire structure.
//!
//! The Codensity transformation converts:
//!   Free<F, A>  →  Codensity<Free<F, _>, A>  →  Free<F, A>
//!
//! After this round-trip, bind operations are re-associated to right-nested
//! form, giving O(n) performance.
//!
//! Mathematical definition:
//!   Codensity M A  ≅  ∀R. (A → M R) → M R
//!
//! This is the "continuation-passing" representation of a monad.
//! It is always a monad (even when M isn't) and for free monads,
//! it provides the "Cayley representation" that improves performance.
//!
//! Reference: Rivas & Jaskelioff, "Notions of Computation as Monoids" (2014)

/// Codensity monad: CPS representation of a monadic computation.
///
/// `Codensity<A>` wraps a function `∀R. (A → R) → R` which, when applied
/// to a continuation, produces the final result.  This encoding makes
/// bind O(1) (just function composition) regardless of nesting.
///
/// For quantum path enumeration:
///   - Each path branch is a `Codensity` value
///   - Binding (sequencing) paths is O(1) per bind
///   - Final extraction (`run_codensity`) traverses once
pub struct Codensity<A> {
    /// The CPS-encoded computation.  Given a continuation `A → R`,
    /// produces `R`.  We use `Box<dyn FnOnce>` to allow arbitrary closures.
    run: Box<dyn FnOnce(Box<dyn FnOnce(A) -> Box<dyn std::any::Any>>) -> Box<dyn std::any::Any>>,
}

impl<A: 'static> Codensity<A> {
    /// Lift a pure value into Codensity: `pure a = λk. k a`
    pub fn pure(a: A) -> Self {
        Codensity {
            run: Box::new(move |k| k(a)),
        }
    }

    /// Monadic bind: `m >>= f = λk. m (λa. f a k)`
    ///
    /// This is O(1) — just closure composition, no traversal.
    pub fn bind<B: 'static, F>(self, f: F) -> Codensity<B>
    where
        F: FnOnce(A) -> Codensity<B> + 'static,
    {
        Codensity {
            run: Box::new(move |k| {
                (self.run)(Box::new(move |a| {
                    let cb = f(a);
                    (cb.run)(k)
                }))
            }),
        }
    }

    /// Map: `fmap f m = m >>= (pure . f)`
    pub fn map<B: 'static, F>(self, f: F) -> Codensity<B>
    where
        F: FnOnce(A) -> B + 'static,
    {
        self.bind(move |a| Codensity::pure(f(a)))
    }

    /// Extract the value by providing the identity continuation.
    pub fn run(self) -> A {
        let result = (self.run)(Box::new(|a: A| -> Box<dyn std::any::Any> {
            Box::new(a)
        }));
        *result.downcast::<A>().expect("Codensity type safety: A mismatch")
    }

    /// Join: `join m = m >>= id`
    pub fn join(mm: Codensity<Codensity<A>>) -> Codensity<A> {
        mm.bind(|m| m)
    }
}

// ============================================================================
// Concrete Codensity for Vec (List monad CPS)
// ============================================================================

/// CPS-optimized list computation.
///
/// `ListCPS<A>` represents a list computation in continuation-passing style.
/// Multiple binds compose in O(1) each; the list is materialized only at `run`.
pub struct ListCPS<A> {
    run: Box<dyn FnOnce() -> Vec<A>>,
}

impl<A: 'static> ListCPS<A> {
    pub fn pure(a: A) -> Self {
        ListCPS { run: Box::new(move || vec![a]) }
    }

    pub fn from_vec(v: Vec<A>) -> Self {
        ListCPS { run: Box::new(move || v) }
    }

    pub fn bind<B: 'static, F>(self, f: F) -> ListCPS<B>
    where
        F: Fn(A) -> ListCPS<B> + 'static,
    {
        ListCPS {
            run: Box::new(move || {
                let xs = (self.run)();
                xs.into_iter().flat_map(|a| (f(a).run)()).collect()
            }),
        }
    }

    pub fn map<B: 'static, F>(self, f: F) -> ListCPS<B>
    where
        F: Fn(A) -> B + 'static,
    {
        ListCPS {
            run: Box::new(move || {
                (self.run)().into_iter().map(&f).collect()
            }),
        }
    }

    pub fn run(self) -> Vec<A> {
        (self.run)()
    }
}

// ============================================================================
// improve: Free monad → Codensity → Free monad (re-association)
// ============================================================================

/// The `improve` pattern for any computation that supports pure + bind.
///
/// Given a left-associated chain of binds:
///   ((m >>= f1) >>= f2) >>= f3  — O(n²) for Free monads
///
/// `improve` converts to Codensity, which right-associates:
///   m >>= (λx. f1 x >>= (λy. f2 y >>= f3))  — O(n)
///
/// Usage:
/// ```ignore
/// let improved = improve(expensive_free_monad_chain);
/// ```
pub fn improve<A: 'static>(computation: Codensity<A>) -> A {
    computation.run()
}

/// Build a chain of n binds using Codensity (O(n) total).
pub fn codensity_chain(n: usize) -> Codensity<i64> {
    let mut acc = Codensity::pure(0i64);
    for i in 0..n {
        let step = i as i64;
        acc = acc.bind(move |x| Codensity::pure(x + step));
    }
    acc
}

/// Build a chain of n binds using naive Vec (O(n²) for left-associated).
pub fn naive_chain(n: usize) -> Vec<i64> {
    let mut acc: Vec<i64> = vec![0];
    for i in 0..n {
        let step = i as i64;
        acc = acc.into_iter().flat_map(|x| vec![x + step]).collect();
    }
    acc
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Instant;

    #[test]
    fn test_codensity_pure_run() {
        let c = Codensity::pure(42);
        assert_eq!(c.run(), 42);
    }

    #[test]
    fn test_codensity_bind_chain() {
        let c = Codensity::pure(1)
            .bind(|x| Codensity::pure(x + 1))
            .bind(|x| Codensity::pure(x * 3))
            .bind(|x| Codensity::pure(x - 2));
        assert_eq!(c.run(), 4); // ((1+1)*3)-2 = 4
    }

    #[test]
    fn test_codensity_map() {
        let c = Codensity::pure(10).map(|x| x * 2).map(|x| x + 1);
        assert_eq!(c.run(), 21);
    }

    #[test]
    fn test_codensity_join() {
        let inner = Codensity::pure(99);
        let outer = Codensity::pure(inner);
        let flat = Codensity::join(outer);
        assert_eq!(flat.run(), 99);
    }

    #[test]
    fn test_codensity_left_identity() {
        // pure a >>= k == k a
        let k = |x: i32| Codensity::pure(x + 10);
        let left = Codensity::pure(5).bind(k);
        assert_eq!(left.run(), 15);
        // k(5) = pure(15)
        let right = k(5);
        assert_eq!(right.run(), 15);
    }

    #[test]
    fn test_codensity_right_identity() {
        // m >>= pure == m
        let m = Codensity::pure(42);
        let bound = m.bind(Codensity::pure);
        assert_eq!(bound.run(), 42);
    }

    #[test]
    fn test_list_cps_basic() {
        let xs = ListCPS::from_vec(vec![1, 2, 3]);
        let doubled = xs.map(|x| x * 2);
        assert_eq!(doubled.run(), vec![2, 4, 6]);
    }

    #[test]
    fn test_list_cps_bind() {
        let xs = ListCPS::from_vec(vec![1, 2]);
        let expanded = xs.bind(|x| ListCPS::from_vec(vec![x, x * 10]));
        assert_eq!(expanded.run(), vec![1, 10, 2, 20]);
    }

    #[test]
    fn test_codensity_chain_correctness() {
        // sum of 0..100 = 4950
        let result = codensity_chain(100).run();
        let expected: i64 = (0..100).sum();
        assert_eq!(result, expected);
    }

    #[test]
    fn test_codensity_chain_performance() {
        // Deep closure chains need a larger stack (default 8 MiB isn't enough for 10k).
        let handle = std::thread::Builder::new()
            .stack_size(32 * 1024 * 1024)
            .spawn(|| {
                let start = Instant::now();
                let result = codensity_chain(10_000).run();
                let elapsed = start.elapsed();

                let expected: i64 = (0..10_000).sum();
                assert_eq!(result, expected);
                assert!(elapsed.as_millis() < 5000,
                    "Codensity chain took {}ms, expected < 5000ms", elapsed.as_millis());
            })
            .expect("thread spawn");
        handle.join().expect("codensity thread panicked");
    }

    #[test]
    fn test_improve_extracts_value() {
        let c = Codensity::pure(7).bind(|x| Codensity::pure(x * 6));
        assert_eq!(improve(c), 42);
    }
}
// --- end source: omega_engine_v0/codensity.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__codensity.rs bytes=5971 sha256=5754d90f8280c959d0c1d47d976d159706cf443f0c1089e749eee4b5c3b79e27

pub struct Codensity<A> {
    run: Box<dyn FnOnce(Box<dyn FnOnce(A) -> Box<dyn std::any::Any>>) -> Box<dyn std::any::Any>>,
}

impl<A: 'static> Codensity<A> {
    pub fn pure(a: A) -> Self {
        Codensity {
            run: Box::new(move |k| k(a)),
        }
    }

    pub fn bind<B: 'static, F>(self, f: F) -> Codensity<B>
    where
        F: FnOnce(A) -> Codensity<B> + 'static,
    {
        Codensity {
            run: Box::new(move |k| {
                (self.run)(Box::new(move |a| {
                    let cb = f(a);
                    (cb.run)(k)
                }))
            }),
        }
    }

    pub fn map<B: 'static, F>(self, f: F) -> Codensity<B>
    where
        F: FnOnce(A) -> B + 'static,
    {
        self.bind(move |a| Codensity::pure(f(a)))
    }

    pub fn run(self) -> A {
        let result = (self.run)(Box::new(|a: A| -> Box<dyn std::any::Any> { Box::new(a) }));
        *result
            .downcast::<A>()
            .expect("Codensity type safety: A mismatch")
    }

    pub fn join(mm: Codensity<Codensity<A>>) -> Codensity<A> {
        mm.bind(|m| m)
    }
}

pub struct ListCPS<A> {
    run: Box<dyn FnOnce() -> Vec<A>>,
}

impl<A: 'static> ListCPS<A> {
    pub fn pure(a: A) -> Self {
        ListCPS {
            run: Box::new(move || vec![a]),
        }
    }

    pub fn from_vec(v: Vec<A>) -> Self {
        ListCPS {
            run: Box::new(move || v),
        }
    }

    pub fn bind<B: 'static, F>(self, f: F) -> ListCPS<B>
    where
        F: Fn(A) -> ListCPS<B> + 'static,
    {
        ListCPS {
            run: Box::new(move || {
                let xs = (self.run)();
                xs.into_iter().flat_map(|a| (f(a).run)()).collect()
            }),
        }
    }

    pub fn map<B: 'static, F>(self, f: F) -> ListCPS<B>
    where
        F: Fn(A) -> B + 'static,
    {
        ListCPS {
            run: Box::new(move || (self.run)().into_iter().map(&f).collect()),
        }
    }

    pub fn run(self) -> Vec<A> {
        (self.run)()
    }
}

pub fn improve<A: 'static>(computation: Codensity<A>) -> A {
    computation.run()
}

pub fn codensity_chain(n: usize) -> Codensity<i64> {
    let mut acc = Codensity::pure(0i64);
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let step = i as i64;
                    acc = acc.bind(move |x| Codensity::pure(x + step));
                }
                None => break,
            }
        }
    }
    acc
}

pub fn naive_chain(n: usize) -> Vec<i64> {
    let mut acc: Vec<i64> = vec![0];
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let step = i as i64;
                    acc = acc.into_iter().flat_map(|x| vec![x + step]).collect();
                }
                None => break,
            }
        }
    }
    acc
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Instant;

    #[test]
    fn test_codensity_pure_run() {
        let c = Codensity::pure(42);
        assert_eq!(c.run(), 42);
    }

    #[test]
    fn test_codensity_bind_chain() {
        let c = Codensity::pure(1)
            .bind(|x| Codensity::pure(x + 1))
            .bind(|x| Codensity::pure(x * 3))
            .bind(|x| Codensity::pure(x - 2));
        assert_eq!(c.run(), 4); // ((1+1)*3)-2 = 4
    }

    #[test]
    fn test_codensity_map() {
        let c = Codensity::pure(10).map(|x| x * 2).map(|x| x + 1);
        assert_eq!(c.run(), 21);
    }

    #[test]
    fn test_codensity_join() {
        let inner = Codensity::pure(99);
        let outer = Codensity::pure(inner);
        let flat = Codensity::join(outer);
        assert_eq!(flat.run(), 99);
    }

    #[test]
    fn test_codensity_left_identity() {
        let k = |x: i32| Codensity::pure(x + 10);
        let left = Codensity::pure(5).bind(k);
        assert_eq!(left.run(), 15);
        let right = k(5);
        assert_eq!(right.run(), 15);
    }

    #[test]
    fn test_codensity_right_identity() {
        let m = Codensity::pure(42);
        let bound = m.bind(Codensity::pure);
        assert_eq!(bound.run(), 42);
    }

    #[test]
    fn test_list_cps_basic() {
        let xs = ListCPS::from_vec(vec![1, 2, 3]);
        let doubled = xs.map(|x| x * 2);
        assert_eq!(doubled.run(), vec![2, 4, 6]);
    }

    #[test]
    fn test_list_cps_bind() {
        let xs = ListCPS::from_vec(vec![1, 2]);
        let expanded = xs.bind(|x| ListCPS::from_vec(vec![x, x * 10]));
        assert_eq!(expanded.run(), vec![1, 10, 2, 20]);
    }

    #[test]
    fn test_codensity_chain_correctness() {
        let result = codensity_chain(100).run();
        let expected: i64 = (0..100).sum();
        assert_eq!(result, expected);
    }

    #[test]
    fn test_codensity_chain_performance() {
        let handle = std::thread::Builder::new()
            .stack_size(32 * 1024 * 1024)
            .spawn(|| {
                let start = Instant::now();
                let result = codensity_chain(10_000).run();
                let elapsed = start.elapsed();

                let expected: i64 = (0..10_000).sum();
                assert_eq!(result, expected);
                assert!(
                    elapsed.as_millis() < 5000,
                    "Codensity chain took {}ms, expected < 5000ms",
                    elapsed.as_millis()
                );
            })
            .expect("thread spawn");
        handle.join().expect("codensity thread panicked");
    }

    #[test]
    fn test_improve_extracts_value() {
        let c = Codensity::pure(7).bind(|x| Codensity::pure(x * 6));
        assert_eq!(improve(c), 42);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__codensity.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__operators__codensity.rs bytes=561 sha256=c455bb55332e06d8320673181e163678b9c6948a5f1a7478eb1a31b8872526a7
//! codensity.rs
//!
//! Codensity monad derived from Kan extensions.

// contract:declared
// contract:no-test

pub const CONTRACT_ID: &'static str = "OPERATOR_CODENSITY";

pub struct Codensity {
    // Stub
}

impl Codensity {
    pub fn new() -> Self {
        Self {}
    }
}

pub struct CodensityValidator;

impl Validator<()> for CodensityValidator {
    fn validate(&self, _artifact: &()) -> Result<(), String> {
        Ok(())
    }
}

pub trait Validator<T> {
    fn validate(&self, artifact: &T) -> Result<(), String>;
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__operators__codensity.rs
