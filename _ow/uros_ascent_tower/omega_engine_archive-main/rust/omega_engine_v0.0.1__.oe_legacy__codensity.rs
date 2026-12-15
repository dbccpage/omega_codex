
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
