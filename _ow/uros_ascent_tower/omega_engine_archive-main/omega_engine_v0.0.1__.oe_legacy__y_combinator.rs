
use super::lambda_calc::Lambda;

pub fn y_combinator() -> Lambda {
    let f = Lambda::var("f");

    let xx = Lambda::app(Lambda::var("x"), Lambda::var("x"));
    let f_xx = Lambda::app(f.clone(), xx);
    let inner = Lambda::abs("x", f_xx);

    let body = Lambda::app(inner.clone(), inner);

    Lambda::abs("f", body)
}

pub fn z_combinator() -> Lambda {
    let f = Lambda::var("f");

    let xxv = Lambda::app(
        Lambda::app(Lambda::var("x"), Lambda::var("x")),
        Lambda::var("v"),
    );
    let eta_expanded = Lambda::abs("v", xxv);

    let f_inner = Lambda::app(f.clone(), eta_expanded);

    let inner = Lambda::abs("x", f_inner);

    let body = Lambda::app(inner.clone(), inner);

    Lambda::abs("f", body)
}

pub fn church_true() -> Lambda {
    Lambda::abs("t", Lambda::abs("f", Lambda::var("t")))
}

pub fn church_false() -> Lambda {
    Lambda::abs("t", Lambda::abs("f", Lambda::var("f")))
}

pub fn church_if() -> Lambda {
    Lambda::abs(
        "b",
        Lambda::abs(
            "x",
            Lambda::abs(
                "y",
                Lambda::app(
                    Lambda::app(Lambda::var("b"), Lambda::var("x")),
                    Lambda::var("y"),
                ),
            ),
        ),
    )
}

pub fn church_pred() -> Lambda {

    let inner = Lambda::abs(
        "g",
        Lambda::abs(
            "h",
            Lambda::app(
                Lambda::var("h"),
                Lambda::app(Lambda::var("g"), Lambda::var("f")),
            ),
        ),
    );

    let init = Lambda::abs("u", Lambda::var("x"));
    let extract = Lambda::abs("u", Lambda::var("u"));

    Lambda::abs(
        "n",
        Lambda::abs(
            "f",
            Lambda::abs(
                "x",
                Lambda::app(
                    Lambda::app(Lambda::app(Lambda::var("n"), inner), init),
                    extract,
                ),
            ),
        ),
    )
}

pub fn church_is_zero() -> Lambda {
    Lambda::abs(
        "n",
        Lambda::app(
            Lambda::app(Lambda::var("n"), Lambda::abs("x", church_false())),
            church_true(),
        ),
    )
}

pub fn church_mult() -> Lambda {
    Lambda::abs(
        "m",
        Lambda::abs(
            "n",
            Lambda::abs(
                "f",
                Lambda::app(
                    Lambda::var("m"),
                    Lambda::app(Lambda::var("n"), Lambda::var("f")),
                ),
            ),
        ),
    )
}

pub fn church_to_int(term: &Lambda) -> Option<u32> {

    let mut current = term.clone();

    match &current {
        Lambda::Abs(_, body) => {
            current = *body.clone();
        }
        _ => return None,
    }

    match &current {
        Lambda::Abs(_, body) => {
            current = *body.clone();
        }
        _ => return None,
    }

    let mut count = 0u32;
    loop {
        match &current {
            Lambda::Var(name) if name == "x" => break,
            Lambda::App(f, arg) => match f.as_ref() {
                Lambda::Var(name) if name == "f" => {
                    count += 1;
                    current = *arg.clone();
                }
                _ => return None,
            },
            _ => return None,
        }
    }

    Some(count)
}

pub fn traced_reduction(term: Lambda, max_steps: u32) -> (Lambda, Vec<Lambda>) {
    let mut current = term;
    let mut trace = vec![current.clone()];

    for _ in 0..max_steps {
        match current.clone().beta_step() {
            Some(next) => {
                current = next;
                trace.push(current.clone());
            }
            None => break,
        }
    }

    (current, trace)
}

pub fn simple_recursive_example() -> Lambda {

    let id_generator = Lambda::abs("f", Lambda::abs("x", Lambda::var("x")));

    Lambda::app(y_combinator(), id_generator)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::lambdas::l048::lambda_calc::church;

    #[test]
    fn test_27_y_combinator_construction() {

        let y = y_combinator();

        match y {
            Lambda::Abs(param, _) => {
                assert_eq!(param, "f", "Y combinator should abstract over f");
            }
            _ => panic!("Y combinator should be a lambda abstraction"),
        }
    }

    #[test]
    fn test_church_numerals() {
        for n in 0..=5 {
            let church_n = church(n);
            let recovered = church_to_int(&church_n);
            assert_eq!(
                recovered,
                Some(n),
                "Church numeral {} should convert back to {}",
                n,
                n
            );
        }
    }

    #[test]
    fn test_church_numeral_3() {
        let three = church(3);

        let (normalized, steps) = traced_reduction(three, 100);

        assert_eq!(church_to_int(&normalized), Some(3));

        assert_eq!(steps.len(), 1, "Church 3 should already be in normal form");
    }

    #[test]
    fn test_identity_application() {
        let id = Lambda::abs("x", Lambda::var("x"));
        let app = Lambda::app(id, Lambda::var("y"));

        let (result, steps) = traced_reduction(app, 10);

        assert_eq!(result, Lambda::var("y"));
        assert_eq!(steps.len(), 2); // original + one step
    }

    #[test]
    fn test_y_combinator_unfolds() {

        let y = y_combinator();
        let g = Lambda::var("g"); // A simple variable for testing

        let y_g = Lambda::app(y, g);

        let (_, steps) = traced_reduction(y_g.clone(), 5);

        assert!(steps.len() >= 2, "Y g should reduce at least once");
    }

    #[test]
    fn test_simple_recursive() {

        let example = simple_recursive_example();

        let (result, steps) = traced_reduction(example, 20);

        assert!(steps.len() >= 1);

        let _ = result;
    }

    #[test]
    fn test_traced_reduction() {
        let term = Lambda::app(Lambda::abs("x", Lambda::var("x")), Lambda::var("a"));

        let (result, trace) = traced_reduction(term, 10);

        assert_eq!(result, Lambda::var("a"));
        assert_eq!(trace.len(), 2);
        assert_eq!(
            trace[0],
            Lambda::app(Lambda::abs("x", Lambda::var("x")), Lambda::var("a"),)
        );
        assert_eq!(trace[1], Lambda::var("a"));
    }

    #[test]
    fn test_z_combinator() {
        let z = z_combinator();

        match z {
            Lambda::Abs(param, _) => {
                assert_eq!(param, "f");
            }
            _ => panic!("Z combinator should be a lambda abstraction"),
        }
    }
}
