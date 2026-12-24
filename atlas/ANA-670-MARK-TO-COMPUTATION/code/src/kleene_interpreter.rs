#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub enum Limit {
    Height,
    Calls,
    IntegerOverflow,
}

pub fn pair(a: u64, b: u64) -> Result<u64, Limit> {
    let m = u128::from(a.max(b));
    let offset = if a < b {
        u128::from(a)
    } else {
        m + u128::from(b)
    };
    u64::try_from(m * m + offset).map_err(|_| Limit::IntegerOverflow)
}

pub fn unpair(n: u64) -> (u64, u64) {
    let m = n.isqrt();
    let offset = n - m * m;
    if offset < m {
        (offset, m)
    } else {
        (m, offset - m)
    }
}

enum Frame {
    PairFirst {
        right: u64,
        input: u64,
        height: u32,
    },
    PairSecond(u64),
    Compose {
        outer: u64,
        height: u32,
    },
    Recur {
        step: u64,
        param: u64,
        previous: u64,
        height: u32,
    },
    Search {
        program: u64,
        param: u64,
        index: u64,
        height: u32,
    },
}

enum Action {
    Call {
        program: u64,
        input: u64,
        height: u32,
    },
    Return(u64),
}

fn call(program: u64, input: u64, height: u32) -> Action {
    Action::Call {
        program,
        input,
        height,
    }
}

/// Interpret a numerical program. The second budget counts all entered calls across siblings.
pub fn run(program: u64, input: u64, height: u32, mut calls: u64) -> Result<u64, Limit> {
    let mut action = call(program, input, height);
    let mut stack = Vec::new();
    loop {
        action = match action {
            Action::Call {
                program,
                input,
                height,
            } => {
                let child = height.checked_sub(1).ok_or(Limit::Height)?;
                calls = calls.checked_sub(1).ok_or(Limit::Calls)?;
                match program {
                    0 => Action::Return(0),
                    1 => Action::Return(input.checked_add(1).ok_or(Limit::IntegerOverflow)?),
                    2 => Action::Return(unpair(input).0),
                    3 => Action::Return(unpair(input).1),
                    _ => {
                        let payload = (program - 4) / 4;
                        let tag = (program - 4) % 4;
                        let (a, b) = unpair(payload);
                        match tag {
                            0 => {
                                stack.push(Frame::PairFirst {
                                    right: b,
                                    input,
                                    height: child,
                                });
                                call(a, input, child)
                            }
                            1 => {
                                let (p, n) = unpair(input);
                                if n == 0 {
                                    call(a, p, child)
                                } else {
                                    stack.push(Frame::Recur {
                                        step: b,
                                        param: p,
                                        previous: n - 1,
                                        height: child,
                                    });
                                    call(program, pair(p, n - 1)?, child)
                                }
                            }
                            2 => {
                                stack.push(Frame::Compose {
                                    outer: a,
                                    height: child,
                                });
                                call(b, input, child)
                            }
                            _ => {
                                let (p, n) = unpair(input);
                                stack.push(Frame::Search {
                                    program,
                                    param: p,
                                    index: n,
                                    height: child,
                                });
                                call(payload, input, child)
                            }
                        }
                    }
                }
            }
            Action::Return(value) => match stack.pop() {
                None => return Ok(value),
                Some(Frame::PairFirst {
                    right,
                    input,
                    height,
                }) => {
                    stack.push(Frame::PairSecond(value));
                    call(right, input, height)
                }
                Some(Frame::PairSecond(first)) => Action::Return(pair(first, value)?),
                Some(Frame::Compose { outer, height }) => call(outer, value, height),
                Some(Frame::Recur {
                    step,
                    param,
                    previous,
                    height,
                }) => call(step, pair(param, pair(previous, value)?)?, height),
                Some(Frame::Search {
                    program,
                    param,
                    index,
                    height,
                }) => {
                    if value == 0 {
                        Action::Return(index)
                    } else {
                        let next = index.checked_add(1).ok_or(Limit::IntegerOverflow)?;
                        call(program, pair(param, next)?, height)
                    }
                }
            },
        };
    }
}

pub fn interpret(paired_input: u64, height: u32, calls: u64) -> Result<u64, Limit> {
    let (program, input) = unpair(paired_input);
    run(program, input, height, calls)
}

#[test]
fn numerical_pairs_cover_square_boundaries() {
    for n in (0..20_000u64).chain([u64::MAX - 1, u64::MAX]) {
        let (a, b) = unpair(n);
        assert_eq!(pair(a, b), Ok(n));
    }
    for a in 0..128 {
        for b in 0..128 {
            assert_eq!(unpair(pair(a, b).unwrap()), (a, b));
        }
    }
    assert_eq!(pair(u64::MAX, u64::MAX), Err(Limit::IntegerOverflow));
    assert_eq!(run(1, u64::MAX, 1, 1), Err(Limit::IntegerOverflow));
}

#[cfg(test)]
fn binary(tag: u64, a: u64, b: u64) -> u64 {
    4 * pair(a, b).unwrap() + 4 + tag
}

#[test]
fn constructors_and_nonzero_search_start() {
    let (zero, succ, left, right) = (0, 1, 2, 3);
    let comp = |a, b| binary(2, a, b);
    let count = binary(1, zero, comp(succ, comp(right, right)));
    for p in 0..6 {
        for n in 0..10 {
            let x = pair(p, n).unwrap();
            assert_eq!(run(count, x, 64, 1024), Ok(n));
            assert_eq!(run(7, x, 2, 2), Ok(n)); // search zero starts at n
            assert_eq!(
                run(19, x, 8, 32),
                if n == 0 { Ok(0) } else { Err(Limit::Height) }
            );
            assert_eq!(run(binary(0, left, right), x, 2, 3), Ok(x));
            assert_eq!(run(comp(succ, left), x, 2, 3), Ok(p + 1));
        }
    }
    // The body maps candidate zero to one and all positive candidates to zero.
    let one = comp(succ, zero);
    let zero_test = binary(1, one, zero);
    let zero_test_candidate = comp(zero_test, binary(0, zero, right));
    let search = 4 * zero_test_candidate + 7;
    assert_eq!(run(search, pair(2, 0).unwrap(), 20, 1000), Ok(1));
    assert_eq!(run(search, pair(2, 3).unwrap(), 20, 1000), Ok(3));
}

#[test]
fn depth_and_total_calls_price_different_resources() {
    let mut program = 0;
    for level in 0..=4 {
        let height = level + 1;
        let calls = (1u64 << height) - 1;
        assert_eq!(run(program, 0, height, calls), Ok(0));
        assert_eq!(run(program, 0, height, calls - 1), Err(Limit::Calls));
        assert_eq!(run(program, 0, height - 1, calls), Err(Limit::Height));
        if level < 4 {
            program = binary(0, program, program);
        }
    }
    assert_eq!(interpret(pair(1, 3).unwrap(), 1, 1), Ok(4));
    let always_positive = 4 * 1 + 7;
    assert_eq!(run(always_positive, 0, 40, 22), Err(Limit::Calls));
}
