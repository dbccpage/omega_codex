type Word = Vec<bool>;

enum Phase {
    Start,
    Left(u64),
    Pair(u64, u64),
    Done(u64),
}

enum Frame {
    Solver { remaining: usize, env: Word, phase: Phase },
    Table { env: Word, suffix: Word, answer: Option<u64> },
}

enum Action {
    Call(Frame),
    Read(Word),
    Add(u64, u64),
    Return(u64),
}

fn lookup(env: &[bool], suffix: &[bool]) -> Action {
    match env.split_last() {
        None => Action::Read(suffix.to_vec()),
        Some((&bit, parent)) => {
            let mut address = vec![bit];
            address.extend_from_slice(suffix);
            Action::Call(Frame::Table { env: parent.to_vec(), suffix: address, answer: None })
        }
    }
}

impl Frame {
    fn next(&self) -> Action {
        match self {
            Frame::Solver { remaining: 0, env, phase: Phase::Start } => lookup(env, &[]),
            Frame::Solver { remaining, env, phase: phase @ (Phase::Start | Phase::Left(_)) } => {
                let mut child = env.clone();
                child.push(matches!(phase, Phase::Left(_)));
                Action::Call(Frame::Solver { remaining: remaining - 1, env: child, phase: Phase::Start })
            }
            Frame::Solver { phase: Phase::Pair(a, b), .. } => Action::Add(*a, *b),
            Frame::Solver { phase: Phase::Done(v), .. } => Action::Return(*v),
            Frame::Table { env, suffix, answer: None } => lookup(env, suffix),
            Frame::Table { answer: Some(v), .. } => Action::Return(*v),
        }
    }

    fn resume(&mut self, value: u64) {
        match self {
            Frame::Solver { remaining, phase, .. } => *phase = match phase {
                Phase::Start if *remaining == 0 => Phase::Done(value),
                Phase::Start => Phase::Left(value),
                Phase::Left(left) => Phase::Pair(*left, value),
                _ => unreachable!("a solver only waits at the start or after its left call"),
            },
            Frame::Table { answer, .. } => *answer = Some(value),
        }
    }
}

#[derive(Default, Debug)]
struct Trace {
    reads: Vec<Word>,
    enters: usize,
    returns: usize,
    additions: usize,
    peak_frames: usize,
}

fn execute(depth: usize, table: impl Fn(&[bool]) -> Option<u64>) -> Result<(u64, Trace), Word> {
    let mut stack = vec![Frame::Solver { remaining: depth, env: vec![], phase: Phase::Start }];
    let mut trace = Trace { peak_frames: 1, ..Trace::default() };
    loop {
        match stack.last().unwrap().next() {
            Action::Call(child) => {
                stack.push(child);
                trace.enters += 1;
                trace.peak_frames = trace.peak_frames.max(stack.len());
            }
            Action::Read(address) => {
                let value = table(&address).ok_or_else(|| address.clone())?;
                trace.reads.push(address);
                stack.last_mut().unwrap().resume(value);
            }
            Action::Add(a, b) => {
                let Frame::Solver { phase, .. } = stack.last_mut().unwrap() else { unreachable!() };
                *phase = Phase::Done(a + b);
                trace.additions += 1;
            }
            Action::Return(value) => {
                stack.pop();
                let Some(caller) = stack.last_mut() else { return Ok((value, trace)) };
                trace.returns += 1;
                caller.resume(value);
            }
        }
    }
}

fn index(word: &[bool]) -> usize {
    word.iter().fold(0, |i, &b| 2 * i + usize::from(b))
}

#[test]
fn table_order_and_machine_prices() {
    for depth in 0..=8 {
        let n = 1usize << depth;
        let (value, trace) = execute(depth, |q| Some((index(q) + 1) as u64)).unwrap();
        assert_eq!(value as usize, n * (n + 1) / 2);
        assert_eq!(trace.reads.iter().map(|q| index(q)).collect::<Vec<_>>(), (0..n).collect::<Vec<_>>());
        assert!(trace.reads.iter().all(|q| q.len() == depth));
        assert_eq!(trace.additions, n - 1);
        assert_eq!(trace.enters, 2 * (n - 1) + depth * n);
        assert_eq!(trace.returns, trace.enters);
        assert_eq!(trace.peak_frames, 2 * depth + 1);
        for price in [0, 1, 2, 9] {
            let charged = trace.enters + trace.returns + trace.additions + price * trace.reads.len();
            assert_eq!(charged + 5, n * (price + 2 * depth + 5));
        }
    }
}

#[test]
fn every_single_entry_changes_the_answer() {
    for depth in 0..=3 {
        let n = 1usize << depth;
        for table in 0..(1usize << n) {
            let sum = |mask: usize| execute(depth, |q| Some(((mask >> index(q)) & 1) as u64)).unwrap().0;
            assert_eq!(sum(table), table.count_ones() as u64);
            for key in 0..n {
                assert_eq!(sum(table | (1 << key)), sum(table & !(1 << key)) + 1);
            }
        }
    }
}

#[test]
fn missing_answer_and_zero_are_distinct() {
    for depth in 0..=4 {
        for missing in 0..(1usize << depth) {
            let error = execute(depth, |q| (index(q) != missing).then_some(0)).unwrap_err();
            assert_eq!(error.len(), depth);
            assert_eq!(index(&error), missing);
        }
        assert_eq!(execute(depth, |_| Some(0)).unwrap().0, 0);
    }
}
