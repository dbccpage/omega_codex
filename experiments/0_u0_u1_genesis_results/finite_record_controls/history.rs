use linear_algebra::backend::basic_matrix::BasicMatrix;
use linear_algebra::semiring_lumpability::lumpable_quotient;
use std::collections::BTreeMap;
use std::fmt::Write;

fn dot(mask: u8, state: u8) -> u8 {
    ((mask & state).count_ones() % 2) as u8
}

struct System {
    low_row: u8,
    high_row: u8,
    reader: u8,
}

impl System {
    fn step(&self, state: u8) -> u8 {
        dot(self.low_row, state) | (dot(self.high_row, state) << 1)
    }

    fn reading(&self, state: u8) -> u8 {
        dot(self.reader, state)
    }

    // Group starting states by the readings available to the party.
    fn histories(&self, width: usize) -> BTreeMap<Vec<u8>, Vec<usize>> {
        let mut groups = BTreeMap::new();
        for start in 0..4u8 {
            let mut state = start;
            let mut history = Vec::new();
            for _ in 0..width {
                history.push(self.reading(state));
                state = self.step(state);
            }
            groups
                .entry(history)
                .or_insert_with(Vec::new)
                .push(usize::from(start));
        }
        groups
    }

    fn next_reading(&self, mut state: u8, width: usize) -> u8 {
        for _ in 0..width {
            state = self.step(state);
        }
        self.reading(state)
    }

    fn collision(&self, groups: &BTreeMap<Vec<u8>, Vec<usize>>, width: usize) -> Option<(u8, u8)> {
        for group in groups.values() {
            for (i, &a) in group.iter().enumerate() {
                for &b in &group[i + 1..] {
                    if self.next_reading(a as u8, width) != self.next_reading(b as u8, width) {
                        return Some((a as u8, b as u8));
                    }
                }
            }
        }
        None
    }
}

#[test]
fn census_and_witnesses() {
    let mut census = [0; 3];
    let mut rows = String::from(
        "low_row,high_row,reader,min_readings,start_a,start_b,shared_reading,next_a,next_b\n",
    );
    for low_row in 0..4 {
        for high_row in 0..4 {
            for reader in 0..4 {
                let system = System {
                    low_row,
                    high_row,
                    reader,
                };
                let transition = BasicMatrix::try_from_fn(4, 4, |from, to| {
                    i64::from(system.step(from as u8) as usize == to)
                })
                .unwrap();
                let mut minimum = None;
                let mut witness = None;
                for width in 0..=2 {
                    let groups = system.histories(width);
                    let collision = system.collision(&groups, width);
                    if collision.is_none() && minimum.is_none() {
                        minimum = Some(width);
                    }
                    if width == 1 {
                        witness = collision;
                    }
                    if width > 0 {
                        let blocks: Vec<_> = groups.into_values().collect();
                        let quotient = lumpable_quotient(&transition, &blocks).unwrap();
                        assert_eq!(quotient.is_some(), collision.is_none());
                    }
                }
                let minimum = minimum.expect("two readings must suffice on this carrier");
                census[minimum] += 1;
                write!(rows, "{low_row:02b},{high_row:02b},{reader:02b},{minimum}").unwrap();
                if let Some((a, b)) = witness {
                    let shared = system.reading(a);
                    assert_eq!(shared, system.reading(b));
                    let (next_a, next_b) = (system.next_reading(a, 1), system.next_reading(b, 1));
                    writeln!(rows, ",{a:02b},{b:02b},{shared},{next_a},{next_b}").unwrap();
                } else {
                    rows.push_str(",,,,,\n");
                }
            }
        }
    }
    assert_eq!(census, [16, 24, 24]);
    assert_eq!(rows, include_str!("history.csv").replace("\r\n", "\n"));
}

#[test]
fn filing_sheets_agree_before_liv_keeps_and_then_diverge() {
    // Project the two filing sheets to the parties' current endorsements.
    let jointly_endorsed = |(liv, tom): (bool, bool)| liv && tom;
    let liv_keeps = |(_, tom): (bool, bool)| (true, tom);
    let sheets = [(false, true), (false, false)];
    assert_eq!(sheets.map(jointly_endorsed), [false, false]);
    assert_eq!(sheets.map(liv_keeps).map(jointly_endorsed), [true, false]);
    for liv in [false, true] {
        for tom in [false, true] {
            assert_eq!(jointly_endorsed(liv_keeps((liv, tom))), tom);
        }
    }
}
