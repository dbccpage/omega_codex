//! The signed dependent term YY = -(XX)(ZZ) and the finite output carrier.
// The workspace excludes the full symbol host. Compile only its two published inputs.
#[path = "../../tfqm_import/engine/engine_symbol_host_runtime/src/f2.rs"]
pub mod f2;
#[path = "../../tfqm_import/engine/engine_symbol_host_runtime/src/stabilizer/mod.rs"]
pub mod stabilizer;
use stabilizer::{solve, StabilizerOutcome};
use serde_json::{json, Value};

fn term(id: &str, word: &str, target: i8, weight: i64) -> Value {
    json!({"id":id,"pauli":word,"target":target,"weight":weight})
}

fn solved(n: usize, terms: &[Value], expected: [i64; 2], multiplicity: u64) {
    match solve(&json!({"id":"replay","n":n,"terms":terms})) {
        StabilizerOutcome::Solved {
            energy,
            degeneracy,
            basis,
            minimizers,
            ..
        } => {
            assert_eq!(energy, expected);
            assert_eq!(degeneracy, multiplicity);
            assert_eq!(
                degeneracy,
                (1u64 << (n - basis.len())) * minimizers.len() as u64
            );
        }
        outcome => panic!("{outcome:?}"),
    }
}

fn main() {
    solved(8, &[], [0, 1], 256);
    solved(
        2,
        &[
            term("a", "XX", 1, 1),
            term("b", "ZZ", 1, 1),
            term("c", "YY", 1, 1),
        ],
        [1, 1],
        3,
    );
    solved(
        3,
        &[
            term("a", "XXI", 1, 1),
            term("b", "ZZI", 1, 1),
            term("c", "YYI", -1, 1),
        ],
        [0, 1],
        2,
    );
    solved(2, &[term("i", "II", -1, 3)], [3, 1], 4);
    let huge = [term("a", "I", -1, i64::MAX), term("b", "I", -1, i64::MAX)];
    assert!(matches!(solve(&json!({"n":1,"terms":huge})),
        StabilizerOutcome::Unknown {refusal_code,..} if refusal_code=="ENERGY_WIDTH_EXCEEDED"));
}
