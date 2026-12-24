#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Instruction {
    Tap,
    Delete,
}

/// Execute against a fixed input snapshot and count executed instructions.
/// Delete returns immediately. A card without Delete returns the input intact.
pub fn run(program: &[Instruction], input: &[Instruction]) -> (Vec<Instruction>, usize) {
    let Some(delete) = program.iter().position(|&i| i == Instruction::Delete) else {
        return (input.to_vec(), program.len());
    };
    let first_tap = input.iter().position(|&i| i == Instruction::Tap);
    let output = input
        .iter()
        .copied()
        .enumerate()
        .filter_map(|(index, instruction)| (Some(index) != first_tap).then_some(instruction))
        .collect();
    (output, delete + 1)
}

pub fn step(program: &[Instruction]) -> (Vec<Instruction>, usize) {
    run(program, program)
}
