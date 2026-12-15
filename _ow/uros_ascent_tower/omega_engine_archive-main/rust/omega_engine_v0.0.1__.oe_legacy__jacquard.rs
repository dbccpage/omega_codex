
use crate::ascent::algebra::lambdas::l326::warp::LambdaId;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct OperadOp {
    pub name: String,
    pub arity: usize,
    pub instruction: Vec<usize>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct JacquardProgram {
    pub name: String,
    pub root: OperadOp,
    pub children: Vec<JacquardProgram>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct JacquardController {
    pub operations: Vec<OperadOp>,
}

impl JacquardController {
    pub fn new() -> Self {
        Self {
            operations: Vec::new(),
        }
    }

    pub fn register_op(&mut self, name: &str, arity: usize, instruction: Vec<usize>) {
        self.operations.push(OperadOp {
            name: name.to_string(),
            arity,
            instruction,
        });
    }

    pub fn execute(&self, op: &OperadOp, inputs: &[LambdaId]) -> Option<Vec<LambdaId>> {
        if inputs.len() < op.arity {
            return None;
        }

        let result: Option<Vec<_>> = op
            .instruction
            .iter()
            .map(|&idx| inputs.get(idx).cloned())
            .collect();

        result
    }

    pub fn compose(&self, outer: &OperadOp, inners: &[OperadOp]) -> Option<OperadOp> {
        if inners.len() != outer.arity {
            return None;
        }

        let mut offsets = vec![0usize];
        for inner in inners {
            let last = offsets.last().unwrap();
            offsets.push(last + inner.arity);
        }
        let total_arity = *offsets.last().unwrap();

        let mut composed_instruction = Vec::new();
        for &outer_idx in &outer.instruction {
            if outer_idx >= inners.len() {
                return None;
            }
            let inner = &inners[outer_idx];
            let offset = offsets[outer_idx];
            for &inner_idx in &inner.instruction {
                composed_instruction.push(offset + inner_idx);
            }
        }

        Some(OperadOp {
            name: format!(
                "{}∘({})",
                outer.name,
                inners
                    .iter()
                    .map(|i| i.name.as_str())
                    .collect::<Vec<_>>()
                    .join(",")
            ),
            arity: total_arity,
            instruction: composed_instruction,
        })
    }

    pub fn verify_associativity(
        &self,
        f: &OperadOp,
        gs: &[OperadOp],
        hs: &[Vec<OperadOp>],
    ) -> bool {
        if gs.len() != f.arity {
            return false;
        }
        if hs.len() != gs.len() {
            return false;
        }

        let inner_composed: Option<Vec<OperadOp>> = gs
            .iter()
            .zip(hs.iter())
            .map(|(g, h_vec)| self.compose(g, h_vec))
            .collect();

        let left = inner_composed.and_then(|inners| self.compose(f, &inners));

        let fg = self.compose(f, gs);
        let flat_hs: Vec<OperadOp> = hs.iter().flat_map(|v| v.iter().cloned()).collect();
        let right = fg.and_then(|fg_op| self.compose(&fg_op, &flat_hs));

        match (left, right) {
            (Some(l), Some(r)) => l.instruction == r.instruction,
            (None, None) => true,
            _ => false,
        }
    }
}

impl Default for JacquardController {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_execute_op() {
        let controller = JacquardController::new();
        let op = OperadOp {
            name: "swap".to_string(),
            arity: 2,
            instruction: vec![1, 0], // Swap inputs
        };
        let inputs = vec![LambdaId(5), LambdaId(10)];
        let result = controller.execute(&op, &inputs);
        assert_eq!(result, Some(vec![LambdaId(10), LambdaId(5)]));
    }

    #[test]
    fn test_execute_insufficient_inputs() {
        let controller = JacquardController::new();
        let op = OperadOp {
            name: "triple".to_string(),
            arity: 3,
            instruction: vec![0, 1, 2],
        };
        let inputs = vec![LambdaId(1), LambdaId(2)]; // Only 2
        assert!(controller.execute(&op, &inputs).is_none());
    }

    #[test]
    fn test_operad_composition() {
        let controller = JacquardController::new();
        let outer = OperadOp {
            name: "pair".to_string(),
            arity: 2,
            instruction: vec![0, 1],
        };
        let inner0 = OperadOp {
            name: "id".to_string(),
            arity: 1,
            instruction: vec![0],
        };
        let inner1 = OperadOp {
            name: "id".to_string(),
            arity: 1,
            instruction: vec![0],
        };

        let composed = controller.compose(&outer, &[inner0, inner1]);
        assert!(composed.is_some());
        let composed = composed.unwrap();
        assert_eq!(composed.arity, 2);
        assert_eq!(composed.instruction, vec![0, 1]);
    }

    #[test]
    fn test_register_and_count() {
        let mut controller = JacquardController::new();
        controller.register_op("id", 1, vec![0]);
        controller.register_op("swap", 2, vec![1, 0]);
        assert_eq!(controller.operations.len(), 2);
    }
}
