//! --- yaml
//! title: omega006
//! file_name: omega006.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/arrows/omega006.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
use crate::arrows::kit::{Arrow, Violation, Ctx, St};
use crate::types::ir::{IR, Node, LiteralKind};
use std::sync::Arc;

pub fn check_magic_numbers() -> Arrow<IR, ()> {
    Arc::new(move |_ctx: &Ctx, st: St, ir: IR| {
        let mut violations = vec![];
        visit_node(&ir.root, &ir.file_path, &mut violations);
        Ok((violations, st, ()))
    })
}

fn visit_node(node: &Node, file_path: &str, violations: &mut Vec<Violation>) {
    match node {
        Node::Module { body, .. } => {
            for child in body {
                visit_node(child, file_path, violations);
            }
        }
        Node::Function { body, .. } => {
            for child in body {
                visit_node(child, file_path, violations);
            }
        }
        Node::Class { body, .. } => {
            for child in body {
                visit_node(child, file_path, violations);
            }
        }
        Node::Literal { value, kind, line } => {
            if matches!(kind, LiteralKind::Integer | LiteralKind::Float) {
                if !is_allowed(value) {
                    violations.push(Violation {
                        rule_id: "Omega006".to_string(),
                        msg: format!("Magic number '{}' found at {}:{}", value, file_path, line),
                        severity: "Diamond".to_string(), // In new system, maybe Coal? Sticking to Diamond per prompt/context
                    });
                }
            }
        }
        _ => {} // Ignore imports/calls for now
    }
}

fn is_allowed(val: &str) -> bool {
    matches!(val, "0" | "1" | "-1" | "0.0" | "1.0")
}
