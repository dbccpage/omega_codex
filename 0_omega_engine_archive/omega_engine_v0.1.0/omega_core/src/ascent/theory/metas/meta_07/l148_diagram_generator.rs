//! --- yaml
//! title: L148 Diagram Generator
//! file_name: l148_diagram_generator.rs
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Meta Verification
//! substrate: Rust
//! version: 1
//! ---

//! L148 — Diagram Generator (RU-TEXTBOOK)
//!
//! **Operator:** Generates TikZ representations for categorical string diagrams.
//!
//! ```text
//! generate_tikz: (StringDiagram) → String
//! ```

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Spider {
    pub id: u32,
    pub x: f64,
    pub y: f64,
    pub color: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Wire {
    pub source: u32,
    pub target: u32,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct StringDiagram {
    pub spiders: Vec<Spider>,
    pub wires: Vec<Wire>,
}

pub fn generate_tikz(diagram: &StringDiagram) -> String {
    let mut out = String::from("\\begin{tikzpicture}\n");
    {
        let mut __iter = (&diagram.spiders).into_iter();
        loop {
            match __iter.next() {
                Some(s) => {
                    let style = if s.color == "green" {
                        "Z node"
                    } else {
                        "X node"
                    };
                    out.push_str(&format!(
                        "  \\node[{}] (s{}) at ({}, {}) {{}};\n",
                        style, s.id, s.x, s.y
                    ));
                }
                None => break,
            }
        }
    }
    {
        let mut __iter = (&diagram.wires).into_iter();
        loop {
            match __iter.next() {
                Some(w) => {
                    out.push_str(&format!("  \\draw (s{}) -- (s{});\n", w.source, w.target));
                }
                None => break,
            }
        }
    }
    out.push_str("\\end{tikzpicture}");
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_tikz_generation() {
        let diag = StringDiagram {
            spiders: vec![
                Spider {
                    id: 1,
                    x: 0.0,
                    y: 0.0,
                    color: "green".into(),
                },
                Spider {
                    id: 2,
                    x: 1.0,
                    y: 0.0,
                    color: "red".into(),
                },
            ],
            wires: vec![Wire {
                source: 1,
                target: 2,
            }],
        };
        let tex = generate_tikz(&diag);
        assert!(tex.contains("\\node[Z node] (s1) at (0, 0) {};"));
        assert!(tex.contains("\\draw (s1) -- (s2);"));
    }
}
