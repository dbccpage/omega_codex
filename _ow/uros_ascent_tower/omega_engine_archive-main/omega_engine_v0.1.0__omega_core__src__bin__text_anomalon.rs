use num_complex::Complex;
use std::collections::HashMap;

#[derive(Debug, Clone, PartialEq)]
pub struct JointSection {
    pub qm: Complex<f64>,
    pub gr: f64,
}

pub fn make_triangle_loop() -> (Vec<String>, Vec<(String, String)>) {
    let nodes = vec!["A".to_string(), "B".to_string(), "C".to_string()];
    let edges = vec![
        ("A".to_string(), "B".to_string()),
        ("B".to_string(), "C".to_string()),
        ("C".to_string(), "A".to_string()),
    ];
    (nodes, edges)
}

pub fn refined_loop(n: usize) -> (Vec<String>, Vec<(String, String)>) {
    let mut nodes = Vec::new();
    let mut edges = Vec::new();
    for i in 0..n {
        nodes.push(format!("s_{}", i));
    }
    for i in 0..n {
        edges.push((nodes[i].clone(), nodes[(i + 1) % n].clone()));
    }
    (nodes, edges)
}

pub fn qm_weight(t: f64) -> Complex<f64> {
    // Explicit winding / phase accumulation (wrapping around S1)
    let theta = 2.0 * std::f64::consts::PI * t;
    Complex::new(theta.cos(), theta.sin()) // or Complex::from_polar(1.0, theta)
}

pub fn gr_weight(t: f64) -> f64 {
    t / (1.0 + t)
}

pub fn assign_joint_section(nodes: &[String]) -> HashMap<String, JointSection> {
    let mut map = HashMap::new();
    let n = nodes.len();
    for (i, node) in nodes.iter().enumerate() {
        let t = if n > 0 { i as f64 / n as f64 } else { 0.0 };
        map.insert(
            node.clone(),
            JointSection {
                qm: qm_weight(t),
                gr: gr_weight(t),
            },
        );
    }
    map
}

pub fn compute_loop_defect(
    edges: &[(String, String)],
    section: &HashMap<String, JointSection>,
) -> f64 {
    let mut total = 0.0;
    for edge in edges {
        let src = section.get(&edge.0).unwrap();
        let tgt = section.get(&edge.1).unwrap();

        let phase_diff = src.qm * tgt.qm.conj();
        let phase_angle = phase_diff.arg(); // ∈ (-π, π)

        let geom_diff = tgt.gr - src.gr;
        let cross_defect = phase_angle - geom_diff;

        total += cross_defect;
    }
    total
}

// Phase-aware averaging!
fn average_phase(values: &[Complex<f64>]) -> Complex<f64> {
    let mut sum = Complex::new(0.0, 0.0);
    for v in values {
        sum += v;
    }
    let norm = sum.norm();
    if norm > 1e-15 {
        sum / norm
    } else {
        Complex::new(1.0, 0.0) // fallback symmetry break
    }
}

pub fn autopoietic_reduce(
    nodes: &[String],
    edges: &[(String, String)],
    mut section: HashMap<String, JointSection>,
    n_iterations: usize,
) -> (f64, HashMap<String, JointSection>) {
    for _ in 0..n_iterations {
        let mut next_section = section.clone();
        for node in nodes {
            let mut geom_sum = section[node].gr;
            let mut phase_vals = vec![section[node].qm];
            let mut count = 1.0;

            for edge in edges {
                if &edge.0 == node {
                    phase_vals.push(section[&edge.1].qm);
                    geom_sum += section[&edge.1].gr;
                    count += 1.0;
                } else if &edge.1 == node {
                    phase_vals.push(section[&edge.0].qm);
                    geom_sum += section[&edge.0].gr;
                    count += 1.0;
                }
            }

            next_section.insert(
                node.clone(),
                JointSection {
                    qm: average_phase(&phase_vals),
                    gr: geom_sum / count,
                },
            );
        }
        section = next_section;
    }

    let final_residual = compute_loop_defect(edges, &section);
    (final_residual, section)
}

fn main() {
    let (nodes, edges) = make_triangle_loop();
    let section = assign_joint_section(&nodes);
    let initial = compute_loop_defect(&edges, &section);
    let (final_defect, _) = autopoietic_reduce(&nodes, &edges, section.clone(), 500);

    println!("=== COMPLEX U(1) TRIANGLE LOOP (500 iterations) ===");
    println!("Initial loop defect: {:.6}", initial);
    println!("Final loop defect:   {:.6}", final_defect);
    println!();

    println!("=== MESH REFINEMENT SCALING (500 iterations) ===");
    for &n in &[3, 6, 12, 24, 48, 96, 192] {
        let (nodes, edges) = refined_loop(n);
        let section = assign_joint_section(&nodes);
        let (final_defect, _) = autopoietic_reduce(&nodes, &edges, section, 500);
        println!("N = {:>3} → loop defect (resid) = {:.6}", n, final_defect);
    }
}
