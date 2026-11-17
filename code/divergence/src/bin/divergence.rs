//! Print the Challenger residual report as JSON (hand-formatted, std-only).
use perception_divergence::{challenger, kuran, normalize, Descent, Local};

fn main() {
    let d = challenger::dag();
    let res = d.residuals().expect("valid fixture");
    let top = d.index("level_i_ii").unwrap();
    println!("{{");
    println!("  \"theta_trace\": {:?},", normalize(1, &challenger::FLIGHTS));
    println!("  \"residuals\": [");
    for (i, r) in res.iter().enumerate() {
        let comma = if i + 1 < res.len() { "," } else { "" };
        println!(
            "    {{\"node\": \"{}\", \"report\": {}, \"pooled\": {}, \"institutional_exp\": {}, \"pooled_exp\": {}, \"residual\": {}}}{}",
            r.node, r.report, r.pooled, r.institutional_exp, r.pooled_exp, r.residual, comma
        );
    }
    println!("  ],");
    let greens = d.local_checks().unwrap().iter().filter(|(_, _, v)| *v == Local::Green).count();
    println!("  \"local_green_edges\": {}, \"edges\": {},", greens, d.edges.len());
    match d.descent(top).unwrap() {
        Descent::Collision { left, right, report, exps } => println!(
            "  \"top_collision\": {{\"left\": {:?}, \"right\": {:?}, \"report\": {}, \"exps\": [{}, {}]}},",
            left, right, report, exps.0, exps.1
        ),
        Descent::Decoder(_) => println!("  \"top_collision\": null,"),
    }
    println!("  \"top_irreducible\": {},", d.irreducible(top).unwrap());
    let room = [0, 0, 3, 3, 4];
    println!(
        "  \"kuran_room\": {{\"trace\": {:?}, \"tipping_gap\": {}}}",
        kuran::cascade(&room),
        kuran::tipping_gap(&room)
    );
    println!("}}");
}
