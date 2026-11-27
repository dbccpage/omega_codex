use std::io::{self, BufRead};

fn main() {
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        if line.is_empty() {
            continue;
        }
        let out = engine_finite_probability::pfp_wdp_quotient_sequence::replay(&line).expect("unknown public-input line");
        println!("{}", out);
    }
}
