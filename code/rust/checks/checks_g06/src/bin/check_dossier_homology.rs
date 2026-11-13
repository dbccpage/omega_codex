//! Recomputes Betti numbers, Smith certificates and chain torsion of the eight PFP demo
//! dossiers and runs the refusal controls. Prints the key-sorted JSON report and then
//! PASS (exit 0) or FAIL (exit 1). Arguments are ignored.

fn main() {
    let (text, code) = checks_g06::dossier_homology::main_report();
    println!("{text}");
    std::process::exit(code);
}
