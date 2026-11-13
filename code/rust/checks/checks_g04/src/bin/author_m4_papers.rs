//! Replaces `scripts/author_m4_papers.py`: writes the Milestone 4 derivation papers into
//! `dag/derivations/03_finite_obstruction/`, overwriting them. Nothing is written when any
//! paper contains a forbidden claim word (exit status 1).

use checks_g04::papers;

fn main() {
    let root = codex_check_common::repo_root();
    let result = papers::author_m4().and_then(|p| papers::write_papers(&root, &p).map(|_| p));
    match result {
        Ok(written) => {
            for p in &written {
                let name = p.rel_path.rsplit('/').next().unwrap_or(&p.rel_path);
                println!("Authored: {name} ({} characters)", p.content.chars().count());
            }
            println!("All {} derivation papers generated cleanly.", written.len());
        }
        Err(e) => {
            eprintln!("{e}");
            std::process::exit(1);
        }
    }
}
