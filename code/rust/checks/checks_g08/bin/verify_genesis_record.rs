fn main() {
    match checks_g08::genesis_record::verify(&codex_check_common::repo_root()) {
        Ok(result) => println!("{}", result.dumps(Some(2), false)),
        Err(e) => {
            eprintln!("RuntimeError: {e}");
            std::process::exit(1);
        }
    }
}
