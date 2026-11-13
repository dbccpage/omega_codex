fn main() {
    match checks_g08::one_way_of_seeing::run_all_checks() {
        Ok(summary) => println!("{}", summary.dumps(Some(2), false)),
        Err(e) => {
            eprintln!("{e}");
            std::process::exit(1);
        }
    }
}
