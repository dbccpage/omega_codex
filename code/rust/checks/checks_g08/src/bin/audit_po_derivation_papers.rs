fn main() {
    if let Err(e) = checks_g08::po_papers::run() {
        eprintln!("ValueError: {e}");
        std::process::exit(1);
    }
}
