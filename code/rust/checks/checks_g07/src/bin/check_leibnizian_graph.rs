fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    std::process::exit(checks_g07::check_leibnizian_graph::main(&args));
}
