use inquiry_boundary::{blind_source, institutional_dark_age as ida};

fn main() {
    let name = std::env::args().nth(1).expect("single, multi, or protocol");
    match name.as_str() {
        "single" => println!("{}", blind_source::run_ast06_strong_competitor_benchmark().unwrap()),
        "multi" => println!("{}", blind_source::run_multiturn_sandboxed_ci_benchmark().unwrap()),
        "protocol" => {
            let config = ida::canonical_ast07_preregistration();
            ida::validate_ast07_preregistration(&config).unwrap();
            println!("{} {} {} {}", config.protocol_id, config.collected_articles,
                config.max_articles, config.min_annotators);
        }
        _ => panic!("unknown record"),
    }
}
