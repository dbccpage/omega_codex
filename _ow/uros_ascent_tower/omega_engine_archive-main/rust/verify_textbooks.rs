use anomalon_core::compiler::lexer::tokenize;
use anomalon_core::compiler::parser::parse;
use std::fs;
use std::path::Path;

fn main() {
    let dir_path = Path::new("../docs/autop/textbook");
    let mut success_count = 0;
    let mut failure_count = 0;

    for entry in fs::read_dir(dir_path).expect("failed to read textbook dir") {
        let entry = entry.unwrap();
        let path = entry.path();

        if path.extension().and_then(|s| s.to_str()) == Some("atp") {
            let content = fs::read_to_string(&path).unwrap();
            println!("Testing {:?}", path.file_name().unwrap());

            let tokens = tokenize(&content);
            let lex_errors: Vec<_> = tokens.iter().filter(|t| t.token.is_err()).collect();
            if !lex_errors.is_empty() {
                println!("  -> Lexer failed: {:?}", lex_errors);
                failure_count += 1;
                continue;
            }

            match parse(&tokens) {
                Ok(_module) => {
                    println!("  -> Parsed successfully.");
                    success_count += 1;
                }
                Err(e) => {
                    let mut snippet = String::new();
                    if let Some(span) = e.span {
                        snippet = content
                            .chars()
                            .skip(span.start.max(20) - 20)
                            .take(40)
                            .collect();
                    }
                    println!("  -> Parse failed: {}\n     Near: {:?}", e.message, snippet);
                    failure_count += 1;
                }
            }
        }
    }

    println!(
        "\nSummary: {} succeeded, {} failed",
        success_count, failure_count
    );
    if failure_count > 0 {
        std::process::exit(1);
    }
}
