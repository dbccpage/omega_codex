use std::fs;
use anomalon_core::compiler::lexer::tokenize;
use anomalon_core::compiler::parser::parse;

fn main() {
    let source = fs::read_to_string(".autop/autop/textbook/meron_cluster.atp").unwrap();
    let tokens = tokenize(&source);
    match parse(&tokens) {
        Ok(module) => println!("Parse successful! Declarations: {}", module.declarations.len()),
        Err(e) => println!("Parse error: {}", e),
    }
}
