use crate::obstruction_engine::types::failure_transform::TransformFailure;
pub fn is_bit8(input: &str) -> bool {
    input.len() == 8 && input.chars().all(|c| c == '0' || c == '1')
}

pub fn parse_bit8(input: &str) -> Result<u8, TransformFailure> {
    if is_bit8(input) {
        u8::from_str_radix(input, 2).map_err(|_| TransformFailure::UndefinedTransformation)
    } else {
        Err(TransformFailure::OutsideAdmissibleDomain)
    }
}

pub fn caesar_shift(input: &str, shift: i32) -> String {
    let mut result = String::with_capacity(input.len());

    for c in input.chars() {
        if c.is_ascii_uppercase() {
            let base = b'A' as i32;
            let num = (c as i32) - base;
            let shifted = (num + shift).rem_euclid(26) + base;
            result.push(shifted as u8 as char);
        } else if c.is_ascii_lowercase() {
            let base = b'a' as i32;
            let num = (c as i32) - base;
            let shifted = (num + shift).rem_euclid(26) + base;
            result.push(shifted as u8 as char);
        } else {
            result.push(c);
        }
    }

    result
}

pub fn roman_value(c: char) -> Result<i64, TransformFailure> {
    match c {
        'I' => Ok(1),
        'V' => Ok(5),
        'X' => Ok(10),
        'L' => Ok(50),
        'C' => Ok(100),
        'D' => Ok(500),
        'M' => Ok(1000),
        _ => Err(TransformFailure::UndefinedTransformation),
    }
}
