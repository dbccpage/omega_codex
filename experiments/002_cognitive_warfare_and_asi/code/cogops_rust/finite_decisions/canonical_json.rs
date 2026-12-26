use serde::de::Error as _;
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::{borrow::Cow, collections::BTreeMap, fmt::Write};

/// Version 1 receipts bind the sorted, compact, ASCII JSON used by the finite reference.
pub fn digest(value: &Value) -> Result<String, serde_json::Error> {
    Ok(format!("{:x}", Sha256::digest(canonical(value)?)))
}

pub(super) fn same_metadata(left: &Value, right: &Value) -> bool {
    left == right
        || matches!((canonical(left), canonical(right)), (Ok(left), Ok(right)) if left == right)
}

pub(crate) fn canonical(value: &Value) -> Result<String, serde_json::Error> {
    let mut encoded = String::new();
    encode(value, &mut encoded)?;
    Ok(encoded)
}

fn encode(value: &Value, out: &mut String) -> Result<(), serde_json::Error> {
    match value {
        Value::Null => out.push_str("null"),
        Value::Bool(value) => out.push_str(if *value { "true" } else { "false" }),
        Value::String(text) => encode_string(text, out)?,
        Value::Number(number) => encode_number(number.as_str(), out)?,
        Value::Array(values) => {
            out.push('[');
            for (index, value) in values.iter().enumerate() {
                if index > 0 {
                    out.push(',');
                }
                encode(value, out)?;
            }
            out.push(']');
        }
        Value::Object(fields) => {
            out.push('{');
            let sorted = fields.iter().collect::<BTreeMap<_, _>>();
            for (index, (key, value)) in sorted.into_iter().enumerate() {
                if index > 0 {
                    out.push(',');
                }
                encode_string(key, out)?;
                out.push(':');
                encode(value, out)?;
            }
            out.push('}');
        }
    }
    Ok(())
}

fn encode_string(text: &str, out: &mut String) -> Result<(), serde_json::Error> {
    for character in serde_json::to_string(text)?.chars() {
        if character <= '\u{7e}' {
            out.push(character);
        } else {
            let mut units = [0; 2];
            for unit in character.encode_utf16(&mut units) {
                write!(out, "\\u{unit:04x}").expect("writing to String cannot fail");
            }
        }
    }
    Ok(())
}

fn encode_number(token: &str, out: &mut String) -> Result<(), serde_json::Error> {
    if !token.contains(['.', 'e', 'E']) {
        out.push_str(if token == "-0" { "0" } else { token });
        return Ok(());
    }

    // A fixture's metadata can include binary64 values. Version 1 prints
    // shortest round-trip representations with a signed, zero-padded exponent.
    let number: f64 = token.parse().map_err(serde_json::Error::custom)?;
    if number.is_infinite() {
        out.push_str(if number.is_sign_negative() {
            "-Infinity"
        } else {
            "Infinity"
        });
        return Ok(());
    }
    let text = format!("{number:?}");
    let (mantissa, exponent) = match text.split_once('e') {
        Some((mantissa, exponent)) => {
            let exponent = exponent.parse().map_err(serde_json::Error::custom)?;
            (mantissa, Some(exponent))
        }
        None => (text.as_str(), None),
    };
    out.push_str(&round_even_mantissa(
        number,
        mantissa,
        exponent.unwrap_or(0),
    ));
    if let Some(exponent) = exponent {
        write!(out, "e{exponent:+03}").expect("writing to String cannot fail");
    }
    Ok(())
}

fn round_even_mantissa(number: f64, mantissa: &str, exponent: i32) -> Cow<'_, str> {
    let last = *mantissa
        .as_bytes()
        .last()
        .expect("a finite mantissa has a digit");
    if last & 1 == 0 {
        return Cow::Borrowed(mantissa);
    }
    let digits = mantissa
        .bytes()
        .filter(u8::is_ascii_digit)
        .fold(0_u64, |value, digit| value * 10 + u64::from(digit - b'0'));
    let places = mantissa
        .split_once('.')
        .map_or(0, |(_, fractional)| fractional.len() as i32);
    let scale = exponent - places;

    // Python chooses the even last digit when two shortest decimals are
    // equally close. Rust can choose the larger magnitude at these ties.
    if !is_midpoint(number, 2 * digits - 1, scale) {
        return Cow::Borrowed(mantissa);
    }
    let mut rounded = mantissa[..mantissa.len() - 1].to_owned();
    rounded.push(char::from(last - 1));
    let alternate = format!("{rounded}e{exponent}").parse::<f64>();
    if alternate.is_ok_and(|value| value.to_bits() == number.to_bits()) {
        Cow::Owned(rounded)
    } else {
        Cow::Borrowed(mantissa)
    }
}

/// Test whether |number| is exactly `odd_decimal * 10^scale / 2`.
fn is_midpoint(number: f64, odd_decimal: u64, scale: i32) -> bool {
    let bits = number.to_bits();
    let exponent = ((bits >> 52) & 0x7ff) as i32;
    let fraction = bits & ((1 << 52) - 1);
    let significand = if exponent == 0 {
        fraction
    } else {
        fraction | (1 << 52)
    };
    let twos = significand.trailing_zeros();
    let binary_scale = exponent.max(1) - 1075 + twos as i32;
    if binary_scale != scale - 1 {
        return false;
    }
    let odd_binary = significand >> twos;
    let Some(fives) = 5_u64.checked_pow(scale.unsigned_abs()) else {
        return false;
    };
    if scale < 0 {
        odd_binary.checked_mul(fives) == Some(odd_decimal)
    } else {
        odd_decimal.checked_mul(fives) == Some(odd_binary)
    }
}
