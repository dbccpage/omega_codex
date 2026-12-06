#[test]
fn two_letter_decoder() {
    use crate::genesis_tm::{code_width, decode_binary, encode_binary};
    assert_eq!(code_width(2), 2);
    assert_eq!(encode_binary(2, &[0]), vec![false, false]);
    assert_eq!(decode_binary(2, &[false, false]), Some(vec![0]));
    assert_eq!(decode_binary(2, &[false]), None);
    assert_eq!(decode_binary(2, &[false, true]), None);
}
