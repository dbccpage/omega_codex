use crate::Certificate;

pub(crate) fn complete(outer: [bool; 4], chord: bool) -> u8 {
    outer
        .into_iter()
        .enumerate()
        .fold(u8::from(chord) << 4, |bits, (i, b)| {
            bits | (u8::from(b) << i)
        })
}

pub fn face_defects(bits: u8) -> u8 {
    let left = (bits ^ (bits >> 1) ^ (bits >> 4)) & 1;
    let right = ((bits >> 2) ^ (bits >> 3) ^ (bits >> 4)) & 1;
    left | (right << 1)
}

/// Fixed five-edge carrier only. Invalid wider masks are refused.
/// Returns the lexicographically least (Hamming cost, edit-mask) solution.
pub fn minimum_edit(bits: u8, editable: u8) -> Option<Certificate> {
    if bits >= 32 || editable >= 32 {
        return None;
    }
    let edit = (0u8..32)
        .filter(|e| e & !editable == 0 && face_defects(bits ^ e) == 0)
        .min_by_key(|e| (e.count_ones(), *e))?;
    let repaired = bits ^ edit;
    let u1 = repaired & 1;
    let u3 = u1 ^ ((repaired >> 1) & 1);
    let u2 = u3 ^ ((repaired >> 2) & 1);
    Some(Certificate {
        edit_mask: edit,
        vertex_labels: (u1 << 1) | (u2 << 2) | (u3 << 3),
        minimum_flips: edit.count_ones(),
    })
}
