
pub fn diagonal(matrix: &[Vec<u8>]) -> Vec<u8> {
    matrix
        .iter()
        .enumerate()
        .map(|(i, row)| if i < row.len() { 1 - row[i] } else { 0 })
        .collect()
}

pub fn verify_diagonal(matrix: &[Vec<u8>], d: &[u8]) -> bool {
    matrix
        .iter()
        .enumerate()
        .all(|(i, row)| i >= d.len() || i >= row.len() || d[i] != row[i])
}

pub fn diagonal_witnesses(matrix: &[Vec<u8>]) -> Vec<usize> {
    let _d = diagonal(matrix);
    matrix.iter().enumerate().map(|(i, _row)| i).collect()
}

pub fn diagonal_string(strings: &[&str]) -> String {
    strings
        .iter()
        .enumerate()
        .map(|(i, s)| {
            let ch = s.chars().nth(i).unwrap_or('a');
            if ch == 'z' {
                'a'
            } else {
                (ch as u8 + 1) as char
            }
        })
        .collect()
}

pub fn power_set_size(n: usize) -> u128 {
    if n >= 128 {
        return u128::MAX;
    }
    1u128 << n
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_diagonal_flips() {
        let matrix = vec![vec![0, 1, 0], vec![1, 1, 0], vec![0, 0, 1]];
        let d = diagonal(&matrix);
        assert_eq!(d, vec![1, 0, 0]); // Flipped diagonal
        assert!(verify_diagonal(&matrix, &d));
    }

    #[test]
    fn test_diagonal_differs_from_all_rows() {
        let matrix = vec![
            vec![1, 0, 0, 0],
            vec![0, 0, 1, 0],
            vec![0, 1, 1, 0],
            vec![1, 1, 0, 0],
        ];
        let d = diagonal(&matrix);
        for (i, row) in matrix.iter().enumerate() {
            assert_ne!(d[i], row[i], "Diagonal should differ at position {}", i);
        }
    }

    #[test]
    fn test_power_set_size() {
        assert_eq!(power_set_size(0), 1);
        assert_eq!(power_set_size(3), 8);
        assert_eq!(power_set_size(10), 1024);
    }
}
