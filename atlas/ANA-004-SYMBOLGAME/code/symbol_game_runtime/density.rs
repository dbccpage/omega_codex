//! The byte-feature density reading of a text: `engine::quantum::prompt_density`.
//!
//! This is the successor of the old SBE density matrix (rho = (1/N) sum |psi_i><psi_i|
//! over ordered token windows). The factors are dropped from the output; the
//! spectrum, purity, entropy and effective rank are kept with the module's own
//! scope note and the labels of the quantum-information view (Gate A, R1/R2).
//! Every number here is a floating-point diagnostic produced by the sealed
//! `prompt_density` module; this file contains no floating-point token and
//! authorises nothing. AuthorityEffect: None.

use engine::quantum::prompt_density::{compare, observe, PromptDensityReport, DEFAULT_DIM};
use serde_json::{json, Value};

pub const SCOPE: &str = "Byte-feature density of your text (a representation, not its meaning). \
rho is a 128-coordinate matrix built from SHA-256-hashed whitespace-delimited words, word positions and word pairs \
in up to 16 consecutive slices of the text; its eigenvalues sum to 1. \
These numbers describe byte structure only. They do not measure truth, safety, meaning or agreement, and hash collisions are possible.";

/// What the numbers are, as a number kind (shown beside every density number).
pub const NUMERIC_KIND: &str = "floating-point diagnostic (f64), not a certified value";

/// Tolerance statement shown with every density number.
pub const TOLERANCE_NOTE: &str = "Floating-point diagnostic. Eigenvalues at or below the report's spectrum_tolerance are counted as zero \
(numerical_rank). Divergences under 1e-8 bits are floating-point noise and are shown as \"0 within tolerance\".";

/// QJSD below this power of ten (bits) is shown as zero within tolerance.
pub const QJSD_TOLERANCE_POW10: u32 = 8;

/// Corrected scope of the divergence (Gate A section 3): 0 iff the matrices are equal.
pub const QJSD_SCOPE: &str = "Quantum Jensen-Shannon divergence, in bits, between the seed's and the answer's density matrices under the same 128-coordinate feature profile. \
It is 0 only when the two matrices are equal (values under 1e-8 are floating-point noise) and 1 when their supports are orthogonal. \
Equal eigenvalues do not make it 0. It measures distance in this hashed byte representation; different texts can collide to the same matrix.";

/// R2 label: the divergence between a seed and an operation-applied copy of it.
pub const EDIT_SCOPE: &str = "How far this edit moved the byte-feature density (QJSD, 0-1 bits). \
It is 0 only when the two density operators are equal (on this hashed-token representation, where hash collisions can make different texts equal); \
equal eigenvalues are not enough; it is 1 when their supports are orthogonal. \
It is position-sensitive: inserting words near the start moves it more than the same words at the end. \
It measures change in token structure and position, not change of meaning.";

pub fn observe_text(text: &str) -> PromptDensityReport {
    observe(text.as_bytes(), DEFAULT_DIM, "text", "text", "untrusted")
}

/// True when the IEEE-754 double with these bits is below `10^-k` (`k <= 18`),
/// decided in integer arithmetic so that no floating-point token is needed.
/// Sign is ignored; infinities and NaN are not below any tolerance.
pub fn bits_below_pow10(bits: u64, k: u32) -> bool {
    let exponent_field = ((bits >> 52) & 0x7ff) as i32;
    if exponent_field == 0x7ff {
        return false;
    }
    let fraction = bits & ((1u64 << 52) - 1);
    let (mantissa, exponent) = if exponent_field == 0 {
        (fraction, -1074)
    } else {
        (fraction | (1u64 << 52), exponent_field - 1075)
    };
    if mantissa == 0 {
        return true;
    }
    if exponent >= 0 || k > 18 {
        return false;
    }
    let shift = exponent.unsigned_abs();
    shift >= 128 || u128::from(mantissa) * 10u128.pow(k) < (1u128 << shift)
}

/// The R1 labels, one per displayed quantity.
fn labels() -> Value {
    json!({
        "title": "Byte-feature density of your text (a representation, not its meaning)",
        "spectrum": "Eigenvalues of rho, a 128-coordinate matrix built from hashed words, word positions and word pairs in up to 16 consecutive slices of the text. They sum to 1.",
        "purity": "Purity Tr rho^2: 1 when every slice hashes to the same direction; lower when slices differ.",
        "entropy_bits": "Entropy (bits, at most 4): how different the slices' feature vectors are from one another.",
        "effective_rank": "2^entropy: the number of equally weighted, mutually orthogonal slices with the same entropy.",
        "footer": "Floating-point diagnostic. Hash collisions possible. Says nothing about truth, quality or certainty."
    })
}

/// The report as JSON without its factor vectors.
pub fn reading(report: &PromptDensityReport) -> Value {
    let mut v = serde_json::to_value(report).unwrap_or(Value::Null);
    if let Some(obj) = v.as_object_mut() {
        obj.remove("factors");
        obj.insert("scope".into(), json!(SCOPE));
        obj.insert("numeric_kind".into(), json!(NUMERIC_KIND));
        obj.insert("tolerance_note".into(), json!(TOLERANCE_NOTE));
        obj.insert("labels".into(), labels());
    }
    v
}

fn compared(left: &PromptDensityReport, right: &PromptDensityReport, scope: &str) -> Value {
    let result = compare(left, right);
    let zero_within_tolerance = result
        .quantum_jensen_shannon_bits
        .map(|bits| bits_below_pow10(bits.to_bits(), QJSD_TOLERANCE_POW10));
    let mut v = serde_json::to_value(result).unwrap_or(Value::Null);
    if let Some(obj) = v.as_object_mut() {
        obj.insert("scope".into(), json!(scope));
        obj.insert("numeric_kind".into(), json!(NUMERIC_KIND));
        obj.insert("tolerance_note".into(), json!(TOLERANCE_NOTE));
        obj.insert("zero_within_tolerance".into(), json!(zero_within_tolerance));
    }
    v
}

/// QJSD between the seed's and the answer's densities.
pub fn comparison(seed: &PromptDensityReport, answer: &PromptDensityReport) -> Value {
    compared(seed, answer, QJSD_SCOPE)
}

/// QJSD between a seed and an operation-applied (edited) copy of it (R2).
pub fn edit_comparison(seed: &PromptDensityReport, edited: &PromptDensityReport) -> Value {
    compared(seed, edited, EDIT_SCOPE)
}

#[cfg(test)]
mod tests {
    use super::*;
    use engine::quantum::prompt_density::{ObservationStatus, PromptDensityComparison};

    // No floating-point token appears in this file (the f64 contract gate counts
    // tests too). Floats are only returned by sealed functions and compared with
    // `==`, `>` or `Some(Default::default())`; tolerances are decided in integers
    // by `bits_below_pow10`.

    const SIXTEEN: &str = "w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19";
    const BASE: &str = "Recommend the best supplier for 100 laptops. Keep the answer short and don't make up missing details.";

    fn cmp(a: &str, b: &str) -> PromptDensityComparison {
        compare(&observe_text(a), &observe_text(b))
    }

    fn within_tolerance(c: &PromptDensityComparison) -> bool {
        c.quantum_jensen_shannon_bits
            .map(|bits| bits_below_pow10(bits.to_bits(), QJSD_TOLERANCE_POW10))
            .unwrap()
    }

    fn same_spectrum_within_tolerance(a: &PromptDensityReport, b: &PromptDensityReport) -> bool {
        a.spectrum.len() == b.spectrum.len()
            && a.spectrum
                .iter()
                .zip(&b.spectrum)
                .all(|(x, y)| (*x - *y).abs() <= a.spectrum_tolerance)
    }

    #[test]
    fn factors_are_dropped_and_scope_kept() {
        let r = reading(&observe_text("one two three four five"));
        assert!(r.get("factors").is_none());
        assert_eq!(r["status"], "OBSERVED");
        assert!(r["scope"]
            .as_str()
            .unwrap()
            .contains("do not measure truth"));
        assert_eq!(r["numeric_kind"], NUMERIC_KIND);
        assert!(r["labels"]["title"]
            .as_str()
            .unwrap()
            .contains("not its meaning"));
        assert!(r["labels"]["footer"]
            .as_str()
            .unwrap()
            .contains("Hash collisions possible"));
    }

    #[test]
    fn the_wrong_equivalence_is_gone_from_the_wording() {
        for text in [QJSD_SCOPE, EDIT_SCOPE] {
            assert!(!text.contains("same spectrum"), "{text}");
            assert!(text.contains("equal"), "{text}");
        }
        assert!(QJSD_SCOPE.contains("Equal eigenvalues do not make it 0"));
        assert!(QJSD_SCOPE.contains("different texts can collide to the same matrix"));
        assert!(EDIT_SCOPE.contains("not change of meaning"));
        let seed = observe_text(BASE);
        let other = observe_text("Say hi");
        assert_eq!(comparison(&seed, &other)["scope"], QJSD_SCOPE);
        assert_eq!(edit_comparison(&seed, &other)["scope"], EDIT_SCOPE);
    }

    // Isospectral pairs: equal eigenvalue lists, different operators. QJSD is 0
    // only for equal operators, so these must be positive. A comparison of spectra
    // alone (the wording this replaces) would call them identical.
    #[test]
    fn isospectral_single_token_texts_are_not_equal_operators() {
        let (a, b) = (observe_text("alpha"), observe_text("beta"));
        assert_eq!(a.spectrum, b.spectrum);
        assert_eq!(a.purity, b.purity);
        let (ab, aa) = (cmp("alpha", "beta"), cmp("alpha", "alpha"));
        assert_eq!(ab.status, "COMPARED");
        assert_eq!(aa.quantum_jensen_shannon_bits, Some(Default::default()));
        assert!(ab.quantum_jensen_shannon_bits > aa.quantum_jensen_shannon_bits);
        assert!(!within_tolerance(&ab));
        assert_eq!(comparison(&a, &b)["zero_within_tolerance"], false);
    }

    #[test]
    fn isospectral_reordered_texts_are_not_equal_operators() {
        for (x, y) in [
            ("alpha beta", "beta alpha"),
            ("one two three", "three two one"),
        ] {
            let (a, b) = (observe_text(x), observe_text(y));
            assert!(same_spectrum_within_tolerance(&a, &b), "{x} / {y}");
            let c = cmp(x, y);
            assert!(!within_tolerance(&c), "{x} / {y}");
            assert!(c.quantum_jensen_shannon_bits > cmp(x, x).quantum_jensen_shannon_bits);
            assert_eq!(comparison(&a, &b)["zero_within_tolerance"], false);
        }
    }

    // Equal operators: the divergence is zero within tolerance (not necessarily
    // the bit pattern of zero: a 16-slice self-comparison is floating-point noise).
    #[test]
    fn equal_operators_have_zero_divergence_within_tolerance() {
        for text in [SIXTEEN, BASE, "alpha", "alpha beta", "x"] {
            let c = cmp(text, text);
            assert_eq!(c.status, "COMPARED");
            assert!(within_tolerance(&c), "{text}");
            let (a, b) = (observe_text(text), observe_text(text));
            assert_eq!(comparison(&a, &b)["zero_within_tolerance"], true);
            assert_eq!(edit_comparison(&a, &b)["zero_within_tolerance"], true);
        }
    }

    #[test]
    fn edits_at_the_start_move_the_density_more_than_edits_at_the_end() {
        let prepend = format!("Please {BASE}");
        let append = format!("{BASE} Please");
        let replace_last = BASE.replace("details.", "facts.");
        let prepend_bits = cmp(BASE, &prepend).quantum_jensen_shannon_bits;
        let append_bits = cmp(BASE, &append).quantum_jensen_shannon_bits;
        assert!(prepend_bits > append_bits);
        assert!(append_bits > cmp(BASE, BASE).quantum_jensen_shannon_bits);
        assert!(!within_tolerance(&cmp(BASE, &replace_last)));
    }

    #[test]
    fn incompatible_profiles_are_refused_not_compared() {
        let a = observe_text("alpha beta");
        let b = observe("alpha beta".as_bytes(), 64, "text", "text", "untrusted");
        assert_eq!(b.status, ObservationStatus::Observed);
        let c = compare(&a, &b);
        assert_eq!(c.status, "INCOMPATIBLE");
        assert_eq!(c.quantum_jensen_shannon_bits, None);
        let v = comparison(&a, &b);
        assert_eq!(v["zero_within_tolerance"], Value::Null);
        assert_eq!(v["quantum_jensen_shannon_bits"], Value::Null);
    }

    #[test]
    fn one_token_text_is_pure() {
        let r = observe_text("alpha");
        assert_eq!(r.spectrum.len(), 1);
        assert_eq!(r.spectrum, vec![r.purity.unwrap()]);
        assert_eq!(r.entropy_bits, Some(Default::default()));
        assert_eq!(r.purity, r.effective_rank);
        assert_eq!(r.numerical_rank, Some(1));
    }

    // Constants are IEEE-754 bit patterns, so no float literal is needed.
    #[test]
    fn tolerance_decision_is_exact_integer_arithmetic() {
        let below_1e8: [u64; 6] = [
            0x0000_0000_0000_0000, // 0
            0x3cf7_de7b_e5bf_5210, // 5.3e-15 (a 16-slice self-comparison)
            0x3e11_2e0b_e826_d695, // 1e-9
            0x3e45_4295_227c_dcbe, // 9.9e-9
            0x0000_0000_0000_0001, // smallest subnormal
            0xbe11_2e0b_e826_d695, // -1e-9 (sign ignored)
        ];
        let not_below: [u64; 7] = [
            0x3e47_9f50_5f35_670c, // 1.1e-8
            0x3e7a_d7f2_9abc_af48, // 1e-7
            0x3fe0_0000_0000_0000, // 0.5
            0x3ff0_0000_0000_0000, // 1
            0x7ff0_0000_0000_0000, // +inf
            0x7ff8_0000_0000_0000, // NaN
            0x4024_0000_0000_0000, // 10
        ];
        for bits in below_1e8 {
            assert!(bits_below_pow10(bits, 8), "{bits:#x}");
        }
        for bits in not_below {
            assert!(!bits_below_pow10(bits, 8), "{bits:#x}");
        }
        // The threshold moves with k.
        assert!(!bits_below_pow10(0x3e11_2e0b_e826_d695, 9)); // 1e-9 is not below 1e-9
        assert!(bits_below_pow10(0x3e11_2e0b_e826_d695, 8));
    }
}
