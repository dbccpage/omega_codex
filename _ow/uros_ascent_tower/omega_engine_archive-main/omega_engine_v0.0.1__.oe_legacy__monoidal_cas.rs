

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct AddressRange {
    pub start: usize,
    pub end: usize,
}

#[derive(Debug, Clone, PartialEq)]
pub struct MemorySection {
    pub address: AddressRange,
    pub value: u64,
    pub event_index: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CasVerdict {
    Success,
    BoundaryMismatch,
    AbaTear,
}

#[derive(Debug, Clone)]
pub struct ThreadSection {
    pub thread_id: usize,
    pub working_set: AddressRange,
    pub local_view: Vec<MemorySection>,
}

#[derive(Debug, Clone)]
pub struct TensorProductVerdict {
    pub is_disjoint: bool,
    pub h1_obstruction: f64,
    pub lock_free: bool,
}

pub fn cas_unit_morphism(
    current: &MemorySection,
    expected: &MemorySection,
    new_value: u64,
) -> (CasVerdict, Option<MemorySection>) {
    match (
        current.value == expected.value,
        current.event_index == expected.event_index,
    ) {
        (true, true) => {
            let updated = MemorySection {
                address: current.address.clone(),
                value: new_value,
                event_index: current.event_index + 1,
            };
            (CasVerdict::Success, Some(updated))
        }
        (true, false) => {
            (CasVerdict::AbaTear, None)
        }
        (false, _) => {
            (CasVerdict::BoundaryMismatch, None)
        }
    }
}

pub fn address_ranges_disjoint(a: &AddressRange, b: &AddressRange) -> bool {
    a.end <= b.start || b.end <= a.start
}

pub fn compute_tensor_product(
    thread_a: &ThreadSection,
    thread_b: &ThreadSection,
) -> TensorProductVerdict {
    let disjoint = address_ranges_disjoint(&thread_a.working_set, &thread_b.working_set);

    let h1 = match disjoint {
        true => 0.0,
        false => {
            let conflicts: f64 = thread_a
                .local_view
                .iter()
                .flat_map(|sa| {
                    thread_b
                        .local_view
                        .iter()
                        .filter(move |sb| sa.address == sb.address)
                        .map(move |sb| match sa.value == sb.value {
                            true => 0.0,
                            false => 1.0,
                        })
                })
                .fold(0.0_f64, |acc, x| acc + x);
            conflicts
        }
    };

    TensorProductVerdict {
        is_disjoint: disjoint,
        h1_obstruction: h1,
        lock_free: disjoint,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn addr(start: usize, end: usize) -> AddressRange {
        AddressRange { start, end }
    }

    fn section(start: usize, end: usize, val: u64, idx: u64) -> MemorySection {
        MemorySection {
            address: addr(start, end),
            value: val,
            event_index: idx,
        }
    }

    #[test]
    fn test_cas_success_when_boundary_matches() {
        let current = section(0, 8, 42, 5);
        let expected = section(0, 8, 42, 5);
        let (verdict, updated) = cas_unit_morphism(&current, &expected, 99);
        assert_eq!(verdict, CasVerdict::Success);
        let updated = updated.unwrap();
        assert_eq!(updated.value, 99);
        assert_eq!(
            updated.event_index, 6,
            "Event index must monotonically advance"
        );
    }

    #[test]
    fn test_cas_fails_on_value_mismatch() {
        let current = section(0, 8, 42, 5);
        let expected = section(0, 8, 100, 5);
        let (verdict, _) = cas_unit_morphism(&current, &expected, 99);
        assert_eq!(verdict, CasVerdict::BoundaryMismatch);
    }

    #[test]
    fn test_cas_detects_aba_tear() {
        let current = section(0, 8, 42, 7); // Same value, different history
        let expected = section(0, 8, 42, 5); // Thread's stale snapshot
        let (verdict, _) = cas_unit_morphism(&current, &expected, 99);
        assert_eq!(
            verdict,
            CasVerdict::AbaTear,
            "ABA tear: same value but divergent causal index → H¹ ≠ 0"
        );
    }

    #[test]
    fn test_tensor_product_disjoint() {
        let t_a = ThreadSection {
            thread_id: 0,
            working_set: addr(0, 100),
            local_view: vec![section(0, 100, 1, 0)],
        };
        let t_b = ThreadSection {
            thread_id: 1,
            working_set: addr(100, 200),
            local_view: vec![section(100, 200, 2, 0)],
        };
        let verdict = compute_tensor_product(&t_a, &t_b);
        assert!(verdict.is_disjoint, "Non-overlapping ranges are disjoint");
        assert!(verdict.lock_free, "Disjoint sub-sheaves execute lock-free");
        assert_eq!(
            verdict.h1_obstruction, 0.0,
            "No H¹ tear for disjoint sections"
        );
    }

    #[test]
    fn test_tensor_product_overlapping_conflict() {
        let t_a = ThreadSection {
            thread_id: 0,
            working_set: addr(0, 100),
            local_view: vec![section(50, 100, 1, 0)],
        };
        let t_b = ThreadSection {
            thread_id: 1,
            working_set: addr(50, 200),
            local_view: vec![section(50, 100, 2, 0)],
        };
        let verdict = compute_tensor_product(&t_a, &t_b);
        assert!(!verdict.is_disjoint, "Overlapping ranges are not disjoint");
        assert!(
            !verdict.lock_free,
            "Overlapping sections require coordination"
        );
        assert!(
            verdict.h1_obstruction > 0.0,
            "Conflicting sections → H¹ > 0"
        );
    }
}
