// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l112__monoidal_cas.rs bytes=11116 sha256=0c7af47a6f88059c9b0e6ec92cc0de00c51f8ecc5ec4341b25053452e2c0fc01
//! --- yaml
//! title: monoidal_cas
//! file_name: monoidal_cas.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l112/monoidal_cas.rs
//! lambda: L112
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Topos-Theoretic Concurrency
//! substrate: Rust
//! version: 1
//! ---
//!
//! # Bounty 525 — Lock-Free CAS as Monoidal Unit on Sub-Sheaves
//!
//! **Theorem:**
//! Lock-free concurrent data structures are tensor products of
//! non-intersecting sub-sheaves. Compare-And-Swap (CAS) is the unit
//! morphism of a symmetric monoidal structure on shared-memory sections.
//!
//! **Topological Model:**
//! Let $\mathcal{M}$ be the shared memory manifold. Define the memory sheaf:
//!
//!   $\mathcal{F}: \mathbf{Open}(\mathcal{M})^{op} \to \mathbf{Set}$
//!   $\mathcal{F}(U) = \{ \text{memory states at addresses in } U \}$
//!
//! Two concurrent threads operating on disjoint sub-sheaves $\mathcal{F}|_{U}$
//! and $\mathcal{F}|_{V}$ (where $U \cap V = \emptyset$) execute without
//! interference: their combined operation is the tensor product
//! $\mathcal{F}|_U \otimes \mathcal{F}|_V$.
//!
//! CAS acts as the unit morphism $\eta: I \to \mathcal{F}(U)$ that verifies:
//! 1. The current section matches the expected section (boundary check).
//! 2. The new section can be installed atomically (gluing).
//!
//! ## The ABA Obstruction
//! The ABA problem is an $H^1$ tear: the system conflates **value identity**
//! with **structural identity**. Two sections with the same value but
//! different causal histories belong to disjoint chronological sub-sheaves.
//! The fix: index sections by the event partial order, not just by value.
//!
//! ## Tower Bridges
//! ```text
//! down → L028 (Cohomology: H¹ tear detection)
//! down → L060 (Category Theory: monoidal categories)
//! peer → Bounty 521 (CAP: impossibility under partition)
//! peer → Bounty 528 (Linearizability: natural transformation)
//!  up  → Bounty 537 (Wait-Free Architecture: depends on CAS universality)
//! ```

// ============================================================================
// Core Types: The Memory Sheaf
// ============================================================================

/// An address range in the shared memory manifold.
/// Categorically: an open set in Open(M).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct AddressRange {
    pub start: usize,
    pub end: usize,
}

/// A memory section: the state at a particular address range.
/// Indexed by both value AND causal event index to prevent ABA tears.
#[derive(Debug, Clone, PartialEq)]
pub struct MemorySection {
    pub address: AddressRange,
    pub value: u64,
    /// Monotonic event counter: the causal index in the presheaf.
    /// This is what prevents ABA tears. Two sections with the same
    /// value but different event_index belong to disjoint sub-sheaves.
    pub event_index: u64,
}

/// The result of a CAS operation: the unit morphism verdict.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CasVerdict {
    /// CAS succeeded: the section was atomically updated.
    /// The morphism η: I → F(U) composed successfully.
    Success,
    /// CAS failed: the current section does not match expected.
    /// The boundary check failed — the morphism is rejected.
    BoundaryMismatch,
    /// CAS failed due to ABA: value matches but event_index diverges.
    /// This is an H¹ tear in the chronological sub-sheaf.
    AbaTear,
}

/// A thread's local view: a section of the memory sheaf restricted
/// to the thread's working set.
#[derive(Debug, Clone)]
pub struct ThreadSection {
    pub thread_id: usize,
    pub working_set: AddressRange,
    pub local_view: Vec<MemorySection>,
}

/// Verdict on whether two thread sections form a valid tensor product.
#[derive(Debug, Clone)]
pub struct TensorProductVerdict {
    /// Are the address ranges disjoint? (U ∩ V = ∅)
    pub is_disjoint: bool,
    /// H¹ obstruction: non-zero iff the sections overlap and disagree.
    pub h1_obstruction: f64,
    /// Can the threads execute concurrently without coordination?
    pub lock_free: bool,
}

// ============================================================================
// CAS: The Unit Morphism
// ============================================================================

/// Compare-And-Swap as the unit morphism of the monoidal structure.
///
/// **Theorem:** CAS is the categorical unit morphism η: I → F(U) where:
/// - I is the monoidal unit (the "do nothing" operation)
/// - η checks that the current global section matches the thread's
///   local section on the boundary, then atomically installs the update.
///
/// The ABA-safe version compares BOTH value AND event_index.
pub fn cas_unit_morphism(
    current: &MemorySection,
    expected: &MemorySection,
    new_value: u64,
) -> (CasVerdict, Option<MemorySection>) {
    // Check structural identity (value + event_index), not just value
    match (
        current.value == expected.value,
        current.event_index == expected.event_index,
    ) {
        (true, true) => {
            // Boundary check passed: install the new section atomically
            let updated = MemorySection {
                address: current.address.clone(),
                value: new_value,
                event_index: current.event_index + 1,
            };
            (CasVerdict::Success, Some(updated))
        }
        (true, false) => {
            // ABA tear: value matches but causal history diverges
            (CasVerdict::AbaTear, None)
        }
        (false, _) => {
            // Simple mismatch: another thread modified the section
            (CasVerdict::BoundaryMismatch, None)
        }
    }
}

// ============================================================================
// Tensor Product: Disjoint Sub-Sheaves
// ============================================================================

/// Checks if two address ranges are disjoint (U ∩ V = ∅).
pub fn address_ranges_disjoint(a: &AddressRange, b: &AddressRange) -> bool {
    a.end <= b.start || b.end <= a.start
}

/// Computes the tensor product verdict for two thread sections.
///
/// **Theorem:** Two concurrent operations on disjoint sub-sheaves
/// form a valid tensor product F|_U ⊗ F|_V. Their combined effect
/// is independent of execution order (commutativity of the tensor).
///
/// If the sections overlap (U ∩ V ≠ ∅), coordination is required
/// and the tensor product may have an H¹ obstruction.
pub fn compute_tensor_product(
    thread_a: &ThreadSection,
    thread_b: &ThreadSection,
) -> TensorProductVerdict {
    let disjoint = address_ranges_disjoint(&thread_a.working_set, &thread_b.working_set);

    let h1 = match disjoint {
        true => 0.0,
        false => {
            // Overlapping sections: check for disagreement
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

// ============================================================================
// Tests
// ============================================================================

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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l112__monoidal_cas.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__monoidal_cas.rs bytes=5738 sha256=83a5d2032d241ed0a6725c7542a56949c3da97148af8ca8df9b0b542e3590cac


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
// --- end source: omega_engine_v0.0.1__.oe_legacy__monoidal_cas.rs
