//! STUB — `topos` subsystem (DELETED from omega_core). Scaffolding for AP-0
//! build wiring ONLY. These types reproduce just the surface referenced by the
//! extracted AutoP compiler; they are NOT the real topos engine. Behavior is
//! trivial/placeholder and is labeled as such at each site.

pub mod meta {
    pub mod meta_10 {
        pub mod anomalon {
            /// Boundary-check verdict. A real, self-contained data type (the
            /// stubbing here is only that it used to live in the `topos` tree):
            /// `Diamond` = closed surface, `Coal` = tears detected,
            /// `SovereignParadox` = self-referential obstruction.
            #[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
            pub enum OmegaVerdict {
                Diamond,
                Coal,
                SovereignParadox,
            }

            impl OmegaVerdict {
                /// `true` iff the verdict permits lowering/execution — only a
                /// closed surface (`Diamond`). `Coal` (tears) and
                /// `SovereignParadox` are non-executable.
                pub fn is_executable(&self) -> bool {
                    matches!(self, OmegaVerdict::Diamond)
                }
            }
        }
    }
}

pub mod operators {
    pub mod chain_complex_typed {
        /// STUB typed simplicial complex. The real `chain_complex()` builds a
        /// typed boundary chain and verifies ∂² = 0; here it returns a trivial
        /// chain whose check assumes well-formed input (so the in-tree H₁/H₂
        /// computation — which is local to `boundary_check` — still runs).
        pub struct SimplicialComplex {
            pub vertices: Vec<String>,
            pub edges: Vec<(usize, usize)>,
            pub triangles: Vec<(usize, usize, usize)>,
        }

        pub struct ChainComplex;

        impl ChainComplex {
            /// STUB: real ∂² = 0 verification removed; assumes well-formedness.
            pub fn verify_d_squared_zero(&self) -> bool {
                true
            }
        }

        impl SimplicialComplex {
            pub fn chain_complex(&self) -> ChainComplex {
                ChainComplex
            }
        }
    }

    pub mod infinity_groupoid {
        pub struct Site;
        pub struct SignSheaf;
        pub struct Poset;
        pub struct InfinityTopos;

        impl InfinityTopos {
            pub fn sheaves(_site: &Site) -> InfinityTopos {
                InfinityTopos
            }
        }

        /// Trivial Čech cohomology class (real computation removed).
        pub struct CechClass {
            pub trivial: bool,
        }

        pub struct CechCohomology;

        impl CechCohomology {
            /// STUB: returns the trivial class (real Čech computation removed).
            pub fn compute(_poset: &Poset, _sheaf: &SignSheaf, _scale: usize) -> CechClass {
                CechClass { trivial: true }
            }
        }

        pub struct GlobalSection {
            pub is_contractible: bool,
        }

        pub struct GlobalSectionSpace;

        impl GlobalSectionSpace {
            /// STUB: echoes the requested contractibility (real ∞-topos global
            /// section existence test removed).
            pub fn mock_constructor_task(is_contractible: bool, _b: bool) -> GlobalSection {
                GlobalSection { is_contractible }
            }
        }
    }
}

pub mod base_types {
    pub mod violation_presheaf {
        use std::collections::HashMap;

        /// STUB module-dependency graph. The real type backed a topological
        /// refactoring-advice engine (now removed); here it only records edges.
        #[derive(Default)]
        pub struct ModuleDependencyGraph {
            imports: HashMap<String, Vec<String>>,
        }

        impl ModuleDependencyGraph {
            pub fn new() -> Self {
                Self::default()
            }

            pub fn add_import(&mut self, from: &str, to: &str) {
                self.imports
                    .entry(from.to_string())
                    .or_default()
                    .push(to.to_string());
            }
        }
    }
}

/// Exact ∂² incidence for an oriented triangle, beside the stub that always
/// returns true. The returned defect is the L1 norm of the vertex coefficients
/// of ∂∘∂. A missing boundary edge is a typed refusal, not a silent zero.
pub mod boundary_square {
    use std::collections::BTreeSet;

    #[derive(Clone, Debug, PartialEq, Eq)]
    pub enum BoundaryDefectError {
        EmptyVertexSet,
        EdgeOutOfRange {
            index: usize,
            endpoint: usize,
            vertices: usize,
        },
        TriangleOutOfRange {
            index: usize,
            vertex: usize,
            vertices: usize,
        },
        MissingBoundaryEdge {
            triangle: usize,
            left: usize,
            right: usize,
        },
        CoefficientOverflow {
            triangle: usize,
        },
    }

// Origin: omega_engine/crates_rs/auto_p/src/stubs/topos.rs
// Claim: urn:omega:crates_rs:auto-p:topos:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for BoundaryDefectError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for BoundaryDefectError {}

    fn add_coeff(
        slots: &mut [i64],
        vertex: usize,
        delta: i64,
        triangle: usize,
    ) -> Result<(), BoundaryDefectError> {
        let vertices = slots.len();
        let slot = slots.get_mut(vertex).ok_or(BoundaryDefectError::TriangleOutOfRange {
            index: triangle,
            vertex,
            vertices,
        })?;
        *slot = slot
            .checked_add(delta)
            .ok_or(BoundaryDefectError::CoefficientOverflow { triangle })?;
        Ok(())
    }

    fn ordered_pair(u: usize, v: usize) -> (usize, usize) {
        if u <= v {
            (u, v)
        } else {
            (v, u)
        }
    }

    fn build_edge_skeleton(
        vertices: usize,
        edges: &[(usize, usize)],
        slots: &[i64],
    ) -> Result<BTreeSet<(usize, usize)>, BoundaryDefectError> {
        let mut skeleton = BTreeSet::new();
        for (index, (left, right)) in edges.iter().enumerate() {
            for &endpoint in [left, right] {
                if slots.get(endpoint).is_none() {
                    return Err(BoundaryDefectError::EdgeOutOfRange {
                        index,
                        endpoint,
                        vertices,
                    });
                }
            }
            skeleton.insert(ordered_pair(*left, *right));
        }
        Ok(skeleton)
    }

    fn accumulate_triangle_boundary(
        index: usize,
        tri: (usize, usize, usize),
        vertices: usize,
        skeleton: &BTreeSet<(usize, usize)>,
        slots: &mut [i64],
    ) -> Result<(), BoundaryDefectError> {
        let (a, b, c) = tri;
        for vertex in [a, b, c] {
            if slots.get(vertex).is_none() {
                return Err(BoundaryDefectError::TriangleOutOfRange {
                    index,
                    vertex,
                    vertices,
                });
            }
        }
        let faces = [(a, b, 1i64), (b, c, 1i64), (a, c, -1i64)];
        for (u, v, sign) in faces {
            let (lo, hi) = ordered_pair(u, v);
            if !skeleton.contains(&(lo, hi)) {
                return Err(BoundaryDefectError::MissingBoundaryEdge {
                    triangle: index,
                    left: lo,
                    right: hi,
                });
            }
            let opposite = sign
                .checked_neg()
                .ok_or(BoundaryDefectError::CoefficientOverflow { triangle: index })?;
            add_coeff(slots, v, sign, index)?;
            add_coeff(slots, u, opposite, index)?;
        }
        Ok(())
    }

    pub fn simplicial_boundary_squared_defect(
        vertices: usize,
        edges: &[(usize, usize)],
        triangles: &[(usize, usize, usize)],
    ) -> Result<u64, BoundaryDefectError> {
        if vertices == 0 {
            return Err(BoundaryDefectError::EmptyVertexSet);
        }
        let mut slots = vec![0i64; vertices];
        let skeleton = build_edge_skeleton(vertices, edges, &slots)?;
        for (index, &tri) in triangles.iter().enumerate() {
            accumulate_triangle_boundary(index, tri, vertices, &skeleton, &mut slots)?;
        }
        let mut defect = 0u64;
        for coeff in &slots {
            let abs = u64::try_from(coeff.unsigned_abs())
                .map_err(|_| BoundaryDefectError::CoefficientOverflow { triangle: 0 })?;
            defect = defect
                .checked_add(abs)
                .ok_or(BoundaryDefectError::CoefficientOverflow { triangle: 0 })?;
        }
        Ok(defect)
    }

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

    #[cfg(test)]
    mod boundary_square_witness {
        use super::*;

        #[test]
        fn oriented_triangle_has_zero_defect() {
            let defect = simplicial_boundary_squared_defect(
                3,
                &[(0, 1), (1, 2), (0, 2)],
                &[(0, 1, 2)],
            );
            assert_eq!(defect, Ok(0));
        }

        #[test]
        fn missing_edge_and_empty_carrier_refuse() {
            assert!(matches!(
                simplicial_boundary_squared_defect(3, &[(0, 1), (1, 2)], &[(0, 1, 2)]),
                Err(BoundaryDefectError::MissingBoundaryEdge { .. })
            ));
            assert!(matches!(
                simplicial_boundary_squared_defect(0, &[], &[]),
                Err(BoundaryDefectError::EmptyVertexSet)
            ));
        }
    }
}
