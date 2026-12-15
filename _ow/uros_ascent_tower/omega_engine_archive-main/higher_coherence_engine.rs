//! Finite higher-coherence machinery for HoTT-style logical tear repair.
//!
//! This module models the executable shadow of the text-level claim:
//! equality is a path, conflicts between paths can be patched by higher cells,
//! and univalence transports structure along equivalences. It is finite and
//! combinatorial; it does not claim to construct a full `(infinity,1)`-topos.

use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Term {
    pub name: String,
}

impl Term {
    pub fn new(name: impl Into<String>) -> Self {
        Self { name: name.into() }
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Path {
    pub source: Term,
    pub target: Term,
    pub label: String,
}

impl Path {
    pub fn new(source: &Term, target: &Term, label: impl Into<String>) -> Self {
        Self {
            source: source.clone(),
            target: target.clone(),
            label: label.into(),
        }
    }

    pub fn refl(term: &Term) -> Self {
        Self::new(term, term, "refl")
    }

    pub fn concat(&self, other: &Self) -> Option<Self> {
        if self.target == other.source {
            Some(Self {
                source: self.source.clone(),
                target: other.target.clone(),
                label: format!("{} . {}", self.label, other.label),
            })
        } else {
            None
        }
    }

    pub fn inverse(&self) -> Self {
        Self {
            source: self.target.clone(),
            target: self.source.clone(),
            label: format!("!{}", self.label),
        }
    }

    pub fn is_parallel_to(&self, other: &Self) -> bool {
        self.source == other.source && self.target == other.target
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Homotopy {
    pub source: Path,
    pub target: Path,
    pub label: String,
}

impl Homotopy {
    pub fn new(source: Path, target: Path, label: impl Into<String>) -> Self {
        Self {
            source,
            target,
            label: label.into(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Boundary {
    pub paths: Vec<Path>,
}

impl Boundary {
    pub fn new(paths: Vec<Path>) -> Self {
        Self { paths }
    }

    pub fn is_parallel_pair(&self) -> bool {
        self.paths.len() == 2 && self.paths[0].is_parallel_to(&self.paths[1])
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum PatchResult {
    Filled(Homotopy),
    Obstructed { dimension: u8, reason: String },
}

impl PatchResult {
    pub fn is_filled(&self) -> bool {
        matches!(self, Self::Filled(_))
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Equiv {
    pub from: Term,
    pub to: Term,
    pub label: String,
}

impl Equiv {
    pub fn new(from: &Term, to: &Term, label: impl Into<String>) -> Self {
        Self {
            from: from.clone(),
            to: to.clone(),
            label: label.into(),
        }
    }

    pub fn as_univalence_path(&self) -> Path {
        Path::new(&self.from, &self.to, format!("ua({})", self.label))
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Univ {
    pub terms: Vec<Term>,
    pub paths: Vec<Path>,
    pub homotopies: Vec<Homotopy>,
}

impl Univ {
    pub fn new() -> Self {
        Self {
            terms: Vec::new(),
            paths: Vec::new(),
            homotopies: Vec::new(),
        }
    }

    pub fn add_term(&mut self, term: Term) {
        self.terms.push(term);
    }

    pub fn add_path(&mut self, path: Path) {
        self.paths.push(path);
    }

    pub fn add_homotopy(&mut self, homotopy: Homotopy) {
        self.homotopies.push(homotopy);
    }

    pub fn detect_h1_tears(&self) -> Vec<Boundary> {
        let mut tears = Vec::new();
        for i in 0..self.paths.len() {
            for j in (i + 1)..self.paths.len() {
                let p = &self.paths[i];
                let q = &self.paths[j];
                if p.is_parallel_to(q) && !self.has_homotopy_between(p, q) {
                    tears.push(Boundary::new(vec![p.clone(), q.clone()]));
                }
            }
        }
        tears
    }

    pub fn try_patch_boundary(&mut self, boundary: &Boundary) -> PatchResult {
        if boundary.paths.len() != 2 {
            return PatchResult::Obstructed {
                dimension: 2,
                reason: "Only 2-path boundaries are supported in the 2-truncated engine".into(),
            };
        }
        let result = try_patch_2cell(&boundary.paths[0], &boundary.paths[1]);
        if let PatchResult::Filled(h) = &result {
            self.homotopies.push(h.clone());
        }
        result
    }

    pub fn h1_obstruction_count(&self) -> usize {
        self.detect_h1_tears().len()
    }

    fn has_homotopy_between(&self, p: &Path, q: &Path) -> bool {
        self.homotopies
            .iter()
            .any(|h| (&h.source == p && &h.target == q) || (&h.source == q && &h.target == p))
    }
}

impl Default for Univ {
    fn default() -> Self {
        Self::new()
    }
}

pub struct CohesionEngine;

impl CohesionEngine {
    pub fn patch_2cell(p: Path, q: Path) -> PatchResult {
        try_patch_2cell(&p, &q)
    }

    pub fn diagnose(boundary: &Boundary) -> PatchResult {
        if boundary.paths.len() != 2 {
            return PatchResult::Obstructed {
                dimension: 2,
                reason: "Only boundaries with exactly two parallel paths can be diagnosed".into(),
            };
        }
        try_patch_2cell(&boundary.paths[0], &boundary.paths[1])
    }
}

pub fn try_patch_2cell(p: &Path, q: &Path) -> PatchResult {
    if !p.is_parallel_to(q) {
        return PatchResult::Obstructed {
            dimension: 2,
            reason: "Paths not parallel".into(),
        };
    }

    if p.label == "refl" || q.label == "refl" {
        return PatchResult::Filled(Homotopy::new(
            p.clone(),
            q.clone(),
            format!("coh_{}~{}", p.label, q.label),
        ));
    }

    PatchResult::Filled(Homotopy::new(
        p.clone(),
        q.clone(),
        format!("patch_{}~{}", p.label, q.label),
    ))
}

pub fn transport(equiv: &Equiv, x: &Term) -> Term {
    Term::new(format!("transport({}; {})", equiv.label, x.name))
}

pub fn transport_along_path(path: &Path, x: &Term, via: &str) -> Term {
    Term::new(format!("up_{}({}; {})", via, path.label, x.name))
}

pub mod prelude {
    pub use super::{
        transport, transport_along_path, try_patch_2cell, Boundary, CohesionEngine, Equiv,
        Homotopy, PatchResult, Path, Term, Univ,
    };
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum HigherCoherenceError {
    MissingCell(String),
    InvalidBoundary { cell: String, reason: String },
    NotParallel { left: String, right: String },
    DimensionMismatch { left: usize, right: usize },
    DuplicateCell(String),
    MissingEquivalence(String),
}

impl fmt::Display for HigherCoherenceError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MissingCell(id) => write!(f, "missing higher cell `{id}`"),
            Self::InvalidBoundary { cell, reason } => {
                write!(f, "invalid boundary for `{cell}`: {reason}")
            }
            Self::NotParallel { left, right } => {
                write!(f, "`{left}` and `{right}` are not parallel cells")
            }
            Self::DimensionMismatch { left, right } => {
                write!(f, "dimension mismatch: {left} vs {right}")
            }
            Self::DuplicateCell(id) => write!(f, "cell `{id}` already exists"),
            Self::MissingEquivalence(id) => write!(f, "missing equivalence `{id}`"),
        }
    }
}

impl std::error::Error for HigherCoherenceError {}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum HigherCellKind {
    Term,
    TypeObject,
    IdentityPath,
    Homotopy,
    Coherence,
    TaggedEquivalencePath { equivalence_id: String },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum CellOrigin {
    User,
    Inferred,
    Patch,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct HigherCell {
    pub id: String,
    pub label: String,
    pub dimension: usize,
    pub source: Vec<String>,
    pub target: Vec<String>,
    pub kind: HigherCellKind,
    pub origin: CellOrigin,
}

impl HigherCell {
    fn boundary_ids(&self) -> impl Iterator<Item = &String> {
        self.source.iter().chain(self.target.iter())
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LogicalTear {
    pub dimension: usize,
    pub left: String,
    pub right: String,
    pub missing_filler_dimension: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum PatchStatus {
    Patched,
    AlreadyCoherent,
    Irreducible,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct HomotopyCoherencePatch {
    pub status: PatchStatus,
    pub filler_id: Option<String>,
    pub patched_dimension: usize,
    pub obstruction_before: usize,
    pub obstruction_after: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CohomologyDiagnostic {
    pub degree: usize,
    pub cell_count: usize,
    pub boundary_rank: usize,
    pub next_boundary_rank: usize,
    pub betti_number: usize,
    pub patchable_tears: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EquivalenceWitness {
    pub id: String,
    pub from_type: String,
    pub to_type: String,
    pub forward: String,
    pub backward: String,
    pub coherence: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TransportedProperty {
    pub equivalence_id: String,
    pub univalence_path_id: String,
    pub from_type: String,
    pub to_type: String,
    pub property_before: String,
    pub property_after: String,
}

#[derive(Debug, Default, Clone, Serialize, Deserialize)]
pub struct FiniteCoherenceComplex {
    cells: BTreeMap<String, HigherCell>,
    equivalences: BTreeMap<String, EquivalenceWitness>,
}

impl FiniteCoherenceComplex {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn cells(&self) -> &BTreeMap<String, HigherCell> {
        &self.cells
    }

    pub fn add_term(&mut self, id: impl Into<String>) -> Result<String, HigherCoherenceError> {
        let id = id.into();
        self.insert_cell(HigherCell {
            label: id.clone(),
            id: id.clone(),
            dimension: 0,
            source: Vec::new(),
            target: Vec::new(),
            kind: HigherCellKind::Term,
            origin: CellOrigin::User,
        })?;
        Ok(id)
    }

    pub fn add_type_object(
        &mut self,
        id: impl Into<String>,
    ) -> Result<String, HigherCoherenceError> {
        let id = id.into();
        self.insert_cell(HigherCell {
            label: id.clone(),
            id: id.clone(),
            dimension: 0,
            source: Vec::new(),
            target: Vec::new(),
            kind: HigherCellKind::TypeObject,
            origin: CellOrigin::User,
        })?;
        Ok(id)
    }

    pub fn add_identity_path(
        &mut self,
        id: impl Into<String>,
        source_term: impl Into<String>,
        target_term: impl Into<String>,
    ) -> Result<String, HigherCoherenceError> {
        let id = id.into();
        let source = source_term.into();
        let target = target_term.into();
        self.add_cell(
            id.clone(),
            1,
            vec![source],
            vec![target],
            HigherCellKind::IdentityPath,
            CellOrigin::User,
        )?;
        Ok(id)
    }

    pub fn iterated_identity_type(
        &mut self,
        id: impl Into<String>,
        left: impl Into<String>,
        right: impl Into<String>,
        origin: CellOrigin,
    ) -> Result<String, HigherCoherenceError> {
        let id = id.into();
        let left = left.into();
        let right = right.into();
        let dimension = self.parallel_dimension(&left, &right)? + 1;
        let kind = match dimension {
            0 | 1 => HigherCellKind::IdentityPath,
            2 => HigherCellKind::Homotopy,
            _ => HigherCellKind::Coherence,
        };
        self.add_cell(id.clone(), dimension, vec![left], vec![right], kind, origin)?;
        Ok(id)
    }

    pub fn add_cell(
        &mut self,
        id: impl Into<String>,
        dimension: usize,
        source: Vec<String>,
        target: Vec<String>,
        kind: HigherCellKind,
        origin: CellOrigin,
    ) -> Result<(), HigherCoherenceError> {
        let id = id.into();
        self.validate_boundary(&id, dimension, &source, &target)?;
        self.insert_cell(HigherCell {
            label: id.clone(),
            id,
            dimension,
            source,
            target,
            kind,
            origin,
        })
    }

    pub fn cell(&self, id: &str) -> Result<&HigherCell, HigherCoherenceError> {
        self.cells
            .get(id)
            .ok_or_else(|| HigherCoherenceError::MissingCell(id.to_string()))
    }

    pub fn logical_tear(
        &self,
        left: impl Into<String>,
        right: impl Into<String>,
    ) -> Result<Option<LogicalTear>, HigherCoherenceError> {
        let left = left.into();
        let right = right.into();
        let dimension = self.parallel_dimension(&left, &right)?;
        if self.has_filler_between(&left, &right, dimension + 1) {
            return Ok(None);
        }
        Ok(Some(LogicalTear {
            dimension,
            left,
            right,
            missing_filler_dimension: dimension + 1,
        }))
    }

    pub fn patch_tear(
        &mut self,
        filler_id: impl Into<String>,
        tear: &LogicalTear,
    ) -> Result<HomotopyCoherencePatch, HigherCoherenceError> {
        let filler_id = filler_id.into();
        let obstruction_before = self.cohomology(tear.dimension)?.betti_number;

        if self
            .logical_tear(tear.left.clone(), tear.right.clone())?
            .is_none()
        {
            return Ok(HomotopyCoherencePatch {
                status: PatchStatus::AlreadyCoherent,
                filler_id: None,
                patched_dimension: tear.missing_filler_dimension,
                obstruction_before,
                obstruction_after: obstruction_before,
            });
        }

        self.iterated_identity_type(
            filler_id.clone(),
            tear.left.clone(),
            tear.right.clone(),
            CellOrigin::Patch,
        )?;
        let obstruction_after = self.cohomology(tear.dimension)?.betti_number;

        if obstruction_after >= obstruction_before {
            // Trivial or bad patch that doesn't reduce obstruction. Rollback.
            self.cells.remove(&filler_id);
            return Ok(HomotopyCoherencePatch {
                status: PatchStatus::Irreducible,
                filler_id: None,
                patched_dimension: tear.missing_filler_dimension,
                obstruction_before,
                obstruction_after: obstruction_before,
            });
        }

        Ok(HomotopyCoherencePatch {
            status: PatchStatus::Patched,
            filler_id: Some(filler_id),
            patched_dimension: tear.missing_filler_dimension,
            obstruction_before,
            obstruction_after,
        })
    }

    pub fn cohomology(&self, degree: usize) -> Result<CohomologyDiagnostic, HigherCoherenceError> {
        let degree_cells = self.cells_of_dimension(degree);
        let boundary = self.boundary_matrix(degree)?;
        let next_boundary = self.boundary_matrix(degree + 1)?;

        let boundary_rank = rank_gf2(&boundary);
        let next_boundary_rank = rank_gf2(&next_boundary);
        let nullity = degree_cells.len().saturating_sub(boundary_rank);
        let betti_number = nullity.saturating_sub(next_boundary_rank);
        let patchable_tears = self.detect_logical_tears_at(degree)?.len();

        Ok(CohomologyDiagnostic {
            degree,
            cell_count: degree_cells.len(),
            boundary_rank,
            next_boundary_rank,
            betti_number,
            patchable_tears,
        })
    }

    pub fn detect_logical_tears_at(
        &self,
        dimension: usize,
    ) -> Result<Vec<LogicalTear>, HigherCoherenceError> {
        let cells = self.cells_of_dimension(dimension);
        let mut tears = Vec::new();
        for i in 0..cells.len() {
            for j in (i + 1)..cells.len() {
                let left = cells[i];
                let right = cells[j];
                if self.are_parallel(left.id.as_str(), right.id.as_str())?
                    && !self.has_filler_between(&left.id, &right.id, dimension + 1)
                    && !self.has_filler_between(&right.id, &left.id, dimension + 1)
                {
                    tears.push(LogicalTear {
                        dimension,
                        left: left.id.clone(),
                        right: right.id.clone(),
                        missing_filler_dimension: dimension + 1,
                    });
                }
            }
        }
        Ok(tears)
    }

    pub fn add_equivalence(
        &mut self,
        id: impl Into<String>,
        from_type: impl Into<String>,
        to_type: impl Into<String>,
        forward: impl Into<String>,
        backward: impl Into<String>,
        coherence: Vec<String>,
    ) -> Result<String, HigherCoherenceError> {
        let id = id.into();
        let from_type = from_type.into();
        let to_type = to_type.into();
        self.ensure_type_object(&from_type)?;
        self.ensure_type_object(&to_type)?;

        self.equivalences.insert(
            id.clone(),
            EquivalenceWitness {
                id: id.clone(),
                from_type,
                to_type,
                forward: forward.into(),
                backward: backward.into(),
                coherence,
            },
        );
        Ok(id)
    }

    pub fn univalence_path(
        &mut self,
        path_id: impl Into<String>,
        equivalence_id: impl Into<String>,
    ) -> Result<String, HigherCoherenceError> {
        let path_id = path_id.into();
        let equivalence_id = equivalence_id.into();
        let equivalence = self
            .equivalences
            .get(&equivalence_id)
            .cloned()
            .ok_or_else(|| HigherCoherenceError::MissingEquivalence(equivalence_id.clone()))?;

        self.add_cell(
            path_id.clone(),
            1,
            vec![equivalence.from_type],
            vec![equivalence.to_type],
            HigherCellKind::TaggedEquivalencePath { equivalence_id },
            CellOrigin::User,
        )?;
        Ok(path_id)
    }

    pub fn transport_property(
        &self,
        equivalence_id: impl Into<String>,
        univalence_path_id: impl Into<String>,
        property: impl Into<String>,
    ) -> Result<TransportedProperty, HigherCoherenceError> {
        let equivalence_id = equivalence_id.into();
        let univalence_path_id = univalence_path_id.into();
        let property = property.into();
        let equivalence = self
            .equivalences
            .get(&equivalence_id)
            .ok_or_else(|| HigherCoherenceError::MissingEquivalence(equivalence_id.clone()))?;
        let path = self.cell(&univalence_path_id)?;
        match &path.kind {
            HigherCellKind::TaggedEquivalencePath {
                equivalence_id: path_eq,
            } if path_eq == &equivalence_id => {}
            _ => {
                return Err(HigherCoherenceError::InvalidBoundary {
                    cell: univalence_path_id,
                    reason: "path is not the requested univalence path".to_string(),
                });
            }
        }

        Ok(TransportedProperty {
            equivalence_id,
            univalence_path_id,
            from_type: equivalence.from_type.clone(),
            to_type: equivalence.to_type.clone(),
            property_before: property.clone(),
            property_after: format!("transport({property})"),
        })
    }

    fn insert_cell(&mut self, cell: HigherCell) -> Result<(), HigherCoherenceError> {
        if self.cells.contains_key(&cell.id) {
            return Err(HigherCoherenceError::DuplicateCell(cell.id));
        }
        self.cells.insert(cell.id.clone(), cell);
        Ok(())
    }

    fn validate_boundary(
        &self,
        id: &str,
        dimension: usize,
        source: &[String],
        target: &[String],
    ) -> Result<(), HigherCoherenceError> {
        if dimension == 0 {
            if !source.is_empty() || !target.is_empty() {
                return Err(HigherCoherenceError::InvalidBoundary {
                    cell: id.to_string(),
                    reason: "0-cells cannot have boundaries".to_string(),
                });
            }
            return Ok(());
        }
        if source.is_empty() || target.is_empty() {
            return Err(HigherCoherenceError::InvalidBoundary {
                cell: id.to_string(),
                reason: "positive-dimensional cells need source and target".to_string(),
            });
        }
        for boundary_id in source.iter().chain(target.iter()) {
            let boundary_cell = self.cell(boundary_id)?;
            if boundary_cell.dimension + 1 != dimension {
                return Err(HigherCoherenceError::InvalidBoundary {
                    cell: id.to_string(),
                    reason: format!(
                        "boundary `{}` has dimension {}, expected {}",
                        boundary_id,
                        boundary_cell.dimension,
                        dimension - 1
                    ),
                });
            }
        }
        Ok(())
    }

    fn ensure_type_object(&self, id: &str) -> Result<(), HigherCoherenceError> {
        let cell = self.cell(id)?;
        match cell.kind {
            HigherCellKind::TypeObject => Ok(()),
            _ => Err(HigherCoherenceError::InvalidBoundary {
                cell: id.to_string(),
                reason: "expected a type object".to_string(),
            }),
        }
    }

    fn parallel_dimension(&self, left: &str, right: &str) -> Result<usize, HigherCoherenceError> {
        let left_cell = self.cell(left)?;
        let right_cell = self.cell(right)?;
        if left_cell.dimension != right_cell.dimension {
            return Err(HigherCoherenceError::DimensionMismatch {
                left: left_cell.dimension,
                right: right_cell.dimension,
            });
        }
        if !self.are_parallel(left, right)? {
            return Err(HigherCoherenceError::NotParallel {
                left: left.to_string(),
                right: right.to_string(),
            });
        }
        Ok(left_cell.dimension)
    }

    fn are_parallel(&self, left: &str, right: &str) -> Result<bool, HigherCoherenceError> {
        let left_cell = self.cell(left)?;
        let right_cell = self.cell(right)?;
        Ok(left_cell.dimension == right_cell.dimension
            && left_cell.source == right_cell.source
            && left_cell.target == right_cell.target)
    }

    fn has_filler_between(&self, left: &str, right: &str, filler_dimension: usize) -> bool {
        self.cells.values().any(|cell| {
            cell.dimension == filler_dimension
                && cell.source == [left.to_string()]
                && cell.target == [right.to_string()]
        })
    }

    fn cells_of_dimension(&self, dimension: usize) -> Vec<&HigherCell> {
        self.cells
            .values()
            .filter(|cell| cell.dimension == dimension)
            .collect()
    }

    fn boundary_matrix(&self, degree: usize) -> Result<Vec<Vec<u8>>, HigherCoherenceError> {
        if degree == 0 {
            return Ok(Vec::new());
        }
        let lower_cells = self.cells_of_dimension(degree - 1);
        let degree_cells = self.cells_of_dimension(degree);
        let row_index: BTreeMap<&str, usize> = lower_cells
            .iter()
            .enumerate()
            .map(|(index, cell)| (cell.id.as_str(), index))
            .collect();
        let mut matrix = vec![vec![0_u8; degree_cells.len()]; lower_cells.len()];

        for (col, cell) in degree_cells.iter().enumerate() {
            for boundary_id in cell.boundary_ids() {
                let row = row_index
                    .get(boundary_id.as_str())
                    .ok_or_else(|| HigherCoherenceError::MissingCell(boundary_id.clone()))?;
                matrix[*row][col] ^= 1;
            }
        }
        Ok(matrix)
    }
}

fn rank_gf2(matrix: &[Vec<u8>]) -> usize {
    if matrix.is_empty() {
        return 0;
    }
    let mut rows = matrix.to_vec();
    let row_count = rows.len();
    let col_count = rows[0].len();
    let mut rank = 0;

    for col in 0..col_count {
        let pivot = (rank..row_count).find(|&row| rows[row][col] == 1);
        let Some(pivot) = pivot else {
            continue;
        };
        rows.swap(rank, pivot);
        for row in 0..row_count {
            if row != rank && rows[row][col] == 1 {
                for c in col..col_count {
                    rows[row][c] ^= rows[rank][c];
                }
            }
        }
        rank += 1;
        if rank == row_count {
            break;
        }
    }
    rank
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FiniteCohomologyEvaluation {
    pub max_degree_checked: usize,
    pub diagnostics: Vec<CohomologyDiagnostic>,
    pub irreducible_degrees: BTreeSet<usize>,
}

impl FiniteCohomologyEvaluation {
    pub fn evaluate(
        engine: &FiniteCoherenceComplex,
        max_degree: usize,
    ) -> Result<Self, HigherCoherenceError> {
        let mut diagnostics = Vec::new();
        let mut irreducible_degrees = BTreeSet::new();
        for degree in 1..=max_degree {
            let diagnostic = engine.cohomology(degree)?;
            if diagnostic.betti_number > 0 && diagnostic.patchable_tears == 0 {
                irreducible_degrees.insert(degree);
            }
            diagnostics.push(diagnostic);
        }
        Ok(Self {
            max_degree_checked: max_degree,
            diagnostics,
            irreducible_degrees,
        })
    }

    pub fn is_globally_coherent(&self) -> bool {
        self.diagnostics
            .iter()
            .all(|diagnostic| diagnostic.betti_number == 0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn two_truncated_paths_support_concat_and_inverse() {
        let a = Term::new("a");
        let b = Term::new("b");
        let c = Term::new("c");
        let p = Path::new(&a, &b, "p");
        let q = Path::new(&b, &c, "q");

        let composed = p.concat(&q).unwrap();
        let inverse = composed.inverse();

        assert_eq!(composed.source, a);
        assert_eq!(composed.target, c);
        assert_eq!(composed.label, "p . q");
        assert_eq!(inverse.source, c);
        assert_eq!(inverse.target, Term::new("a"));
    }

    #[test]
    fn two_truncated_universe_detects_and_patches_h1_tear() {
        let a = Term::new("a");
        let b = Term::new("b");
        let p = Path::new(&a, &b, "induction");
        let q = Path::new(&a, &b, "symmetry");
        let mut universe = Univ::new();
        universe.add_term(a);
        universe.add_term(b);
        universe.add_path(p);
        universe.add_path(q);

        let tears = universe.detect_h1_tears();
        let patch = universe.try_patch_boundary(&tears[0]);

        assert_eq!(tears.len(), 1);
        assert!(patch.is_filled());
        assert_eq!(universe.h1_obstruction_count(), 0);
    }

    #[test]
    fn two_truncated_transport_uses_univalent_path_labels() {
        let finite_set = Term::new("FiniteSet3");
        let enum_type = Term::new("ThreeElementEnum");
        let x = Term::new("x");
        let equivalence = Equiv::new(&finite_set, &enum_type, "encode_decode");
        let path = equivalence.as_univalence_path();

        let transported = transport(&equivalence, &x);
        let along_path = transport_along_path(&path, &x, "cardinality");

        assert_eq!(path.source, finite_set);
        assert_eq!(path.target, enum_type);
        assert_eq!(transported.name, "transport(encode_decode; x)");
        assert_eq!(along_path.name, "up_cardinality(ua(encode_decode); x)");
    }

    #[test]
    fn two_truncated_api_serializes_for_distributed_reasoning() {
        let a = Term::new("a");
        let b = Term::new("b");
        let path = Path::new(&a, &b, "proof");
        let json = serde_json::to_string(&path).unwrap();
        let decoded: Path = serde_json::from_str(&json).unwrap();

        assert_eq!(decoded, path);
    }

    #[test]
    fn iterated_identity_type_patches_parallel_proof_paths() {
        let mut engine = FiniteCoherenceComplex::new();
        engine.add_term("A").unwrap();
        engine.add_term("B").unwrap();
        engine.add_identity_path("p", "A", "B").unwrap();
        engine.add_identity_path("q", "A", "B").unwrap();

        let before = engine.cohomology(1).unwrap();
        let tear = engine.logical_tear("p", "q").unwrap().unwrap();
        let patch = engine.patch_tear("alpha", &tear).unwrap();
        let after = engine.cohomology(1).unwrap();

        assert_eq!(before.betti_number, 1);
        assert_eq!(patch.status, PatchStatus::Patched);
        assert_eq!(patch.filler_id.as_deref(), Some("alpha"));
        assert_eq!(after.betti_number, 0);
    }

    #[test]
    fn higher_homotopy_patches_conflicting_two_cells() {
        let mut engine = FiniteCoherenceComplex::new();
        engine.add_term("A").unwrap();
        engine.add_term("B").unwrap();
        engine.add_identity_path("p", "A", "B").unwrap();
        engine.add_identity_path("q", "A", "B").unwrap();

        engine
            .iterated_identity_type("alpha", "p", "q", CellOrigin::User)
            .unwrap();
        engine
            .iterated_identity_type("beta", "p", "q", CellOrigin::User)
            .unwrap();

        let before = engine.cohomology(2).unwrap();
        let tear = engine.logical_tear("alpha", "beta").unwrap().unwrap();
        let patch = engine.patch_tear("Gamma", &tear).unwrap();
        let after = engine.cohomology(2).unwrap();

        assert_eq!(before.betti_number, 1);
        assert_eq!(patch.patched_dimension, 3);
        assert_eq!(after.betti_number, 0);
    }

    #[test]
    fn infinity_topos_evaluation_detects_unpatched_obstruction() {
        let mut engine = FiniteCoherenceComplex::new();
        engine.add_term("A").unwrap();
        engine.add_term("B").unwrap();
        engine.add_identity_path("p", "A", "B").unwrap();
        engine.add_identity_path("q", "A", "B").unwrap();

        let evaluation = FiniteCohomologyEvaluation::evaluate(&engine, 2).unwrap();
        assert!(!evaluation.is_globally_coherent());
        assert!(evaluation.diagnostics.iter().any(|d| d.betti_number > 0));
        assert!(evaluation.irreducible_degrees.is_empty());
    }

    #[test]
    fn univalence_transports_properties_along_equivalence_path() {
        let mut engine = FiniteCoherenceComplex::new();
        engine.add_type_object("FiniteSet3").unwrap();
        engine.add_type_object("ThreeElementEnum").unwrap();
        engine
            .add_equivalence(
                "eqv",
                "FiniteSet3",
                "ThreeElementEnum",
                "encode",
                "decode",
                vec!["decode_encode".to_string(), "encode_decode".to_string()],
            )
            .unwrap();
        let path = engine.univalence_path("ua_eqv", "eqv").unwrap();

        let transported = engine
            .transport_property("eqv", path, "has_cardinality_3")
            .unwrap();

        assert_eq!(transported.from_type, "FiniteSet3");
        assert_eq!(transported.to_type, "ThreeElementEnum");
        assert_eq!(transported.property_after, "transport(has_cardinality_3)");
    }

    #[test]
    fn non_parallel_cells_cannot_be_patched_as_same_tear() {
        let mut engine = FiniteCoherenceComplex::new();
        engine.add_term("A").unwrap();
        engine.add_term("B").unwrap();
        engine.add_term("C").unwrap();
        engine.add_identity_path("p", "A", "B").unwrap();
        engine.add_identity_path("r", "A", "C").unwrap();

        let err = engine.logical_tear("p", "r").unwrap_err();

        assert!(matches!(err, HigherCoherenceError::NotParallel { .. }));
    }
}
