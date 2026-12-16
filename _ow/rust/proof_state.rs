// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__engine__reasoning__proof_state.rs bytes=24848 sha256=9798c793150318b645fe79faa68c3f6e77cf175ba6027cb4c73e4fb754f7e927
//! --- yaml
//! title: Proof State
//! file_name: proof_state.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l029/proof_state.rs
//! lambda: L029
//! tower_address: ascent/lambdas/l029/proof_state.rs
//! status: Coal
//! invariance_level: Tier 3
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! content_hash: d77e0a912664e17b4cb36589e7962ffca4c92146438e7f8cff5ebe5e2b7e3cb9
//! version: 2
//! ---
//! # ProofState / MathObject / Goal — Typed Ontology for Reasoning
//!
//! Defines the core data structures for the meron/fermion sign problem:
//! - `MathObjectKind` — classification of mathematical objects
//! - `Permutation` — with cycle-decomposition parity
//! - `MathObject` — typed mathematical entity
//! - `Goal` — proof targets
//! - `ProofState` — immutable snapshot of objects + goals + hash

use itertools::iproduct;
use std::collections::BTreeMap;

// ---------------------------------------------------------------------------
// Enums
// ---------------------------------------------------------------------------

/// Classification of mathematical objects in the proof state.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MathObjectKind {
    Lattice,
    Bond,
    Worldline,
    Cluster,
    Permutation,
}

impl MathObjectKind {
    pub fn as_str(&self) -> &'static str {
        match self {
            MathObjectKind::Lattice => "lattice",
            MathObjectKind::Bond => "bond",
            MathObjectKind::Worldline => "worldline",
            MathObjectKind::Cluster => "cluster",
            MathObjectKind::Permutation => "permutation",
        }
    }

    pub fn from_str(s: &str) -> Option<Self> {
        match s {
            "lattice" => Some(MathObjectKind::Lattice),
            "bond" => Some(MathObjectKind::Bond),
            "worldline" => Some(MathObjectKind::Worldline),
            "cluster" => Some(MathObjectKind::Cluster),
            "permutation" => Some(MathObjectKind::Permutation),
            _ => None,
        }
    }
}

/// Proof goals the engine can target.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Goal {
    ComputeSign,
    VerifyParity,
    FindDecomposition,
    CheckCancellation,
    EstablishBound,
}

impl Goal {
    pub fn as_str(&self) -> &'static str {
        match self {
            Goal::ComputeSign => "compute_sign",
            Goal::VerifyParity => "verify_parity",
            Goal::FindDecomposition => "find_decomposition",
            Goal::CheckCancellation => "check_cancellation",
            Goal::EstablishBound => "establish_bound",
        }
    }

    pub fn from_str(s: &str) -> Option<Self> {
        match s {
            "compute_sign" => Some(Goal::ComputeSign),
            "verify_parity" => Some(Goal::VerifyParity),
            "find_decomposition" => Some(Goal::FindDecomposition),
            "check_cancellation" => Some(Goal::CheckCancellation),
            "establish_bound" => Some(Goal::EstablishBound),
            _ => None,
        }
    }
}

// ---------------------------------------------------------------------------
// Permutation
// ---------------------------------------------------------------------------

/// A permutation represented as a mapping i -> elements[i].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Permutation {
    pub elements: Vec<usize>,
}

impl Permutation {
    pub fn new(elements: Vec<usize>) -> Self {
        Self { elements }
    }

    /// Compute the sign of the permutation via cycle decomposition.
    ///
    /// Returns +1 for even permutations, -1 for odd permutations.
    pub fn parity(&self) -> i8 {
        let n = self.elements.len();
        // Fold over indices, accumulating (visited_vec, sign)
        // NOTE: inner while loop is irreducible (cycle traversal), but outer loop refactored to fold
        let (_, sign) = (0..n).fold((vec![false; n], 1i8), |(mut visited, mut sign), i| {
            if visited[i] {
                return (visited, sign);
            }
            // Cycle traversal is irreducible (stateful pointer chase)
            let mut cycle_len = 0usize;
            let mut j = i;
            while !visited[j] {
                visited[j] = true;
                j = self.elements[j];
                cycle_len += 1;
            }
            if cycle_len > 1 && cycle_len.is_multiple_of(2) {
                sign *= -1;
            }
            (visited, sign)
        });
        sign
    }
}

// ---------------------------------------------------------------------------
// MathObject
// ---------------------------------------------------------------------------

/// A typed mathematical object in the proof state.
#[derive(Clone, Debug, PartialEq)]
pub struct MathObject {
    pub kind: MathObjectKind,
    pub label: String,
    pub data: BTreeMap<String, String>,
    pub permutation: Option<Permutation>,
}

impl MathObject {
    pub fn new(kind: MathObjectKind) -> Self {
        Self {
            kind,
            label: String::new(),
            data: BTreeMap::new(),
            permutation: None,
        }
    }

    pub fn with_label(mut self, label: &str) -> Self {
        self.label = label.to_string();
        self
    }

    pub fn with_permutation(mut self, perm: Permutation) -> Self {
        self.permutation = Some(perm);
        self
    }

    pub fn to_json(&self) -> String {
        let mut parts = Vec::new();
        parts.push(format!("\"kind\":\"{}\"", self.kind.as_str()));
        parts.push(format!("\"label\":\"{}\"", self.label));

        // data as JSON object
        let data_entries: Vec<String> = self
            .data
            .iter()
            .map(|(k, v)| format!("\"{}\":\"{}\"", k, v))
            .collect();
        parts.push(format!("\"data\":{{{}}}", data_entries.join(",")));

        if let Some(ref perm) = self.permutation {
            let elems: Vec<String> = perm.elements.iter().map(|e| e.to_string()).collect();
            parts.push(format!("\"permutation\":[{}]", elems.join(",")));
        }

        format!("{{{}}}", parts.join(","))
    }

    pub fn from_json(json_str: &str) -> Result<Self, String> {
        let v: serde_json::Value =
            serde_json::from_str(json_str).map_err(|e| format!("JSON parse error: {}", e))?;
        let kind_str = v["kind"].as_str().ok_or("missing kind")?;
        let kind = MathObjectKind::from_str(kind_str)
            .ok_or_else(|| format!("unknown kind: {}", kind_str))?;
        let label = v["label"].as_str().unwrap_or("").to_string();

        // Build data map via filter_map + collect
        let data: BTreeMap<String, String> = v["data"]
            .as_object()
            .map(|obj| {
                obj.iter()
                    .filter_map(|(k, val)| val.as_str().map(|s| (k.clone(), s.to_string())))
                    .collect()
            })
            .unwrap_or_default();

        let permutation = if let Some(arr) = v["permutation"].as_array() {
            let elems: Result<Vec<usize>, _> = arr
                .iter()
                .map(|x| {
                    x.as_u64()
                        .map(|n| n as usize)
                        .ok_or("invalid permutation element".to_string())
                })
                .collect();
            Some(Permutation::new(elems?))
        } else {
            None
        };

        Ok(Self {
            kind,
            label,
            data,
            permutation,
        })
    }
}

// ---------------------------------------------------------------------------
// ProofState
// ---------------------------------------------------------------------------

/// Immutable proof state holding typed mathematical objects and goals.
#[derive(Clone, Debug, PartialEq)]
pub struct ProofState {
    pub objects: Vec<MathObject>,
    pub goals: Vec<Goal>,
    pub metadata: BTreeMap<String, String>,
}

impl ProofState {
    pub fn new() -> Self {
        Self {
            objects: Vec::new(),
            goals: Vec::new(),
            metadata: BTreeMap::new(),
        }
    }

    /// Compute a deterministic blake3 hash of the proof state.
    pub fn canonical_hash(&self) -> String {
        let payload = self.to_json_canonical();
        let hash = blake3::hash(payload.as_bytes());
        hash.to_hex().to_string()
    }

    /// Canonical JSON for hashing (sorted keys, no whitespace).
    fn to_json_canonical(&self) -> String {
        // Use serde_json with sorted keys via BTreeMap
        let mut map = serde_json::Map::new();

        let objects: Vec<serde_json::Value> = self
            .objects
            .iter()
            .map(|o| serde_json::from_str(&o.to_json()).unwrap_or(serde_json::Value::Null))
            .collect();
        map.insert("objects".to_string(), serde_json::Value::Array(objects));

        let goals: Vec<serde_json::Value> = self
            .goals
            .iter()
            .map(|g| serde_json::Value::String(g.as_str().to_string()))
            .collect();
        map.insert("goals".to_string(), serde_json::Value::Array(goals));

        let meta: serde_json::Map<String, serde_json::Value> = self
            .metadata
            .iter()
            .map(|(k, v)| (k.clone(), serde_json::Value::String(v.clone())))
            .collect();
        map.insert("metadata".to_string(), serde_json::Value::Object(meta));

        serde_json::to_string(&serde_json::Value::Object(map)).unwrap_or_default()
    }

    pub fn to_json(&self) -> String {
        let objects_json: Vec<String> = self.objects.iter().map(|o| o.to_json()).collect();
        let goals_json: Vec<String> = self
            .goals
            .iter()
            .map(|g| format!("\"{}\"", g.as_str()))
            .collect();
        let meta_entries: Vec<String> = self
            .metadata
            .iter()
            .map(|(k, v)| format!("\"{}\":\"{}\"", k, v))
            .collect();

        format!(
            "{{\"objects\":[{}],\"goals\":[{}],\"metadata\":{{{}}}}}",
            objects_json.join(","),
            goals_json.join(","),
            meta_entries.join(","),
        )
    }

    pub fn from_json(json_str: &str) -> Result<Self, String> {
        let v: serde_json::Value =
            serde_json::from_str(json_str).map_err(|e| format!("JSON parse error: {}", e))?;

        // Parse objects via try_fold (fallible iteration)
        let objects: Vec<MathObject> = v["objects"]
            .as_array()
            .map(|arr| {
                arr.iter()
                    .map(|obj_val| {
                        serde_json::to_string(obj_val)
                            .map_err(|e| format!("object serialize error: {}", e))
                            .and_then(|obj_str| MathObject::from_json(&obj_str))
                    })
                    .collect::<Result<Vec<_>, _>>()
            })
            .unwrap_or_else(|| Ok(Vec::new()))?;

        // Parse goals via filter_map + map + collect
        let goals: Vec<Goal> = v["goals"]
            .as_array()
            .map(|arr| {
                arr.iter()
                    .filter_map(|g_val| g_val.as_str())
                    .map(|g_str| {
                        Goal::from_str(g_str).ok_or_else(|| format!("unknown goal: {}", g_str))
                    })
                    .collect::<Result<Vec<_>, _>>()
            })
            .unwrap_or_else(|| Ok(Vec::new()))?;

        // Parse metadata via filter_map + collect
        let metadata: BTreeMap<String, String> = v["metadata"]
            .as_object()
            .map(|obj| {
                obj.iter()
                    .filter_map(|(k, val)| val.as_str().map(|s| (k.clone(), s.to_string())))
                    .collect()
            })
            .unwrap_or_default();

        Ok(Self {
            objects,
            goals,
            metadata,
        })
    }
}

impl Default for ProofState {
    fn default() -> Self {
        Self::new()
    }
}

// ---------------------------------------------------------------------------
// ReasoningMove — actions on ProofState (used by proof-space MCTS)
// ---------------------------------------------------------------------------

/// A reasoning move applied to a ProofState (the "action" in MCTS).
///
/// Unlike `EvolutionStrategy` (which navigates mutation space),
/// `ReasoningMove` navigates the proof-state space directly.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReasoningMove {
    /// Apply a lambda from the registry by ID.
    ApplyLambda { lambda_id: u32 },
    /// Decompose a mathematical object into sub-objects.
    Decompose { object_label: String },
    /// Compute the sign of a permutation.
    ComputeSign { permutation_label: String },
    /// Verify a proof goal.
    VerifyGoal { goal: Goal },
    /// Merge two clusters into one.
    MergeCluster {
        cluster_a: String,
        cluster_b: String,
    },
    /// Propose a reasoning step via LLM.
    LlmProposal { prompt_hint: String },
}

impl ReasoningMove {
    /// Deterministic string key for deduplication and obstruction blocking.
    pub fn key(&self) -> String {
        match self {
            ReasoningMove::ApplyLambda { lambda_id } => format!("lambda:{}", lambda_id),
            ReasoningMove::Decompose { object_label } => format!("decompose:{}", object_label),
            ReasoningMove::ComputeSign { permutation_label } => {
                format!("sign:{}", permutation_label)
            }
            ReasoningMove::VerifyGoal { goal } => format!("verify:{}", goal.as_str()),
            ReasoningMove::MergeCluster {
                cluster_a,
                cluster_b,
            } => format!("merge:{}+{}", cluster_a, cluster_b),
            ReasoningMove::LlmProposal { prompt_hint } => format!("llm:{}", prompt_hint),
        }
    }
}

impl ProofState {
    /// Enumerate possible reasoning moves based on current objects and goals.
    ///
    /// This is the "legal move generator" for proof-space MCTS.
    /// Returns moves that are structurally valid given the current state.
    pub fn available_moves(&self) -> Vec<ReasoningMove> {
        // Goal moves via map
        let goal_moves = self
            .goals
            .iter()
            .map(|goal| ReasoningMove::VerifyGoal { goal: goal.clone() });

        // Object moves via flat_map
        let object_moves = self.objects.iter().filter_map(|obj| {
            if obj.label.is_empty() {
                return None;
            }
            match obj.kind {
                MathObjectKind::Permutation => Some(ReasoningMove::ComputeSign {
                    permutation_label: obj.label.clone(),
                }),
                MathObjectKind::Cluster
                | MathObjectKind::Lattice
                | MathObjectKind::Bond
                | MathObjectKind::Worldline => Some(ReasoningMove::Decompose {
                    object_label: obj.label.clone(),
                }),
            }
        });

        // Pairwise cluster merges via iproduct over enumerated indices
        let clusters: Vec<&str> = self
            .objects
            .iter()
            .filter(|o| o.kind == MathObjectKind::Cluster && !o.label.is_empty())
            .map(|o| o.label.as_str())
            .collect();

        let cluster_merges = (0..clusters.len())
            .flat_map(|i| ((i + 1)..clusters.len()).map(move |j| (i, j)))
            .map(|(i, j)| ReasoningMove::MergeCluster {
                cluster_a: clusters[i].to_string(),
                cluster_b: clusters[j].to_string(),
            });

        // Collect all moves and add the LLM proposal
        let mut moves: Vec<ReasoningMove> = goal_moves
            .chain(object_moves)
            .chain(cluster_merges)
            .collect();

        // Always offer a generic LLM proposal
        moves.push(ReasoningMove::LlmProposal {
            prompt_hint: "explore".to_string(),
        });

        moves
    }
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    // -- Permutation parity --------------------------------------------------

    #[test]
    fn test_identity_parity_is_positive_one() {
        let p = Permutation::new(vec![0, 1, 2]);
        assert_eq!(p.parity(), 1);
    }

    #[test]
    fn test_swap_parity_is_negative_one() {
        let p = Permutation::new(vec![1, 0, 2]);
        assert_eq!(p.parity(), -1);
    }

    #[test]
    fn test_three_cycle_parity_is_positive_one() {
        let p = Permutation::new(vec![1, 2, 0]);
        assert_eq!(p.parity(), 1);
    }

    #[test]
    fn test_four_cycle_parity_is_negative_one() {
        let p = Permutation::new(vec![1, 2, 3, 0]);
        assert_eq!(p.parity(), -1);
    }

    #[test]
    fn test_double_transposition_is_even() {
        let p = Permutation::new(vec![1, 0, 3, 2]);
        assert_eq!(p.parity(), 1);
    }

    #[test]
    fn test_empty_permutation() {
        let p = Permutation::new(vec![]);
        assert_eq!(p.parity(), 1);
    }

    // -- MathObject ----------------------------------------------------------

    #[test]
    fn test_math_object_json_roundtrip() {
        let obj = MathObject::new(MathObjectKind::Lattice).with_label("L1");
        let json = obj.to_json();
        let restored = MathObject::from_json(&json).unwrap();
        assert_eq!(restored.kind, MathObjectKind::Lattice);
        assert_eq!(restored.label, "L1");
    }

    #[test]
    fn test_math_object_with_permutation() {
        let perm = Permutation::new(vec![1, 0, 2]);
        let obj = MathObject::new(MathObjectKind::Permutation)
            .with_label("swap01")
            .with_permutation(perm);
        let json = obj.to_json();
        let restored = MathObject::from_json(&json).unwrap();
        assert!(restored.permutation.is_some());
        assert_eq!(restored.permutation.unwrap().parity(), -1);
    }

    #[test]
    fn test_all_math_object_kinds() {
        let kinds = vec![
            MathObjectKind::Lattice,
            MathObjectKind::Bond,
            MathObjectKind::Worldline,
            MathObjectKind::Cluster,
            MathObjectKind::Permutation,
        ];
        // Verify roundtrip via all()
        assert!(kinds.iter().all(|kind| {
            let s = kind.as_str();
            MathObjectKind::from_str(s) == Some(kind.clone())
        }));
    }

    // -- Goal ----------------------------------------------------------------

    #[test]
    fn test_all_goals_roundtrip() {
        let goals = vec![
            Goal::ComputeSign,
            Goal::VerifyParity,
            Goal::FindDecomposition,
            Goal::CheckCancellation,
            Goal::EstablishBound,
        ];
        // Verify roundtrip via all()
        assert!(goals.iter().all(|goal| {
            let s = goal.as_str();
            Goal::from_str(s) == Some(goal.clone())
        }));
    }

    // -- ProofState ----------------------------------------------------------

    #[test]
    fn test_empty_proof_state() {
        let ps = ProofState::new();
        assert!(ps.objects.is_empty());
        assert!(ps.goals.is_empty());
        assert!(ps.metadata.is_empty());
    }

    #[test]
    fn test_canonical_hash_determinism() {
        let ps1 = ProofState {
            objects: vec![MathObject::new(MathObjectKind::Lattice).with_label("L1")],
            goals: vec![Goal::ComputeSign],
            metadata: BTreeMap::new(),
        };
        let ps2 = ProofState {
            objects: vec![MathObject::new(MathObjectKind::Lattice).with_label("L1")],
            goals: vec![Goal::ComputeSign],
            metadata: BTreeMap::new(),
        };
        assert_eq!(ps1.canonical_hash(), ps2.canonical_hash());
    }

    #[test]
    fn test_canonical_hash_differs() {
        let ps1 = ProofState {
            objects: vec![MathObject::new(MathObjectKind::Lattice)],
            goals: vec![],
            metadata: BTreeMap::new(),
        };
        let ps2 = ProofState {
            objects: vec![MathObject::new(MathObjectKind::Bond)],
            goals: vec![],
            metadata: BTreeMap::new(),
        };
        assert_ne!(ps1.canonical_hash(), ps2.canonical_hash());
    }

    #[test]
    fn test_canonical_hash_length() {
        let ps = ProofState::new();
        let hash = ps.canonical_hash();
        assert_eq!(hash.len(), 64); // blake3 256-bit = 64 hex chars
    }

    #[test]
    fn test_proof_state_json_roundtrip() {
        let perm = Permutation::new(vec![2, 0, 1]);
        let ps = ProofState {
            objects: vec![
                MathObject::new(MathObjectKind::Lattice).with_label("L1"),
                MathObject::new(MathObjectKind::Permutation)
                    .with_label("cyc3")
                    .with_permutation(perm),
            ],
            goals: vec![Goal::ComputeSign, Goal::VerifyParity],
            metadata: {
                let mut m = BTreeMap::new();
                m.insert("source".to_string(), "test".to_string());
                m
            },
        };
        let json = ps.to_json();
        let restored = ProofState::from_json(&json).unwrap();
        assert_eq!(restored.objects.len(), 2);
        assert_eq!(restored.goals.len(), 2);
        assert_eq!(
            restored.metadata.get("source").map(|s| s.as_str()),
            Some("test")
        );
        assert_eq!(
            restored.objects[1].permutation.as_ref().unwrap().parity(),
            1
        );
    }

    // -- ReasoningMove -------------------------------------------------------

    #[test]
    fn test_reasoning_move_key() {
        let m = ReasoningMove::ApplyLambda { lambda_id: 42 };
        assert_eq!(m.key(), "lambda:42");

        let m = ReasoningMove::Decompose {
            object_label: "L1".into(),
        };
        assert_eq!(m.key(), "decompose:L1");

        let m = ReasoningMove::ComputeSign {
            permutation_label: "p1".into(),
        };
        assert_eq!(m.key(), "sign:p1");

        let m = ReasoningMove::VerifyGoal {
            goal: Goal::ComputeSign,
        };
        assert_eq!(m.key(), "verify:compute_sign");

        let m = ReasoningMove::MergeCluster {
            cluster_a: "a".into(),
            cluster_b: "b".into(),
        };
        assert_eq!(m.key(), "merge:a+b");

        let m = ReasoningMove::LlmProposal {
            prompt_hint: "test".into(),
        };
        assert_eq!(m.key(), "llm:test");
    }

    // -- available_moves -----------------------------------------------------

    #[test]
    fn test_available_moves_empty_state() {
        let ps = ProofState::new();
        let moves = ps.available_moves();
        // Should have at least the LLM proposal
        assert!(moves
            .iter()
            .any(|m| matches!(m, ReasoningMove::LlmProposal { .. })));
    }

    #[test]
    fn test_available_moves_with_permutation() {
        let ps = ProofState {
            objects: vec![MathObject::new(MathObjectKind::Permutation).with_label("p1")],
            goals: vec![Goal::ComputeSign],
            metadata: BTreeMap::new(),
        };
        let moves = ps.available_moves();
        assert!(moves.iter().any(|m| matches!(m, ReasoningMove::ComputeSign { permutation_label } if permutation_label == "p1")));
        assert!(moves.iter().any(|m| matches!(
            m,
            ReasoningMove::VerifyGoal {
                goal: Goal::ComputeSign
            }
        )));
    }

    #[test]
    fn test_available_moves_cluster_merge() {
        let ps = ProofState {
            objects: vec![
                MathObject::new(MathObjectKind::Cluster).with_label("c1"),
                MathObject::new(MathObjectKind::Cluster).with_label("c2"),
            ],
            goals: vec![],
            metadata: BTreeMap::new(),
        };
        let moves = ps.available_moves();
        assert!(moves.iter().any(|m| matches!(m, ReasoningMove::MergeCluster { cluster_a, cluster_b } if cluster_a == "c1" && cluster_b == "c2")));
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__engine__reasoning__proof_state.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__types__proof_state.rs bytes=2314 sha256=47b6a2fd0e5c0ddbb12fbcfb6d880f597f10b08622defa92bdf6044187ac29a9
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Permutation {
    elements: Vec<usize>,
}

impl Permutation {
    pub fn new(elements: Vec<usize>) -> Self {
        Self { elements }
    }

    pub fn elements(&self) -> &[usize] {
        &self.elements
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Goal {
    ComputeSign,
    Verify,
    Decompose,
}

impl Goal {
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::ComputeSign => "compute_sign",
            Self::Verify => "verify",
            Self::Decompose => "decompose",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum MathObjectKind {
    Permutation,
    Cluster,
    Lattice,
    Bond,
    Worldline,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MathObject {
    kind: MathObjectKind,
    label: String,
}

impl MathObject {
    pub fn new(kind: MathObjectKind, label: impl Into<String>) -> Self {
        Self {
            kind,
            label: label.into(),
        }
    }

    pub fn kind(&self) -> &MathObjectKind {
        &self.kind
    }

    pub fn label(&self) -> &str {
        &self.label
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProofState {
    objects: Vec<MathObject>,
    goals: Vec<Goal>,
    metadata: BTreeMap<String, String>,
}

impl ProofState {
    pub fn new(
        objects: Vec<MathObject>,
        goals: Vec<Goal>,
        metadata: BTreeMap<String, String>,
    ) -> Self {
        Self {
            objects,
            goals,
            metadata,
        }
    }

    pub fn objects(&self) -> &[MathObject] {
        &self.objects
    }

    pub fn goals(&self) -> &[Goal] {
        &self.goals
    }

    pub fn remove_goal(&mut self, goal: &Goal) {
        if let Some(index) = self.goals.iter().position(|candidate| candidate == goal) {
            self.goals.remove(index);
        }
    }

    pub fn set_metadata(&mut self, key: &str, value: &str) {
        self.metadata.insert(key.to_string(), value.to_string());
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__types__proof_state.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__runtime__proof_state.rs bytes=126 sha256=9baad053552e18fb597c34a5ab93d478bb6ea3965d2d79f81a66c9dee9930982
pub use crate::obstruction_engine::types::proof_state::{
    Goal, MathObject, MathObjectKind, Permutation, ProofState,
};
// --- end source: omega_engine_v0.1.0__obstruction_engine__runtime__proof_state.rs
