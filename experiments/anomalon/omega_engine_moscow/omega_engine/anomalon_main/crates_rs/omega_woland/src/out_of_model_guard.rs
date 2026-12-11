//! AuthorityEffect: None.
//!
//! An extraction that copies real tokens onto the wrong pair is not caught here.
//! The guard grants nothing and calls no provider.

use std::collections::{BTreeMap, BTreeSet};

use omega_homology::graph_f2::GraphCohomologyF2;
use omega_number_theory::gf2::F2Vector;
use omega_symbol_game_runtime::f2::{F2Matrix, GaugeBoard};

use crate::seat_cover::{NoGlueCertificate, SeatGluing, SeatValues, SectionKind};
use crate::stage::ports::Refusal;

pub const GUARD_CODES: [&str; 11] = [
    "OUT_OF_MODEL_FAMILY_UNDECLARED",
    "OUT_OF_MODEL_FAMILY",
    "OUT_OF_MODEL_NO_EVIDENCE",
    "OUT_OF_MODEL_UNDECLARED_RELATION",
    "OUT_OF_MODEL_TOKEN_NOT_IN_TEXT",
    "OUT_OF_MODEL_TOKEN_MISMATCH",
    "OUT_OF_MODEL_UNKNOWN_POINT",
    "OUT_OF_MODEL_SECTION_KIND",
    "GUARD_SECTION_CONTRADICTS_EVIDENCE",
    "GUARD_AMBIGUOUS",
    "GUARD_CARRIER_REPLAY_MISMATCH",
];

const LOCUS: &str = "omega_woland::out_of_model_guard";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DeclaredFamily {
    Z2SignGauge,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DomainDeclaration {
    family: DeclaredFamily,
    tokens: BTreeMap<String, bool>,
}

impl DomainDeclaration {
    pub fn z2_sign_gauge(tokens: &[(&str, bool)]) -> Self {
        Self {
            family: DeclaredFamily::Z2SignGauge,
            tokens: tokens
                .iter()
                .map(|(token, flipped)| ((*token).to_string(), *flipped))
                .collect(),
        }
    }

    pub fn family(&self) -> DeclaredFamily {
        self.family
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EdgeEvidence {
    pub a: String,
    pub b: String,
    pub token: String,
    pub flipped: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DomainEvidence {
    pub instance_text: String,
    pub declared_family: Option<String>,
    pub edges: Option<Vec<EdgeEvidence>>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CarrierParityCertificate {
    pub edges: Vec<(String, String)>,
    pub signs: Vec<u8>,
    pub even_subgraph: Vec<u8>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GuardedVerdict {
    Accepted { global: BTreeMap<String, bool> },
    InstanceObstructed {
        carrier: CarrierParityCertificate,
        seats: NoGlueCertificate,
    },
    SeatsDisagree { seats: NoGlueCertificate },
    Refused { code: &'static str },
    Deferred { code: &'static str },
}

pub fn guard_seat_gluing(
    decl: &DomainDeclaration,
    evidence: &DomainEvidence,
    gluing: &SeatGluing,
) -> GuardedVerdict {
    decide(decl, evidence, gluing, None)
}

#[doc(hidden)]
pub fn guard_with_certificate_for_test(
    decl: &DomainDeclaration,
    evidence: &DomainEvidence,
    gluing: &SeatGluing,
    z: &[u8],
) -> GuardedVerdict {
    decide(decl, evidence, gluing, Some(z))
}

pub(crate) fn parity_bits(edges: &[(String, String, bool)]) -> Result<Option<Vec<u8>>, Refusal> {
    let carrier = carrier_graph(edges)?;
    if carrier.vertex_count == 0 {
        return Ok(None);
    }
    let graph = GraphCohomologyF2::new(carrier.vertex_count, carrier.indices).map_err(|_| {
        refuse("SEAT_COVER_KERNEL_INCONSISTENT", "carrier graph")
    })?;
    let pattern = F2Vector::from_bits(&carrier.signs).map_err(|_| {
        refuse("SEAT_COVER_KERNEL_INCONSISTENT", "carrier signs")
    })?;
    match graph.parity_certificate(&pattern).map_err(|_| {
        refuse("SEAT_COVER_KERNEL_INCONSISTENT", "carrier certificate")
    })? {
        Some(certificate) => Ok(Some(vector_bits(&certificate)?)),
        None => Ok(None),
    }
}

fn decide(
    decl: &DomainDeclaration,
    evidence: &DomainEvidence,
    gluing: &SeatGluing,
    supplied: Option<&[u8]>,
) -> GuardedVerdict {
    match decl.family() {
        DeclaredFamily::Z2SignGauge => {}
    }
    let Some(family) = evidence.declared_family.as_deref() else {
        return GuardedVerdict::Deferred {
            code: "OUT_OF_MODEL_FAMILY_UNDECLARED",
        };
    };
    if family != "Z2_SIGN_GAUGE" {
        return GuardedVerdict::Refused {
            code: "OUT_OF_MODEL_FAMILY",
        };
    }
    let Some(edges) = evidence.edges.as_ref().filter(|edges| !edges.is_empty()) else {
        return GuardedVerdict::Deferred {
            code: "OUT_OF_MODEL_NO_EVIDENCE",
        };
    };
    for edge in edges {
        let Some(declared) = decl.tokens.get(&edge.token) else {
            return GuardedVerdict::Refused {
                code: "OUT_OF_MODEL_UNDECLARED_RELATION",
            };
        };
        if !whole_word(&evidence.instance_text, &edge.token) {
            return GuardedVerdict::Refused {
                code: "OUT_OF_MODEL_TOKEN_NOT_IN_TEXT",
            };
        }
        if *declared != edge.flipped {
            return GuardedVerdict::Refused {
                code: "OUT_OF_MODEL_TOKEN_MISMATCH",
            };
        }
        if !whole_word(&evidence.instance_text, &edge.a)
            || !whole_word(&evidence.instance_text, &edge.b)
        {
            return GuardedVerdict::Refused {
                code: "OUT_OF_MODEL_UNKNOWN_POINT",
            };
        }
    }
    if gluing.kind() != SectionKind::GaugeF2 {
        return GuardedVerdict::Refused {
            code: "OUT_OF_MODEL_SECTION_KIND",
        };
    }
    match gluing {
        SeatGluing::Glue {
            global: SeatValues::GaugeF2(values),
        } => {
            for edge in edges {
                let Some(left) = values.get(&edge.a) else {
                    return GuardedVerdict::Refused {
                        code: "GUARD_SECTION_CONTRADICTS_EVIDENCE",
                    };
                };
                let Some(right) = values.get(&edge.b) else {
                    return GuardedVerdict::Refused {
                        code: "GUARD_SECTION_CONTRADICTS_EVIDENCE",
                    };
                };
                if (*left != *right) != edge.flipped {
                    return GuardedVerdict::Refused {
                        code: "GUARD_SECTION_CONTRADICTS_EVIDENCE",
                    };
                }
            }
            GuardedVerdict::Accepted {
                global: values.clone(),
            }
        }
        SeatGluing::Glue {
            global: SeatValues::Function(_),
        } => GuardedVerdict::Refused {
            code: "OUT_OF_MODEL_SECTION_KIND",
        },
        SeatGluing::Ambiguous { .. } => GuardedVerdict::Deferred {
            code: "GUARD_AMBIGUOUS",
        },
        SeatGluing::NoGlue(seats) => {
            let raw: Vec<(String, String, bool)> = edges
                .iter()
                .map(|edge| (edge.a.clone(), edge.b.clone(), edge.flipped))
                .collect();
            let carrier = match carrier_graph(&raw) {
                Ok(carrier) => carrier,
                Err(_) => {
                    return GuardedVerdict::Refused {
                        code: "GUARD_CARRIER_REPLAY_MISMATCH",
                    };
                }
            };
            let computed = match parity_bits(&raw) {
                Ok(bits) => bits,
                Err(_) => {
                    return GuardedVerdict::Refused {
                        code: "GUARD_CARRIER_REPLAY_MISMATCH",
                    };
                }
            };
            let candidate = match supplied {
                Some(given) => given.to_vec(),
                None => match computed.clone() {
                    Some(bits) => bits,
                    None => {
                        return GuardedVerdict::SeatsDisagree {
                            seats: seats.clone(),
                        };
                    }
                },
            };
            if !certificate_replays(&carrier, &candidate) || computed.as_ref() != Some(&candidate)
            {
                return GuardedVerdict::Refused {
                    code: "GUARD_CARRIER_REPLAY_MISMATCH",
                };
            }
            GuardedVerdict::InstanceObstructed {
                carrier: CarrierParityCertificate {
                    edges: carrier.edges,
                    signs: carrier.signs,
                    even_subgraph: candidate,
                },
                seats: seats.clone(),
            }
        }
    }
}

struct CarrierGraph {
    edges: Vec<(String, String)>,
    signs: Vec<u8>,
    indices: Vec<(usize, usize)>,
    vertex_count: usize,
}

fn carrier_graph(edges: &[(String, String, bool)]) -> Result<CarrierGraph, Refusal> {
    let mut named = Vec::with_capacity(edges.len());
    for (left, right, sign) in edges {
        if left.is_empty() || right.is_empty() || left == right {
            return Err(refuse("SEAT_COVER_DECLARATION_INVALID", "carrier edge"));
        }
        if left < right {
            named.push((left.clone(), right.clone(), *sign));
        } else {
            named.push((right.clone(), left.clone(), *sign));
        }
    }
    named.sort();
    for pair in named.windows(2) {
        if pair[0].0 == pair[1].0 && pair[0].1 == pair[1].1 {
            return Err(refuse("SEAT_COVER_DECLARATION_INVALID", "duplicate carrier edge"));
        }
    }
    let mut points = BTreeSet::new();
    for (left, right, _) in &named {
        points.insert(left.clone());
        points.insert(right.clone());
    }
    let index: BTreeMap<&str, usize> = points
        .iter()
        .enumerate()
        .map(|(ordinal, point)| (point.as_str(), ordinal))
        .collect();
    let mut graph_edges = Vec::with_capacity(named.len());
    let mut signs = Vec::with_capacity(named.len());
    let mut indices = Vec::with_capacity(named.len());
    for (left, right, sign) in &named {
        let left_index = *index.get(left.as_str()).ok_or_else(|| {
            refuse("SEAT_COVER_KERNEL_INCONSISTENT", "carrier vertex")
        })?;
        let right_index = *index.get(right.as_str()).ok_or_else(|| {
            refuse("SEAT_COVER_KERNEL_INCONSISTENT", "carrier vertex")
        })?;
        graph_edges.push((left.clone(), right.clone()));
        signs.push(u8::from(*sign));
        indices.push((left_index, right_index));
    }
    Ok(CarrierGraph {
        edges: graph_edges,
        signs,
        indices,
        vertex_count: points.len(),
    })
}

fn certificate_replays(carrier: &CarrierGraph, z: &[u8]) -> bool {
    if z.len() != carrier.indices.len() || z.iter().any(|bit| *bit > 1) {
        return false;
    }
    let mut degree = vec![0u8; carrier.vertex_count];
    let mut pairing = 0u8;
    for (index, &(left, right)) in carrier.indices.iter().enumerate() {
        if z[index] == 1 {
            degree[left] ^= 1;
            degree[right] ^= 1;
            pairing ^= carrier.signs[index];
        }
    }
    if degree.iter().any(|bit| *bit == 1) || pairing != 1 {
        return false;
    }
    let vertices = carrier.vertex_count;
    let edge_count = carrier.indices.len();
    let mut data = vec![false; edge_count * vertices];
    for (index, &(left, right)) in carrier.indices.iter().enumerate() {
        data[index * vertices + left] = true;
        data[index * vertices + right] = true;
    }
    let Ok(d0) = F2Matrix::new(edge_count, vertices, data) else {
        return false;
    };
    let d1 = F2Matrix::zeros(0, edge_count);
    let pattern: Vec<bool> = carrier.signs.iter().map(|bit| *bit == 1).collect();
    match GaugeBoard::new(d0, d1).classify(&pattern) {
        Ok(verdict) => verdict.token() == "GLOBAL_H1_OBSTRUCTION",
        Err(_) => false,
    }
}

fn whole_word(text: &str, word: &str) -> bool {
    let text = text.as_bytes();
    let word = word.as_bytes();
    if word.is_empty() || word.len() > text.len() {
        return false;
    }
    text.windows(word.len()).enumerate().any(|(start, window)| {
        window == word
            && (start == 0 || !text[start - 1].is_ascii_alphanumeric())
            && (start + word.len() == text.len()
                || !text[start + word.len()].is_ascii_alphanumeric())
    })
}

fn vector_bits(vector: &F2Vector) -> Result<Vec<u8>, Refusal> {
    let mut bits = Vec::with_capacity(vector.len());
    for index in 0..vector.len() {
        let bit = vector.get(index).map_err(|_| {
            refuse("SEAT_COVER_KERNEL_INCONSISTENT", "certificate bit")
        })?;
        bits.push(u8::from(bit));
    }
    Ok(bits)
}

fn refuse(code: &str, message: &str) -> Refusal {
    let mut refusal = Refusal::new(code, message);
    refusal.locus = LOCUS.to_string();
    refusal
}
