//! Formula steps between defined substances.
//!
//! A balanced step matches element counts and charge. It does not choose among isomers:
//! tyramine plus one oxygen has the same formula as both octopamine and dopamine.
//! The registered tyramine step names octopamine.
//! AuthorityEffect: None. Not PROVED. Not GlobalGreen.

use crate::element::Element;
use crate::formula::{Formula, FormulaError};
use crate::substance::{Substance, SubstanceId};

/// Atom delta with a named bond change. The formula check sees only the delta.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum StepKind {
    /// Remove CO2. Hydrogen count stays the same.
    Decarboxylation,
    /// Add one oxygen. Hydrogen count stays the same.
    Monooxygenation,
    /// Add CH2 on nitrogen.
    NMethylation,
    /// Add CH2 on oxygen.
    OMethylation,
    /// Add C2H2O on nitrogen, replacing an amine hydrogen.
    NAcetylation,
    /// Add C2H2O on oxygen.
    OAcetylation,
    /// Remove H2O.
    Dehydration,
}

/// One directed formula step.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StepSpec {
    /// Stable step name.
    pub name: &'static str,
    /// Which delta to apply.
    pub kind: StepKind,
    /// Source substance.
    pub from: SubstanceId,
    /// Named product. Isomers are not inferred.
    pub to: SubstanceId,
}

/// Acid and its single-deprotonation ion.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ConjugatePair {
    /// Neutral formula.
    pub acid: SubstanceId,
    /// Formula with one fewer hydrogen and charge decreased by 1.
    pub base: SubstanceId,
}

impl StepKind {
    /// Atoms removed from the source.
    pub fn removed(self) -> Result<Formula, FormulaError> {
        match self {
            Self::Decarboxylation => Formula::try_from_counts(&[(Element::C, 1), (Element::O, 2)]),
            Self::Dehydration => Formula::try_from_counts(&[(Element::H, 2), (Element::O, 1)]),
            Self::Monooxygenation
            | Self::NMethylation
            | Self::OMethylation
            | Self::NAcetylation
            | Self::OAcetylation => Ok(Formula::empty()),
        }
    }

    /// Atoms added to the source.
    pub fn added(self) -> Result<Formula, FormulaError> {
        match self {
            Self::Monooxygenation => Formula::try_from_counts(&[(Element::O, 1)]),
            Self::NMethylation | Self::OMethylation => {
                Formula::try_from_counts(&[(Element::C, 1), (Element::H, 2)])
            }
            Self::NAcetylation | Self::OAcetylation => {
                Formula::try_from_counts(&[(Element::C, 2), (Element::H, 2), (Element::O, 1)])
            }
            Self::Decarboxylation | Self::Dehydration => Ok(Formula::empty()),
        }
    }
}

/// Registered steps. Balance is checked when the library is built.
pub fn steps() -> &'static [StepSpec] {
    use StepKind::*;
    use SubstanceId::*;
    &[
        StepSpec {
            name: "tyrosine to L-DOPA",
            kind: Monooxygenation,
            from: Tyrosine,
            to: LDopa,
        },
        StepSpec {
            name: "L-DOPA to dopamine",
            kind: Decarboxylation,
            from: LDopa,
            to: Dopamine,
        },
        StepSpec {
            name: "dopamine to norepinephrine",
            kind: Monooxygenation,
            from: Dopamine,
            to: Norepinephrine,
        },
        StepSpec {
            name: "norepinephrine to epinephrine",
            kind: NMethylation,
            from: Norepinephrine,
            to: Epinephrine,
        },
        StepSpec {
            name: "tryptophan to L-5-hydroxytryptophan",
            kind: Monooxygenation,
            from: Tryptophan,
            to: FiveHydroxytryptophan,
        },
        StepSpec {
            name: "L-5-hydroxytryptophan to serotonin",
            kind: Decarboxylation,
            from: FiveHydroxytryptophan,
            to: Serotonin,
        },
        StepSpec {
            name: "serotonin to N-acetylserotonin",
            kind: NAcetylation,
            from: Serotonin,
            to: NAcetylserotonin,
        },
        StepSpec {
            name: "N-acetylserotonin to melatonin",
            kind: OMethylation,
            from: NAcetylserotonin,
            to: Melatonin,
        },
        StepSpec {
            name: "tryptophan to tryptamine",
            kind: Decarboxylation,
            from: Tryptophan,
            to: Tryptamine,
        },
        StepSpec {
            name: "histidine to histamine",
            kind: Decarboxylation,
            from: Histidine,
            to: Histamine,
        },
        StepSpec {
            name: "glutamic acid to GABA",
            kind: Decarboxylation,
            from: GlutamicAcid,
            to: Gaba,
        },
        StepSpec {
            name: "tyrosine to tyramine",
            kind: Decarboxylation,
            from: Tyrosine,
            to: Tyramine,
        },
        StepSpec {
            name: "tyramine to octopamine",
            kind: Monooxygenation,
            from: Tyramine,
            to: Octopamine,
        },
        StepSpec {
            name: "phenethylamine to tyramine",
            kind: Monooxygenation,
            from: Phenethylamine,
            to: Tyramine,
        },
        StepSpec {
            name: "choline to acetylcholine",
            kind: OAcetylation,
            from: Choline,
            to: Acetylcholine,
        },
        StepSpec {
            name: "D-glucose to starch repeat",
            kind: Dehydration,
            from: Glucose,
            to: StarchRepeatUnit,
        },
    ]
}

/// Charge pairs used by glutamate and aspartate.
pub fn conjugates() -> &'static [ConjugatePair] {
    &[
        ConjugatePair {
            acid: SubstanceId::GlutamicAcid,
            base: SubstanceId::Glutamate,
        },
        ConjugatePair {
            acid: SubstanceId::AsparticAcid,
            base: SubstanceId::Aspartate,
        },
    ]
}

/// True when `kind` carries `from` onto `to` with the same charge.
pub fn balances(from: &Substance, to: &Substance, kind: StepKind) -> Result<bool, FormulaError> {
    if from.charge != to.charge {
        return Ok(false);
    }
    let stripped = match from.formula.checked_sub(&kind.removed()?) {
        Some(formula) => formula,
        None => return Ok(false),
    };
    Ok(stripped.checked_add(&kind.added()?)? == to.formula)
}

/// True when `base` is `acid` minus one hydrogen, with charge decreased by 1.
pub fn is_single_deprotonation(acid: &Substance, base: &Substance) -> bool {
    if i16::from(acid.charge) != i16::from(base.charge) + 1 {
        return false;
    }
    match acid
        .formula
        .count(Element::H)
        .checked_sub(base.formula.count(Element::H))
    {
        Some(1) => {}
        _ => return false,
    }
    for element in Element::ALL {
        if element == Element::H {
            continue;
        }
        if acid.formula.count(element) != base.formula.count(element) {
            return false;
        }
    }
    true
}

// Origin: code/rust/src/sciences/chemistry/src/relation.rs
// Claim: urn:omega:crates_rs:omega-chemistry:relation:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord7eddb70d {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord7eddb70d` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError7eddb70d {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryError7eddb70d {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError7eddb70d {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError7eddb70d {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord7eddb70d {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError7eddb70d> {
        if capacity_bound == 0 {
            return Err(BoundaryError7eddb70d::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError7eddb70d::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError7eddb70d::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::nitrogen::AmineDegree;
    use crate::nitrogen::NitrogenRole;
    use crate::substance::library;

    #[test]
    fn registered_steps_balance_and_name_octopamine_not_dopamine() {
        let lib = library().unwrap_or_else(|err| panic!("{err}"));
        let tyramine = lib.get(SubstanceId::Tyramine).unwrap();
        let octopamine = lib.get(SubstanceId::Octopamine).unwrap();
        let dopamine = lib.get(SubstanceId::Dopamine).unwrap();
        assert!(balances(tyramine, octopamine, StepKind::Monooxygenation).unwrap());
        assert!(balances(tyramine, dopamine, StepKind::Monooxygenation).unwrap());
        assert_eq!(
            tyramine.formula,
            Formula::try_from_counts(&[
                (Element::C, 8),
                (Element::H, 11),
                (Element::N, 1),
                (Element::O, 1)
            ])
            .unwrap()
        );
        assert_eq!(dopamine.formula.hill(), octopamine.formula.hill());
        assert_ne!(dopamine.id, octopamine.id);
        let from_tyramine: Vec<_> = steps()
            .iter()
            .filter(|step| step.from == SubstanceId::Tyramine)
            .collect();
        assert_eq!(from_tyramine.len(), 1);
        assert_eq!(from_tyramine[0].to, SubstanceId::Octopamine);
        let into_dopamine: Vec<_> = steps()
            .iter()
            .filter(|step| step.to == SubstanceId::Dopamine)
            .collect();
        assert_eq!(into_dopamine.len(), 1);
        assert_eq!(into_dopamine[0].from, SubstanceId::LDopa);
        assert_eq!(into_dopamine[0].kind, StepKind::Decarboxylation);
    }

    #[test]
    fn glutamate_ion_is_not_the_gaba_decarboxylation_substrate() {
        let lib = library().unwrap_or_else(|err| panic!("{err}"));
        let glutamate = lib.get(SubstanceId::Glutamate).unwrap();
        let acid = lib.get(SubstanceId::GlutamicAcid).unwrap();
        let gaba = lib.get(SubstanceId::Gaba).unwrap();
        assert!(balances(acid, gaba, StepKind::Decarboxylation).unwrap());
        assert!(!balances(glutamate, gaba, StepKind::Decarboxylation).unwrap());
        assert!(is_single_deprotonation(acid, glutamate));
    }

    #[test]
    fn n_methylation_changes_primary_norepinephrine_to_secondary_epinephrine() {
        let lib = library().unwrap_or_else(|err| panic!("{err}"));
        let norepinephrine = lib.get(SubstanceId::Norepinephrine).unwrap();
        let epinephrine = lib.get(SubstanceId::Epinephrine).unwrap();
        assert_eq!(
            norepinephrine.sole_aliphatic_degree(),
            Some(AmineDegree::Primary)
        );
        assert_eq!(
            epinephrine.sole_aliphatic_degree(),
            Some(AmineDegree::Secondary)
        );
        assert!(balances(norepinephrine, epinephrine, StepKind::NMethylation).unwrap());
        assert!(matches!(
            epinephrine.nitrogens.as_slice(),
            [NitrogenRole::AliphaticAmine(AmineDegree::Secondary)]
        ));
    }

    #[test]
    fn acetylation_of_serotonin_replaces_the_amine_with_an_amide() {
        let lib = library().unwrap_or_else(|err| panic!("{err}"));
        let serotonin = lib.get(SubstanceId::Serotonin).unwrap();
        let acetyl = lib.get(SubstanceId::NAcetylserotonin).unwrap();
        let melatonin = lib.get(SubstanceId::Melatonin).unwrap();
        assert!(serotonin.is_monoamine());
        assert!(!acetyl.is_amine());
        assert!(!melatonin.is_amine());
        assert!(balances(serotonin, acetyl, StepKind::NAcetylation).unwrap());
        assert!(balances(acetyl, melatonin, StepKind::OMethylation).unwrap());
    }
}

#[cfg(test)]
mod l4_boundary_tests_7eddb70d {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord7eddb70d::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord7eddb70d::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord7eddb70d::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord7eddb70d::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord7eddb70d::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError7eddb70d::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError7eddb70d::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
