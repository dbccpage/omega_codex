//! Defined substances: formulas, nitrogen roles, and class membership.
//!
//! Nominal mass is an integer sum of principal-isotope mass numbers.
//! AuthorityEffect: None. Not PROVED. Not GlobalGreen.

use std::collections::HashMap;
use std::fmt;
use std::sync::OnceLock;

use crate::element::Element;
use crate::formula::{Formula, FormulaError};
use crate::nitrogen::{
    AmineClass, AmineDegree, AminoAcidClass, BiogenicAmineFamily, MonoamineClass, NitrogenRole,
};
use crate::relation;

macro_rules! substance_ids {
    ($(($variant:ident, $name:literal)),+ $(,)?) => {
        /// Identity of one defined substance. The name is the canonical label, not a formula.
        #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
        pub enum SubstanceId {
            $($variant,)+
        }

        impl SubstanceId {
            /// Canonical label.
            pub const fn canonical_name(self) -> &'static str {
                match self {
                    $(Self::$variant => $name,)+
                }
            }

            /// Every id, in declaration order.
            pub const fn all() -> &'static [SubstanceId] {
                &[$(Self::$variant,)+]
            }
        }
    };
}

substance_ids! {
    (Dopamine, "dopamine"),
    (Norepinephrine, "norepinephrine"),
    (Epinephrine, "epinephrine"),
    (Serotonin, "serotonin"),
    (Histamine, "histamine"),
    (Gaba, "GABA"),
    (Glutamate, "glutamate"),
    (GlutamicAcid, "glutamic acid"),
    (Glycine, "glycine"),
    (Aspartate, "aspartate"),
    (AsparticAcid, "aspartic acid"),
    (Acetylcholine, "acetylcholine"),
    (Choline, "choline"),
    (Tyrosine, "L-tyrosine"),
    (LDopa, "L-DOPA"),
    (Tryptophan, "L-tryptophan"),
    (FiveHydroxytryptophan, "L-5-hydroxytryptophan"),
    (Histidine, "L-histidine"),
    (Phenethylamine, "phenethylamine"),
    (Tyramine, "tyramine"),
    (Tryptamine, "tryptamine"),
    (Octopamine, "octopamine"),
    (Melatonin, "melatonin"),
    (NAcetylserotonin, "N-acetylserotonin"),
    (Taurine, "taurine"),
    (NitricOxide, "nitric oxide"),
    (Adenosine, "adenosine"),
    (Anandamide, "anandamide"),
    (TwoArachidonoylglycerol, "2-arachidonoylglycerol"),
    (AlphaSolanine, "alpha-solanine"),
    (Glucose, "D-glucose"),
    (StarchRepeatUnit, "starch repeat unit"),
}

impl fmt::Display for SubstanceId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.canonical_name())
    }
}

/// Why the static catalog was refused.
#[derive(Debug, PartialEq, Eq)]
pub enum CatalogError {
    /// A row's counts were not a formula.
    Formula {
        id: SubstanceId,
        source: FormulaError,
    },
    /// An id has no row.
    Missing(SubstanceId),
    /// Two rows share an id.
    DuplicateId(SubstanceId),
    /// Nitrogen sites do not match the nitrogen count.
    NitrogenCount {
        id: SubstanceId,
        sites: usize,
        formula_n: u32,
    },
    /// Oxygen count is below the carboxyl and sulfonic lower bound.
    OxygenShort {
        id: SubstanceId,
        oxygen: u32,
        bound: u32,
    },
    /// Two substances claim one normalized alias.
    DuplicateAlias {
        alias: String,
        first: SubstanceId,
        second: SubstanceId,
    },
    /// The canonical name is not in the alias list.
    NameNotAliased(SubstanceId),
    /// The arylethylamine flag disagrees with the amine and ring counts.
    Arylethylamine(SubstanceId),
    /// Ring flags disagree with each other.
    Ring(SubstanceId),
    /// The biogenic family disagrees with monoamine membership.
    Family(SubstanceId),
    /// The radical flag disagrees with the inorganic nitrogen.
    OpenShell(SubstanceId),
    /// A quaternary ammonium does not have charge +1.
    QuaternaryCharge(SubstanceId),
    /// A stereocenter record is empty or its configuration is not R or S.
    Stereo(SubstanceId),
    /// A registered step does not conserve atoms and charge.
    Unbalanced { step: &'static str },
    /// A step delta could not be built.
    StepFormula {
        step: &'static str,
        source: FormulaError,
    },
    /// A conjugate pair is not one deprotonation.
    Conjugate { acid: SubstanceId },
}

impl CatalogError {
    fn fmt_structure_error(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Arylethylamine(id) => {
                write!(f, "{id} arylethylamine flag does not match its sites")
            }
            Self::Ring(id) => write!(f, "{id} ring flags disagree"),
            Self::Family(id) => write!(f, "{id} biogenic family does not match its skeleton"),
            Self::OpenShell(id) => write!(f, "{id} radical flag does not match its nitrogen"),
            Self::QuaternaryCharge(id) => write!(f, "{id} quaternary nitrogen is not charge +1"),
            Self::Stereo(id) => write!(f, "{id} stereocenter record is not usable"),
            Self::Unbalanced { step } => write!(f, "step {step} does not balance"),
            Self::StepFormula { step, source } => write!(f, "step {step} delta: {source}"),
            Self::Conjugate { acid } => write!(f, "{acid} is not one deprotonation from its ion"),
            _ => Ok(()),
        }
    }
}

impl fmt::Display for CatalogError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Formula { id, source } => write!(f, "{id} formula: {source}"),
            Self::Missing(id) => write!(f, "missing substance {id}"),
            Self::DuplicateId(id) => write!(f, "duplicate substance {id}"),
            Self::NitrogenCount {
                id,
                sites,
                formula_n,
            } => {
                write!(
                    f,
                    "{id} has {sites} nitrogen sites and formula N {formula_n}"
                )
            }
            Self::OxygenShort { id, oxygen, bound } => {
                write!(f, "{id} has oxygen {oxygen}, below bound {bound}")
            }
            Self::DuplicateAlias {
                alias,
                first,
                second,
            } => {
                write!(f, "alias {alias} is used by {first} and {second}")
            }
            Self::NameNotAliased(id) => write!(f, "{id} does not alias its canonical name"),
            _ => self.fmt_structure_error(f),
        }
    }
}

impl std::error::Error for CatalogError {}

/// Recorded tetrahedral stereocenters. `NotRecorded` is not a claim of zero.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Stereo {
    /// No tetrahedral stereocenter.
    Achiral,
    /// A counted set of tetrahedral centers. Configuration is the biological one when set.
    Counted {
        /// Number of tetrahedral stereocenters.
        centers: u8,
        /// `R` or `S` when a single biological configuration is recorded.
        biological_configuration: Option<&'static str>,
    },
    /// Stereochemistry is not recorded.
    NotRecorded,
}

/// Whether the formula is a free molecule, a polymer repeat, or a radical.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Occurrence {
    /// A free molecule or ion.
    FreeMolecule,
    /// A polymer repeat, not a free molecule.
    RepeatUnit,
    /// An open-shell species.
    Radical,
}

/// Rings used to check the monoamine skeleton. Catechol implies phenyl.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Rings {
    /// Benzene ring, including phenols and catechols.
    pub phenyl: bool,
    /// 1,2-Dihydroxybenzene.
    pub catechol: bool,
    /// Indole.
    pub indole: bool,
    /// Imidazole.
    pub imidazole: bool,
}

impl Rings {
    /// Total number of independent cycles in this ring system.
    /// Phenyl = 1, Catechol = 1, Imidazole = 1, Indole = 2 (bicyclic fused).
    pub const fn ring_count(self) -> usize {
        let mut count = 0;
        if self.phenyl || self.catechol {
            count += 1;
        }
        if self.indole {
            count += 2;
        }
        if self.imidazole {
            count += 1;
        }
        count
    }
}

/// One defined chemical species.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Substance {
    /// Id.
    pub id: SubstanceId,
    /// Canonical name.
    pub name: &'static str,
    /// Lookup names, including the canonical name.
    pub aliases: &'static [&'static str],
    /// Element counts.
    pub formula: Formula,
    /// Net charge of this species.
    pub charge: i8,
    /// One entry per nitrogen atom.
    pub nitrogens: Vec<NitrogenRole>,
    /// Carboxyl groups.
    pub carboxyl_count: u8,
    /// Sulfonic acid groups.
    pub sulfonic_count: u8,
    /// Tetrahedral stereocenters.
    pub stereo: Stereo,
    /// Set only for arylethylamine monoamines.
    pub family: Option<BiogenicAmineFamily>,
    /// Ring flags.
    pub rings: Rings,
    /// Arylethylamine skeleton, with no carboxyl carbon in that chain.
    pub arylethylamine: bool,
    /// Open-shell species. Nitric oxide is the only one here.
    pub open_shell: bool,
    /// Free molecule, repeat unit, or radical.
    pub occurrence: Occurrence,
}

impl Substance {
    /// Aliphatic amine nitrogens.
    pub fn aliphatic_amine_count(&self) -> usize {
        self.nitrogens
            .iter()
            .filter(|role| matches!(role, NitrogenRole::AliphaticAmine(_)))
            .count()
    }

    /// The degree when there is exactly one aliphatic amine.
    pub fn sole_aliphatic_degree(&self) -> Option<AmineDegree> {
        let mut found = None;
        for role in &self.nitrogens {
            if let NitrogenRole::AliphaticAmine(degree) = role {
                if found.is_some() {
                    return None;
                }
                found = Some(*degree);
            }
        }
        found
    }

    /// At least one aliphatic or exocyclic aryl amine.
    pub fn is_amine(&self) -> bool {
        self.nitrogens.iter().any(|role| {
            matches!(
                role,
                NitrogenRole::AliphaticAmine(_) | NitrogenRole::ExocyclicArylAmine(_)
            )
        })
    }

    /// Arylethylamine with one aliphatic amine, a recorded ring, and no carboxyl.
    pub fn is_monoamine(&self) -> bool {
        self.arylethylamine
            && self.aliphatic_amine_count() == 1
            && self.carboxyl_count == 0
            && (self.rings.phenyl || self.rings.indole || self.rings.imidazole)
    }

    /// Aliphatic amine plus carboxyl. Taurine is not an amino acid.
    pub fn is_amino_acid(&self) -> bool {
        self.aliphatic_amine_count() >= 1 && self.carboxyl_count >= 1
    }

    /// Number of independent rings / cycles in this substance skeleton.
    pub const fn ring_count(&self) -> usize {
        self.rings.ring_count()
    }
}

impl AmineClass {
    /// Whether `substance` is an amine.
    pub fn contains(substance: &Substance) -> bool {
        substance.is_amine()
    }

    /// Amines in `library`, in id order.
    pub fn members(library: &Library) -> Vec<&Substance> {
        library
            .substances()
            .iter()
            .filter(|s| s.is_amine())
            .collect()
    }
}

impl MonoamineClass {
    /// Whether `substance` is a monoamine under the arylethylamine rule.
    pub fn contains(substance: &Substance) -> bool {
        substance.is_monoamine()
    }

    /// Monoamines in `library`, in id order.
    pub fn members(library: &Library) -> Vec<&Substance> {
        library
            .substances()
            .iter()
            .filter(|s| s.is_monoamine())
            .collect()
    }
}

impl AminoAcidClass {
    /// Whether `substance` is an amino acid.
    pub fn contains(substance: &Substance) -> bool {
        substance.is_amino_acid()
    }

    /// Amino acids in `library`, in id order.
    pub fn members(library: &Library) -> Vec<&Substance> {
        library
            .substances()
            .iter()
            .filter(|s| s.is_amino_acid())
            .collect()
    }
}

/// Lowercase, trimmed, with `_` written as `-` and internal whitespace collapsed.
pub fn normalize_alias(raw: &str) -> String {
    let mut out = String::new();
    let mut spaced = false;
    for ch in raw.trim().chars() {
        if ch.is_whitespace() {
            if !out.is_empty() {
                spaced = true;
            }
            continue;
        }
        if spaced {
            out.push(' ');
            spaced = false;
        }
        let ch = if ch == '_' { '-' } else { ch };
        out.extend(ch.to_lowercase());
    }
    out
}

/// The defined catalog, or the first consistency error.
pub fn library() -> Result<&'static Library, &'static CatalogError> {
    static LIB: OnceLock<Result<Library, CatalogError>> = OnceLock::new();
    match LIB.get_or_init(build_library) {
        Ok(lib) => Ok(lib),
        Err(err) => Err(err),
    }
}

/// Catalog handle.
#[derive(Debug)]
pub struct Library {
    substances: Vec<Substance>,
    index: HashMap<SubstanceId, usize>,
    aliases: HashMap<String, SubstanceId>,
}

impl Library {
    /// Fence for these records.
    pub const AUTHORITY_FENCE: &'static str =
        "AuthorityEffect None; definitional records; not PROVED; not GlobalGreen.";

    /// Substances in id order.
    pub fn substances(&self) -> &[Substance] {
        &self.substances
    }

    /// One substance.
    pub fn get(&self, id: SubstanceId) -> Option<&Substance> {
        self.index.get(&id).map(|slot| &self.substances[*slot])
    }

    /// Alias lookup. Unknown names return `None`.
    pub fn find_alias(&self, alias: &str) -> Option<&Substance> {
        let id = self.aliases.get(&normalize_alias(alias))?;
        self.get(*id)
    }
}

const PRI: NitrogenRole = NitrogenRole::AliphaticAmine(AmineDegree::Primary);
const SEC: NitrogenRole = NitrogenRole::AliphaticAmine(AmineDegree::Secondary);
const TER: NitrogenRole = NitrogenRole::AliphaticAmine(AmineDegree::Tertiary);
const ARY: NitrogenRole = NitrogenRole::ExocyclicArylAmine(AmineDegree::Primary);
const AMD: NitrogenRole = NitrogenRole::Amide;
const RING: NitrogenRole = NitrogenRole::AromaticRing;
const QUAT: NitrogenRole = NitrogenRole::QuaternaryAmmonium;
const INORG: NitrogenRole = NitrogenRole::Inorganic;

const ACHIRAL: Stereo = Stereo::Achiral;
const UNRECORDED: Stereo = Stereo::NotRecorded;
const S1: Stereo = Stereo::Counted {
    centers: 1,
    biological_configuration: Some("S"),
};
const R1: Stereo = Stereo::Counted {
    centers: 1,
    biological_configuration: Some("R"),
};
const CENTER: Stereo = Stereo::Counted {
    centers: 1,
    biological_configuration: None,
};

const NO_RING: Rings = Rings {
    phenyl: false,
    catechol: false,
    indole: false,
    imidazole: false,
};
const PHENYL: Rings = Rings {
    phenyl: true,
    catechol: false,
    indole: false,
    imidazole: false,
};
const CATECHOL: Rings = Rings {
    phenyl: true,
    catechol: true,
    indole: false,
    imidazole: false,
};
const INDOLE: Rings = Rings {
    phenyl: false,
    catechol: false,
    indole: true,
    imidazole: false,
};
const IMIDAZOLE: Rings = Rings {
    phenyl: false,
    catechol: false,
    indole: false,
    imidazole: true,
};

const FREE: Occurrence = Occurrence::FreeMolecule;
const UNIT: Occurrence = Occurrence::RepeatUnit;
const RADICAL: Occurrence = Occurrence::Radical;

struct Row {
    id: SubstanceId,
    aliases: &'static [&'static str],
    counts: &'static [(Element, u32)],
    charge: i8,
    nitrogens: &'static [NitrogenRole],
    carboxyl: u8,
    sulfonic: u8,
    stereo: Stereo,
    family: Option<BiogenicAmineFamily>,
    rings: Rings,
    arylethylamine: bool,
    open_shell: bool,
    occurrence: Occurrence,
}

fn rows() -> &'static [Row] {
    use BiogenicAmineFamily::*;
    &[
        Row {
            id: SubstanceId::Dopamine,
            aliases: &["dopamine", "dopa-amine", "dopa amine"],
            counts: &[
                (Element::C, 8),
                (Element::H, 11),
                (Element::N, 1),
                (Element::O, 2),
            ],
            charge: 0,
            nitrogens: &[PRI],
            carboxyl: 0,
            sulfonic: 0,
            stereo: ACHIRAL,
            family: Some(Catecholamine),
            rings: CATECHOL,
            arylethylamine: true,
            open_shell: false,
            occurrence: FREE,
        },
        Row {
            id: SubstanceId::Norepinephrine,
            aliases: &["norepinephrine", "noepinephrine", "noradrenaline"],
            counts: &[
                (Element::C, 8),
                (Element::H, 11),
                (Element::N, 1),
                (Element::O, 3),
            ],
            charge: 0,
            nitrogens: &[PRI],
            carboxyl: 0,
            sulfonic: 0,
            stereo: R1,
            family: Some(Catecholamine),
            rings: CATECHOL,
            arylethylamine: true,
            open_shell: false,
            occurrence: FREE,
        },
        Row {
            id: SubstanceId::Epinephrine,
            aliases: &["epinephrine", "adrenaline"],
            counts: &[
                (Element::C, 9),
                (Element::H, 13),
                (Element::N, 1),
                (Element::O, 3),
            ],
            charge: 0,
            nitrogens: &[SEC],
            carboxyl: 0,
            sulfonic: 0,
            stereo: R1,
            family: Some(Catecholamine),
            rings: CATECHOL,
            arylethylamine: true,
            open_shell: false,
            occurrence: FREE,
        },
        Row {
            id: SubstanceId::Serotonin,
            aliases: &["serotonin", "5-hydroxytryptamine", "5-ht"],
            counts: &[
                (Element::C, 10),
                (Element::H, 12),
                (Element::N, 2),
                (Element::O, 1),
            ],
            charge: 0,
            nitrogens: &[PRI, RING],
            carboxyl: 0,
            sulfonic: 0,
            stereo: ACHIRAL,
            family: Some(Indolamine),
            rings: INDOLE,
            arylethylamine: true,
            open_shell: false,
            occurrence: FREE,
        },
        Row {
            id: SubstanceId::Histamine,
            aliases: &["histamine"],
            counts: &[(Element::C, 5), (Element::H, 9), (Element::N, 3)],
            charge: 0,
            nitrogens: &[PRI, RING, RING],
            carboxyl: 0,
            sulfonic: 0,
            stereo: ACHIRAL,
            family: Some(ImidazoleAmine),
            rings: IMIDAZOLE,
            arylethylamine: true,
            open_shell: false,
            occurrence: FREE,
        },
        Row {
            id: SubstanceId::Gaba,
            aliases: &["GABA", "gamma-aminobutyric acid", "4-aminobutanoic acid"],
            counts: &[
                (Element::C, 4),
                (Element::H, 9),
                (Element::N, 1),
                (Element::O, 2),
            ],
            charge: 0,
            nitrogens: &[PRI],
            carboxyl: 1,
            sulfonic: 0,
            stereo: ACHIRAL,
            family: None,
            rings: NO_RING,
            arylethylamine: false,
            open_shell: false,
            occurrence: FREE,
        },
        Row {
            id: SubstanceId::Glutamate,
            aliases: &["glutamate", "L-glutamate"],
            counts: &[
                (Element::C, 5),
                (Element::H, 8),
                (Element::N, 1),
                (Element::O, 4),
            ],
            charge: -1,
            nitrogens: &[PRI],
            carboxyl: 2,
            sulfonic: 0,
            stereo: S1,
            family: None,
            rings: NO_RING,
            arylethylamine: false,
            open_shell: false,
            occurrence: FREE,
        },
        Row {
            id: SubstanceId::GlutamicAcid,
            aliases: &["glutamic acid", "L-glutamic acid"],
            counts: &[
                (Element::C, 5),
                (Element::H, 9),
                (Element::N, 1),
                (Element::O, 4),
            ],
            charge: 0,
            nitrogens: &[PRI],
            carboxyl: 2,
            sulfonic: 0,
            stereo: S1,
            family: None,
            rings: NO_RING,
            arylethylamine: false,
            open_shell: false,
            occurrence: FREE,
        },
        Row {
            id: SubstanceId::Glycine,
            aliases: &["glycine"],
            counts: &[
                (Element::C, 2),
                (Element::H, 5),
                (Element::N, 1),
                (Element::O, 2),
            ],
            charge: 0,
            nitrogens: &[PRI],
            carboxyl: 1,
            sulfonic: 0,
            stereo: ACHIRAL,
            family: None,
            rings: NO_RING,
            arylethylamine: false,
            open_shell: false,
            occurrence: FREE,
        },
        Row {
            id: SubstanceId::Aspartate,
            aliases: &["aspartate", "L-aspartate"],
            counts: &[
                (Element::C, 4),
                (Element::H, 6),
                (Element::N, 1),
                (Element::O, 4),
            ],
            charge: -1,
            nitrogens: &[PRI],
            carboxyl: 2,
            sulfonic: 0,
            stereo: S1,
            family: None,
            rings: NO_RING,
            arylethylamine: false,
            open_shell: false,
            occurrence: FREE,
        },
        Row {
            id: SubstanceId::AsparticAcid,
            aliases: &["aspartic acid", "L-aspartic acid"],
            counts: &[
                (Element::C, 4),
                (Element::H, 7),
                (Element::N, 1),
                (Element::O, 4),
            ],
            charge: 0,
            nitrogens: &[PRI],
            carboxyl: 2,
            sulfonic: 0,
            stereo: S1,
            family: None,
            rings: NO_RING,
            arylethylamine: false,
            open_shell: false,
            occurrence: FREE,
        },
        Row {
            id: SubstanceId::Acetylcholine,
            aliases: &["acetylcholine", "ACh"],
            counts: &[
                (Element::C, 7),
                (Element::H, 16),
                (Element::N, 1),
                (Element::O, 2),
            ],
            charge: 1,
            nitrogens: &[QUAT],
            carboxyl: 0,
            sulfonic: 0,
            stereo: ACHIRAL,
            family: None,
            rings: NO_RING,
            arylethylamine: false,
            open_shell: false,
            occurrence: FREE,
        },
        Row {
            id: SubstanceId::Choline,
            aliases: &["choline"],
            counts: &[
                (Element::C, 5),
                (Element::H, 14),
                (Element::N, 1),
                (Element::O, 1),
            ],
            charge: 1,
            nitrogens: &[QUAT],
            carboxyl: 0,
            sulfonic: 0,
            stereo: ACHIRAL,
            family: None,
            rings: NO_RING,
            arylethylamine: false,
            open_shell: false,
            occurrence: FREE,
        },
        Row {
            id: SubstanceId::Tyrosine,
            aliases: &["L-tyrosine", "tyrosine"],
            counts: &[
                (Element::C, 9),
                (Element::H, 11),
                (Element::N, 1),
                (Element::O, 3),
            ],
            charge: 0,
            nitrogens: &[PRI],
            carboxyl: 1,
            sulfonic: 0,
            stereo: S1,
            family: None,
            rings: PHENYL,
            arylethylamine: false,
            open_shell: false,
            occurrence: FREE,
        },
        Row {
            id: SubstanceId::LDopa,
            aliases: &["L-DOPA", "levodopa"],
            counts: &[
                (Element::C, 9),
                (Element::H, 11),
                (Element::N, 1),
                (Element::O, 4),
            ],
            charge: 0,
            nitrogens: &[PRI],
            carboxyl: 1,
            sulfonic: 0,
            stereo: S1,
            family: None,
            rings: CATECHOL,
            arylethylamine: false,
            open_shell: false,
            occurrence: FREE,
        },
        Row {
            id: SubstanceId::Tryptophan,
            aliases: &["L-tryptophan", "tryptophan"],
            counts: &[
                (Element::C, 11),
                (Element::H, 12),
                (Element::N, 2),
                (Element::O, 2),
            ],
            charge: 0,
            nitrogens: &[PRI, RING],
            carboxyl: 1,
            sulfonic: 0,
            stereo: S1,
            family: None,
            rings: INDOLE,
            arylethylamine: false,
            open_shell: false,
            occurrence: FREE,
        },
        Row {
            id: SubstanceId::FiveHydroxytryptophan,
            aliases: &["L-5-hydroxytryptophan", "5-hydroxytryptophan", "5-htp"],
            counts: &[
                (Element::C, 11),
                (Element::H, 12),
                (Element::N, 2),
                (Element::O, 3),
            ],
            charge: 0,
            nitrogens: &[PRI, RING],
            carboxyl: 1,
            sulfonic: 0,
            stereo: S1,
            family: None,
            rings: INDOLE,
            arylethylamine: false,
            open_shell: false,
            occurrence: FREE,
        },
        Row {
            id: SubstanceId::Histidine,
            aliases: &["L-histidine", "histidine"],
            counts: &[
                (Element::C, 6),
                (Element::H, 9),
                (Element::N, 3),
                (Element::O, 2),
            ],
            charge: 0,
            nitrogens: &[PRI, RING, RING],
            carboxyl: 1,
            sulfonic: 0,
            stereo: S1,
            family: None,
            rings: IMIDAZOLE,
            arylethylamine: false,
            open_shell: false,
            occurrence: FREE,
        },
        Row {
            id: SubstanceId::Phenethylamine,
            aliases: &["phenethylamine"],
            counts: &[(Element::C, 8), (Element::H, 11), (Element::N, 1)],
            charge: 0,
            nitrogens: &[PRI],
            carboxyl: 0,
            sulfonic: 0,
            stereo: ACHIRAL,
            family: Some(TraceAmine),
            rings: PHENYL,
            arylethylamine: true,
            open_shell: false,
            occurrence: FREE,
        },
        Row {
            id: SubstanceId::Tyramine,
            aliases: &["tyramine"],
            counts: &[
                (Element::C, 8),
                (Element::H, 11),
                (Element::N, 1),
                (Element::O, 1),
            ],
            charge: 0,
            nitrogens: &[PRI],
            carboxyl: 0,
            sulfonic: 0,
            stereo: ACHIRAL,
            family: Some(TraceAmine),
            rings: PHENYL,
            arylethylamine: true,
            open_shell: false,
            occurrence: FREE,
        },
        Row {
            id: SubstanceId::Tryptamine,
            aliases: &["tryptamine"],
            counts: &[(Element::C, 10), (Element::H, 12), (Element::N, 2)],
            charge: 0,
            nitrogens: &[PRI, RING],
            carboxyl: 0,
            sulfonic: 0,
            stereo: ACHIRAL,
            family: Some(TraceAmine),
            rings: INDOLE,
            arylethylamine: true,
            open_shell: false,
            occurrence: FREE,
        },
        Row {
            id: SubstanceId::Octopamine,
            aliases: &["octopamine"],
            counts: &[
                (Element::C, 8),
                (Element::H, 11),
                (Element::N, 1),
                (Element::O, 2),
            ],
            charge: 0,
            nitrogens: &[PRI],
            carboxyl: 0,
            sulfonic: 0,
            stereo: CENTER,
            family: Some(TraceAmine),
            rings: PHENYL,
            arylethylamine: true,
            open_shell: false,
            occurrence: FREE,
        },
        Row {
            id: SubstanceId::Melatonin,
            aliases: &["melatonin"],
            counts: &[
                (Element::C, 13),
                (Element::H, 16),
                (Element::N, 2),
                (Element::O, 2),
            ],
            charge: 0,
            nitrogens: &[AMD, RING],
            carboxyl: 0,
            sulfonic: 0,
            stereo: ACHIRAL,
            family: None,
            rings: INDOLE,
            arylethylamine: false,
            open_shell: false,
            occurrence: FREE,
        },
        Row {
            id: SubstanceId::NAcetylserotonin,
            aliases: &["N-acetylserotonin"],
            counts: &[
                (Element::C, 12),
                (Element::H, 14),
                (Element::N, 2),
                (Element::O, 2),
            ],
            charge: 0,
            nitrogens: &[AMD, RING],
            carboxyl: 0,
            sulfonic: 0,
            stereo: ACHIRAL,
            family: None,
            rings: INDOLE,
            arylethylamine: false,
            open_shell: false,
            occurrence: FREE,
        },
        Row {
            id: SubstanceId::Taurine,
            aliases: &["taurine"],
            counts: &[
                (Element::C, 2),
                (Element::H, 7),
                (Element::N, 1),
                (Element::O, 3),
                (Element::S, 1),
            ],
            charge: 0,
            nitrogens: &[PRI],
            carboxyl: 0,
            sulfonic: 1,
            stereo: ACHIRAL,
            family: None,
            rings: NO_RING,
            arylethylamine: false,
            open_shell: false,
            occurrence: FREE,
        },
        Row {
            id: SubstanceId::NitricOxide,
            aliases: &["nitric oxide", "NO"],
            counts: &[(Element::N, 1), (Element::O, 1)],
            charge: 0,
            nitrogens: &[INORG],
            carboxyl: 0,
            sulfonic: 0,
            stereo: ACHIRAL,
            family: None,
            rings: NO_RING,
            arylethylamine: false,
            open_shell: true,
            occurrence: RADICAL,
        },
        Row {
            id: SubstanceId::Adenosine,
            aliases: &["adenosine"],
            counts: &[
                (Element::C, 10),
                (Element::H, 13),
                (Element::N, 5),
                (Element::O, 4),
            ],
            charge: 0,
            nitrogens: &[ARY, RING, RING, RING, RING],
            carboxyl: 0,
            sulfonic: 0,
            stereo: UNRECORDED,
            family: None,
            rings: NO_RING,
            arylethylamine: false,
            open_shell: false,
            occurrence: FREE,
        },
        Row {
            id: SubstanceId::Anandamide,
            aliases: &["anandamide"],
            counts: &[
                (Element::C, 22),
                (Element::H, 37),
                (Element::N, 1),
                (Element::O, 2),
            ],
            charge: 0,
            nitrogens: &[AMD],
            carboxyl: 0,
            sulfonic: 0,
            stereo: UNRECORDED,
            family: None,
            rings: NO_RING,
            arylethylamine: false,
            open_shell: false,
            occurrence: FREE,
        },
        Row {
            id: SubstanceId::TwoArachidonoylglycerol,
            aliases: &["2-arachidonoylglycerol", "2-ag"],
            counts: &[(Element::C, 23), (Element::H, 38), (Element::O, 4)],
            charge: 0,
            nitrogens: &[],
            carboxyl: 0,
            sulfonic: 0,
            stereo: UNRECORDED,
            family: None,
            rings: NO_RING,
            arylethylamine: false,
            open_shell: false,
            occurrence: FREE,
        },
        Row {
            id: SubstanceId::AlphaSolanine,
            aliases: &["alpha-solanine", "α-solanine"],
            counts: &[
                (Element::C, 45),
                (Element::H, 73),
                (Element::N, 1),
                (Element::O, 15),
            ],
            charge: 0,
            nitrogens: &[TER],
            carboxyl: 0,
            sulfonic: 0,
            stereo: UNRECORDED,
            family: None,
            rings: NO_RING,
            arylethylamine: false,
            open_shell: false,
            occurrence: FREE,
        },
        Row {
            id: SubstanceId::Glucose,
            aliases: &["D-glucose", "glucose"],
            counts: &[(Element::C, 6), (Element::H, 12), (Element::O, 6)],
            charge: 0,
            nitrogens: &[],
            carboxyl: 0,
            sulfonic: 0,
            stereo: UNRECORDED,
            family: None,
            rings: NO_RING,
            arylethylamine: false,
            open_shell: false,
            occurrence: FREE,
        },
        Row {
            id: SubstanceId::StarchRepeatUnit,
            aliases: &["starch repeat unit"],
            counts: &[(Element::C, 6), (Element::H, 10), (Element::O, 5)],
            charge: 0,
            nitrogens: &[],
            carboxyl: 0,
            sulfonic: 0,
            stereo: UNRECORDED,
            family: None,
            rings: NO_RING,
            arylethylamine: false,
            open_shell: false,
            occurrence: UNIT,
        },
    ]
}

fn finish(row: &Row) -> Result<Substance, CatalogError> {
    let formula = Formula::try_from_counts(row.counts)
        .map_err(|source| CatalogError::Formula { id: row.id, source })?;
    let substance = Substance {
        id: row.id,
        name: row.id.canonical_name(),
        aliases: row.aliases,
        formula,
        charge: row.charge,
        nitrogens: row.nitrogens.to_vec(),
        carboxyl_count: row.carboxyl,
        sulfonic_count: row.sulfonic,
        stereo: row.stereo,
        family: row.family,
        rings: row.rings,
        arylethylamine: row.arylethylamine,
        open_shell: row.open_shell,
        occurrence: row.occurrence,
    };
    validate_substance(&substance)?;
    Ok(substance)
}

fn validate_counts_and_arylethylamine(substance: &Substance) -> Result<(), CatalogError> {
    let id = substance.id;
    let formula_n = substance.formula.count(Element::N);
    if substance.nitrogens.len() as u32 != formula_n {
        return Err(CatalogError::NitrogenCount {
            id,
            sites: substance.nitrogens.len(),
            formula_n,
        });
    }
    let bound = 2 * u32::from(substance.carboxyl_count) + 3 * u32::from(substance.sulfonic_count);
    let oxygen = substance.formula.count(Element::O);
    if oxygen < bound {
        return Err(CatalogError::OxygenShort { id, oxygen, bound });
    }
    if substance.arylethylamine && !has_valid_arylethylamine_sites(substance) {
        return Err(CatalogError::Arylethylamine(id));
    }
    Ok(())
}

fn has_valid_arylethylamine_sites(substance: &Substance) -> bool {
    let ringed = substance.rings.phenyl || substance.rings.indole || substance.rings.imidazole;
    ringed
        && substance.aliphatic_amine_count() == 1
        && substance.carboxyl_count == 0
        && substance.sulfonic_count == 0
}

fn validate_rings(substance: &Substance) -> Result<(), CatalogError> {
    let id = substance.id;
    if substance.rings.catechol && !substance.rings.phenyl {
        return Err(CatalogError::Ring(id));
    }
    let ring_classes = [
        substance.rings.phenyl,
        substance.rings.indole,
        substance.rings.imidazole,
    ]
    .into_iter()
    .filter(|flag| *flag)
    .count();
    if ring_classes > 1 {
        return Err(CatalogError::Ring(id));
    }
    Ok(())
}

fn is_trace_amine_ring(rings: Rings) -> bool {
    !rings.catechol && !rings.imidazole
}

fn validate_family(substance: &Substance) -> Result<(), CatalogError> {
    let monoamine = substance.is_monoamine();
    let family_ok = match substance.family {
        Some(BiogenicAmineFamily::Catecholamine) => monoamine && substance.rings.catechol,
        Some(BiogenicAmineFamily::Indolamine) => monoamine && substance.rings.indole,
        Some(BiogenicAmineFamily::ImidazoleAmine) => monoamine && substance.rings.imidazole,
        Some(BiogenicAmineFamily::TraceAmine) => monoamine && is_trace_amine_ring(substance.rings),
        None => !monoamine,
    };
    if !family_ok {
        return Err(CatalogError::Family(substance.id));
    }
    Ok(())
}

fn validate_shell_and_charge(substance: &Substance) -> Result<(), CatalogError> {
    let id = substance.id;
    let inorganic = substance
        .nitrogens
        .iter()
        .filter(|role| matches!(role, NitrogenRole::Inorganic))
        .count();
    let open_ok = if substance.open_shell {
        substance.occurrence == Occurrence::Radical && inorganic == 1 && !substance.is_amine()
    } else {
        substance.occurrence != Occurrence::Radical && inorganic == 0
    };
    if !open_ok {
        return Err(CatalogError::OpenShell(id));
    }
    let quaternary = substance
        .nitrogens
        .iter()
        .any(|role| matches!(role, NitrogenRole::QuaternaryAmmonium));
    if quaternary && substance.charge != 1 {
        return Err(CatalogError::QuaternaryCharge(id));
    }
    Ok(())
}

fn validate_stereo(substance: &Substance) -> Result<(), CatalogError> {
    let id = substance.id;
    if let Stereo::Counted {
        centers,
        biological_configuration,
    } = substance.stereo
    {
        if centers == 0 {
            return Err(CatalogError::Stereo(id));
        }
        if let Some(configuration) = biological_configuration {
            if configuration != "R" && configuration != "S" {
                return Err(CatalogError::Stereo(id));
            }
        }
    }
    Ok(())
}

fn validate_substance(substance: &Substance) -> Result<(), CatalogError> {
    validate_counts_and_arylethylamine(substance)?;
    validate_rings(substance)?;
    validate_family(substance)?;
    validate_shell_and_charge(substance)?;
    validate_stereo(substance)
}

fn collect_ordered_substances() -> Result<(Vec<Substance>, HashMap<SubstanceId, usize>), CatalogError> {
    let mut built: HashMap<SubstanceId, Substance> = HashMap::new();
    for row in rows() {
        let substance = finish(row)?;
        if built.insert(substance.id, substance).is_some() {
            return Err(CatalogError::DuplicateId(row.id));
        }
    }
    let mut substances = Vec::new();
    let mut index = HashMap::new();
    for id in SubstanceId::all() {
        let substance = built.remove(id).ok_or(CatalogError::Missing(*id))?;
        index.insert(*id, substances.len());
        substances.push(substance);
    }
    Ok((substances, index))
}

fn register_substance_aliases(
    substance: &Substance,
    aliases: &mut HashMap<String, SubstanceId>,
) -> Result<(), CatalogError> {
    let mut named = false;
    let canonical = normalize_alias(substance.name);
    for alias in substance.aliases {
        let key = normalize_alias(alias);
        if key.is_empty() {
            return Err(CatalogError::NameNotAliased(substance.id));
        }
        if key == canonical {
            named = true;
        }
        if let Some(first) = aliases.insert(key.clone(), substance.id) {
            return Err(CatalogError::DuplicateAlias {
                alias: key,
                first,
                second: substance.id,
            });
        }
    }
    if !named {
        return Err(CatalogError::NameNotAliased(substance.id));
    }
    Ok(())
}

fn lookup_substance<'a>(
    substances: &'a [Substance],
    index: &HashMap<SubstanceId, usize>,
    id: SubstanceId,
) -> Result<&'a Substance, CatalogError> {
    let pos = *index.get(&id).ok_or(CatalogError::Missing(id))?;
    substances.get(pos).ok_or(CatalogError::Missing(id))
}

fn verify_step_balances(
    substances: &[Substance],
    index: &HashMap<SubstanceId, usize>,
) -> Result<(), CatalogError> {
    for step in relation::steps() {
        let from = lookup_substance(substances, index, step.from)?;
        let to = lookup_substance(substances, index, step.to)?;
        match relation::balances(from, to, step.kind) {
            Ok(true) => {}
            Ok(false) => return Err(CatalogError::Unbalanced { step: step.name }),
            Err(source) => {
                return Err(CatalogError::StepFormula {
                    step: step.name,
                    source,
                })
            }
        }
    }
    Ok(())
}

fn verify_conjugate_pairs(
    substances: &[Substance],
    index: &HashMap<SubstanceId, usize>,
) -> Result<(), CatalogError> {
    for pair in relation::conjugates() {
        let acid = lookup_substance(substances, index, pair.acid)?;
        let base = lookup_substance(substances, index, pair.base)?;
        if !relation::is_single_deprotonation(acid, base) {
            return Err(CatalogError::Conjugate { acid: pair.acid });
        }
    }
    Ok(())
}

fn build_library() -> Result<Library, CatalogError> {
    let (substances, index) = collect_ordered_substances()?;
    let mut aliases: HashMap<String, SubstanceId> = HashMap::new();
    for substance in &substances {
        register_substance_aliases(substance, &mut aliases)?;
    }
    verify_step_balances(&substances, &index)?;
    verify_conjugate_pairs(&substances, &index)?;
    Ok(Library {
        substances,
        index,
        aliases,
    })
}

// Origin: code/rust/src/sciences/chemistry/src/substance.rs
// Claim: urn:omega:crates_rs:omega-chemistry:substance:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    fn lib() -> &'static Library {
        library().unwrap_or_else(|err| panic!("{err}"))
    }

    fn element_from_symbol(symbol: &str) -> Element {
        match symbol {
            "H" => Element::H,
            "C" => Element::C,
            "N" => Element::N,
            "O" => Element::O,
            "S" => Element::S,
            other => panic!("unknown symbol {other}"),
        }
    }

    fn parse_hill_mass(hill: &str) -> u32 {
        let bytes = hill.as_bytes();
        let mut index = 0;
        let mut mass = 0u32;
        while index < bytes.len() {
            let start = index;
            index += 1;
            if index < bytes.len() && bytes[index].is_ascii_lowercase() {
                index += 1;
            }
            let symbol = std::str::from_utf8(&bytes[start..index]).unwrap();
            let element = element_from_symbol(symbol);
            let count_start = index;
            while index < bytes.len() && bytes[index].is_ascii_digit() {
                index += 1;
            }
            let count = if count_start == index {
                1
            } else {
                std::str::from_utf8(&bytes[count_start..index])
                    .unwrap()
                    .parse::<u32>()
                    .unwrap()
            };
            mass += element.nominal_mass_number() * count;
        }
        mass
    }

    fn expect(id: SubstanceId, hill: &str, mass: u32, charge: i8) {
        let substance = lib().get(id).unwrap();
        assert_eq!(substance.formula.hill(), hill, "{id}");
        assert_eq!(parse_hill_mass(hill), mass, "{hill}");
        assert_eq!(substance.formula.nominal_mass().unwrap(), mass, "{id}");
        assert_eq!(substance.charge, charge, "{id}");
    }

    #[test]
    fn formulas_match_hand_counted_nominal_masses() {
        expect(SubstanceId::Dopamine, "C8H11NO2", 153, 0);
        expect(SubstanceId::Norepinephrine, "C8H11NO3", 169, 0);
        expect(SubstanceId::Epinephrine, "C9H13NO3", 183, 0);
        expect(SubstanceId::Serotonin, "C10H12N2O", 176, 0);
        expect(SubstanceId::Histamine, "C5H9N3", 111, 0);
        expect(SubstanceId::Gaba, "C4H9NO2", 103, 0);
        expect(SubstanceId::Glutamate, "C5H8NO4", 146, -1);
        expect(SubstanceId::GlutamicAcid, "C5H9NO4", 147, 0);
        expect(SubstanceId::Glycine, "C2H5NO2", 75, 0);
        expect(SubstanceId::Aspartate, "C4H6NO4", 132, -1);
        expect(SubstanceId::AsparticAcid, "C4H7NO4", 133, 0);
        expect(SubstanceId::Acetylcholine, "C7H16NO2", 146, 1);
        expect(SubstanceId::Choline, "C5H14NO", 104, 1);
        expect(SubstanceId::Tyrosine, "C9H11NO3", 181, 0);
        expect(SubstanceId::LDopa, "C9H11NO4", 197, 0);
        expect(SubstanceId::Tryptophan, "C11H12N2O2", 204, 0);
        expect(SubstanceId::FiveHydroxytryptophan, "C11H12N2O3", 220, 0);
        expect(SubstanceId::Histidine, "C6H9N3O2", 155, 0);
        expect(SubstanceId::Phenethylamine, "C8H11N", 121, 0);
        expect(SubstanceId::Tyramine, "C8H11NO", 137, 0);
        expect(SubstanceId::Tryptamine, "C10H12N2", 160, 0);
        expect(SubstanceId::Octopamine, "C8H11NO2", 153, 0);
        expect(SubstanceId::Melatonin, "C13H16N2O2", 232, 0);
        expect(SubstanceId::NAcetylserotonin, "C12H14N2O2", 218, 0);
        expect(SubstanceId::Taurine, "C2H7NO3S", 125, 0);
        expect(SubstanceId::NitricOxide, "NO", 30, 0);
        expect(SubstanceId::Adenosine, "C10H13N5O4", 267, 0);
        expect(SubstanceId::Anandamide, "C22H37NO2", 347, 0);
        expect(SubstanceId::TwoArachidonoylglycerol, "C23H38O4", 378, 0);
        expect(SubstanceId::AlphaSolanine, "C45H73NO15", 867, 0);
        expect(SubstanceId::Glucose, "C6H12O6", 180, 0);
        expect(SubstanceId::StarchRepeatUnit, "C6H10O5", 162, 0);
        assert_eq!(lib().substances().len(), SubstanceId::all().len());
    }

    #[test]
    fn classes_separate_amines_monoamines_and_amino_acids() {
        let library = lib();
        let monoamines: Vec<SubstanceId> = MonoamineClass::members(library)
            .into_iter()
            .map(|s| s.id)
            .collect();
        assert_eq!(
            monoamines,
            vec![
                SubstanceId::Dopamine,
                SubstanceId::Norepinephrine,
                SubstanceId::Epinephrine,
                SubstanceId::Serotonin,
                SubstanceId::Histamine,
                SubstanceId::Phenethylamine,
                SubstanceId::Tyramine,
                SubstanceId::Tryptamine,
                SubstanceId::Octopamine,
            ]
        );
        let amino_acids: Vec<SubstanceId> = AminoAcidClass::members(library)
            .into_iter()
            .map(|s| s.id)
            .collect();
        assert_eq!(
            amino_acids,
            vec![
                SubstanceId::Gaba,
                SubstanceId::Glutamate,
                SubstanceId::GlutamicAcid,
                SubstanceId::Glycine,
                SubstanceId::Aspartate,
                SubstanceId::AsparticAcid,
                SubstanceId::Tyrosine,
                SubstanceId::LDopa,
                SubstanceId::Tryptophan,
                SubstanceId::FiveHydroxytryptophan,
                SubstanceId::Histidine,
            ]
        );
        let not_amines = [
            SubstanceId::Acetylcholine,
            SubstanceId::Choline,
            SubstanceId::Melatonin,
            SubstanceId::NAcetylserotonin,
            SubstanceId::NitricOxide,
            SubstanceId::Anandamide,
            SubstanceId::TwoArachidonoylglycerol,
            SubstanceId::Glucose,
            SubstanceId::StarchRepeatUnit,
        ];
        for id in not_amines {
            let substance = library.get(id).unwrap();
            assert!(!AmineClass::contains(substance), "{id}");
            assert!(!substance.is_monoamine(), "{id}");
        }
        let gaba = library.get(SubstanceId::Gaba).unwrap();
        let glutamate = library.get(SubstanceId::Glutamate).unwrap();
        let solanine = library.get(SubstanceId::AlphaSolanine).unwrap();
        let adenosine = library.get(SubstanceId::Adenosine).unwrap();
        let dopa = library.get(SubstanceId::LDopa).unwrap();
        assert!(gaba.is_amine() && gaba.is_amino_acid() && !gaba.is_monoamine());
        assert!(glutamate.is_amine() && !glutamate.is_monoamine());
        assert_eq!(
            solanine.sole_aliphatic_degree(),
            Some(AmineDegree::Tertiary)
        );
        assert!(solanine.is_amine() && !solanine.is_monoamine());
        assert!(adenosine.is_amine() && !adenosine.is_monoamine() && !adenosine.is_amino_acid());
        assert!(dopa.rings.catechol && dopa.is_amino_acid() && !dopa.is_monoamine());
        assert!(dopa.family.is_none());
        assert_eq!(
            library.get(SubstanceId::Dopamine).unwrap().family,
            Some(BiogenicAmineFamily::Catecholamine)
        );
    }

    #[test]
    fn aliases_resolve_user_spellings_and_refuse_class_names() {
        let library = lib();
        assert_eq!(
            library.find_alias("dopa-amine").unwrap().id,
            SubstanceId::Dopamine
        );
        assert_eq!(
            library.find_alias("dopa amine").unwrap().id,
            SubstanceId::Dopamine
        );
        assert_eq!(
            library.find_alias("dopa_amine").unwrap().id,
            SubstanceId::Dopamine
        );
        assert_eq!(
            library.find_alias("noepinephrine").unwrap().id,
            SubstanceId::Norepinephrine
        );
        assert_eq!(
            library.find_alias("noradrenaline").unwrap().id,
            SubstanceId::Norepinephrine
        );
        assert_eq!(
            library.find_alias("5-HT").unwrap().id,
            SubstanceId::Serotonin
        );
        assert_eq!(library.find_alias("GABA").unwrap().id, SubstanceId::Gaba);
        assert_eq!(
            library.find_alias("glutamate").unwrap().id,
            SubstanceId::Glutamate
        );
        assert_eq!(
            library.find_alias("glutamic acid").unwrap().id,
            SubstanceId::GlutamicAcid
        );
        assert!(library.find_alias("potato").is_none());
        assert!(library.find_alias("amine").is_none());
        assert!(library.find_alias("monoamine").is_none());
        assert!(Library::AUTHORITY_FENCE.contains("AuthorityEffect None"));
        assert_eq!(
            library
                .get(SubstanceId::StarchRepeatUnit)
                .unwrap()
                .occurrence,
            Occurrence::RepeatUnit
        );
        assert!(library.get(SubstanceId::NitricOxide).unwrap().open_shell);
        match library.get(SubstanceId::Norepinephrine).unwrap().stereo {
            Stereo::Counted {
                centers: 1,
                biological_configuration: Some("R"),
            } => {}
            other => panic!("norepinephrine stereo {other:?}"),
        }
        match library.get(SubstanceId::Octopamine).unwrap().stereo {
            Stereo::Counted {
                centers: 1,
                biological_configuration: None,
            } => {}
            other => panic!("octopamine stereo {other:?}"),
        }
    }
}
