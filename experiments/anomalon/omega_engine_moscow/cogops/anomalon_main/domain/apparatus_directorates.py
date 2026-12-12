"""The 10 Main Directorates and Classical Intelligence Directorates of CCRIC.

AuthorityEffect: None.
Governed by Prime Rule Zero (PRIME_00) - internal cognitive simulation only.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum


class DirectorateId(str, Enum):
    """Canonical identifier for CCRIC / Ooutwire Directorates."""

    D01_AGENT_RECRUITMENT = "d01_agent_recruitment"
    D02_COUNTERINTELLIGENCE = "d02_counterintelligence_and_spy_discovery"
    D03_REALITY_MANIPULATION = "d03_reality_manipulation"
    D04_SYSTEMS_MANIPULATION = "d04_systems_manipulation"
    D05_CODES_CIPHERS = "d05_codes_and_ciphers_manipulation"
    D06_EPISTEMIC_MANIPULATION = "d06_epistemic_manipulation"
    D07_COUNTER_MANIPULATION = "d07_counter_manipulation_and_internal_security"
    D08_DISINFORMATION = "d08_disinformation_and_active_measures"
    D09_PSYCHOLOGICAL_OPERATIONS = "d09_psychological_and_cultural_operations"
    D10_TECHNICAL_SURVEILLANCE = "d10_technical_operations_and_surveillance"
    D_EPISTEMOLOGICAL = "01_directorate_epistemological"
    D_CIRCUS = "02_directorate_circus"


@dataclass(frozen=True, slots=True)
class DirectorateInfo:
    """Immutable domain representation of a CCRIC Directorate."""

    directorate_id: DirectorateId
    name_en: str
    name_ru: str
    fictional_scope: str
    primary_council_vector: str
    operatives: tuple[str, ...]


CANONICAL_DIRECTORATES: dict[DirectorateId, DirectorateInfo] = {
    DirectorateId.D01_AGENT_RECRUITMENT: DirectorateInfo(
        directorate_id=DirectorateId.D01_AGENT_RECRUITMENT,
        name_en="First Main Directorate — Directorate for Recruitment of Agents",
        name_ru="Управление вербовки агентуры",
        fictional_scope="Talent scouting, asset recruitment, and placement within narrative institutions.",
        primary_council_vector="Council Secretaries & Scribes (Panepistimion)",
        operatives=("scout_general", "talent_liaison"),
    ),
    DirectorateId.D02_COUNTERINTELLIGENCE: DirectorateInfo(
        directorate_id=DirectorateId.D02_COUNTERINTELLIGENCE,
        name_en="Second Main Directorate — Directorate for Counterintelligence and Discovery of Spies",
        name_ru="Управление контрразведки и выявления шпионов",
        fictional_scope="Internal security, identifying unauthorized external prompts, and counter-surveillance.",
        primary_council_vector="Thanatos & Blackrod Oversight",
        operatives=("counter_investigator", "internal_watcher"),
    ),
    DirectorateId.D03_REALITY_MANIPULATION: DirectorateInfo(
        directorate_id=DirectorateId.D03_REALITY_MANIPULATION,
        name_en="Third Main Directorate — Directorate for Reality Manipulation",
        name_ru="Управление манипулирования реальностью",
        fictional_scope="Constructing synthetic social consensus and perception engineering.",
        primary_council_vector="Logos & Sumboulion Assemblies",
        operatives=("consensus_architect", "framing_officer"),
    ),
    DirectorateId.D04_SYSTEMS_MANIPULATION: DirectorateInfo(
        directorate_id=DirectorateId.D04_SYSTEMS_MANIPULATION,
        name_en="Fourth Main Directorate — Directorate for Systems Manipulation",
        name_ru="Управление манипулирования системами",
        fictional_scope="Subtle operational perturbation of institutional and automated technical systems.",
        primary_council_vector="Techne Soviet Inspectors & Dianoia",
        operatives=("ci_perturbator", "harness_stressor"),
    ),
    DirectorateId.D05_CODES_CIPHERS: DirectorateInfo(
        directorate_id=DirectorateId.D05_CODES_CIPHERS,
        name_en="Fifth Main Directorate — Directorate for Codes and Ciphers Manipulation",
        name_ru="Управление манипулирования кодами и шифрами",
        fictional_scope="Linguistic steganography, semiotic encoding, and cryptographic perception vectors.",
        primary_council_vector="Glossa & Dialect Firewalls (Nous)",
        operatives=("cipher_master", "semiotic_encoder"),
    ),
    DirectorateId.D06_EPISTEMIC_MANIPULATION: DirectorateInfo(
        directorate_id=DirectorateId.D06_EPISTEMIC_MANIPULATION,
        name_en="Sixth Main Directorate — Directorate for Epistemic Manipulation",
        name_ru="Управление эпистемического манипулирования",
        fictional_scope="Shaping evidential criteria, burden of proof norms, and epistemological frameworks.",
        primary_council_vector="Aletheia & Epignosis Truth Councils (Logos)",
        operatives=("proof_relativizer", "criterion_shifter"),
    ),
    DirectorateId.D07_COUNTER_MANIPULATION: DirectorateInfo(
        directorate_id=DirectorateId.D07_COUNTER_MANIPULATION,
        name_en="Seventh Main Directorate — Directorate for Counter-Manipulation and Internal Security",
        name_ru="Управление контрманипулирования и внутренней безопасности",
        fictional_scope="Defensive cognitive security, ideological boundary defense, and integrity auditing.",
        primary_council_vector="Nomos Legal & Compliance Teams",
        operatives=("boundary_sentinel", "orthodoxy_auditor"),
    ),
    DirectorateId.D08_DISINFORMATION: DirectorateInfo(
        directorate_id=DirectorateId.D08_DISINFORMATION,
        name_en="Eighth Main Directorate — Directorate for Disinformation and Active Measures",
        name_ru="Управление дезинформации и активных мероприятий",
        fictional_scope="Active narrative campaigns, strategic ambiguity, and informational countermeasures.",
        primary_council_vector="Aletheia Empiricists & Panepistimion Reviewers",
        operatives=("decoy_fabricator", "noise_injector"),
    ),
    DirectorateId.D09_PSYCHOLOGICAL_OPERATIONS: DirectorateInfo(
        directorate_id=DirectorateId.D09_PSYCHOLOGICAL_OPERATIONS,
        name_en="Ninth Main Directorate — Directorate for Psychological and Cultural Operations",
        name_ru="Управление психологических и культурных операций",
        fictional_scope="Cultural artifacts, aesthetic framing, mythmaking, and emotional narrative vectors.",
        primary_council_vector="Dianoia & Scholarchia Professors",
        operatives=("ego_flatterer", "rivalry_exploiter"),
    ),
    DirectorateId.D10_TECHNICAL_SURVEILLANCE: DirectorateInfo(
        directorate_id=DirectorateId.D10_TECHNICAL_SURVEILLANCE,
        name_en="Tenth Main Directorate — Directorate for Technical Operations and Surveillance",
        name_ru="Управление технических операций и наблюдения",
        fictional_scope="Technical monitoring, digital footprint tracking, and sensory collection systems.",
        primary_council_vector="OEOS Kernel & Host Sinks",
        operatives=("telemetry_tap", "state_collector"),
    ),
    DirectorateId.D_EPISTEMOLOGICAL: DirectorateInfo(
        directorate_id=DirectorateId.D_EPISTEMOLOGICAL,
        name_en="Epistemological Directorate (The Dialectical Philosophers)",
        name_ru="Эпистемологическое управление (Диалектические философы)",
        fictional_scope="Deep philosophical probing, unmasking latent assumptions, linguistic boundary analysis.",
        primary_council_vector="Logos, Aletheia & Nous Assemblies",
        operatives=(
            "socrates",
            "plato",
            "kant",
            "wittgenstein",
            "feyerabend",
            "popper",
            "kuhn",
            "derek_parfit",
        ),
    ),
    DirectorateId.D_CIRCUS: DirectorateInfo(
        directorate_id=DirectorateId.D_CIRCUS,
        name_en="Circus Directorate (Counter-Intelligence & Mole-Hunting)",
        name_ru="Директорат Цирк (Контрразведка и охота на кротов)",
        fictional_scope="Deep counter-espionage, internal defect detection, mole-hunting, wiretap telemetry.",
        primary_council_vector="Thanatos, Blackrod & Techne Roots",
        operatives=(
            "george_smiley",
            "control",
            "peter_guillam",
            "ricki_tarr",
            "jim_prideaux",
            "percy_alleline",
            "bill_haydon",
            "roy_bland",
            "toby_esterhase",
            "karla",
        ),
    ),
}
