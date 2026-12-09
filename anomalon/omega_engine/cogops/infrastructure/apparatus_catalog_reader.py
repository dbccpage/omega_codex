"""Filesystem reader for CCRIC apparatus directorates, bureaus, and council dossiers.

AuthorityEffect: None.
Governed by Prime Rule Zero (PRIME_00) - internal cognitive simulation only.
"""

from __future__ import annotations

from pathlib import Path
from typing import Any

import yaml

from omega_engine_cognitive_operations.domain.apparatus_bureaus import (
    CANONICAL_BUREAUS,
    BureauId,
    BureauInfo,
)
from omega_engine_cognitive_operations.domain.apparatus_directorates import (
    CANONICAL_DIRECTORATES,
    DirectorateId,
    DirectorateInfo,
)
from omega_engine_cognitive_operations.domain.council_targeting import (
    CouncilMemberDossier,
    CouncilTier,
)
from omega_engine_cognitive_operations.domain.refusal import Refusal, RefusalCode
from omega_engine_cognitive_operations.domain.result import Err, Ok, Result
from omega_engine_cognitive_operations.infrastructure.corpus_paths import (
    BUREAUS_SUBPATH,
    DIRECTORATES_SUBPATH,
    FORMS_SUBPATH,
)


FIBRATION_SUB_COUNCIL_MAP: dict[str, CouncilTier] = {
    # Techne
    "techne": CouncilTier.L3_TECHNE,
    "morphopoios": CouncilTier.L3_TECHNE,
    "mechane": CouncilTier.L3_TECHNE,
    "ergasterion": CouncilTier.L3_TECHNE,
    "synthesis_t": CouncilTier.L3_TECHNE,
    "automaton": CouncilTier.L3_TECHNE,
    "technologos": CouncilTier.L3_TECHNE,
    "kataskeue": CouncilTier.L3_TECHNE,
    "metronomos": CouncilTier.L3_TECHNE,
    "sadc": CouncilTier.L3_TECHNE,
    # Thanatos
    "thanatos": CouncilTier.L3_THANATOS,
    "phylake": CouncilTier.L3_THANATOS,
    "skia": CouncilTier.L3_THANATOS,
    "aegidion": CouncilTier.L3_THANATOS,
    "krisis": CouncilTier.L3_THANATOS,
    "phobos": CouncilTier.L3_THANATOS,
    "nemesis": CouncilTier.L3_THANATOS,
    "hoplomachia": CouncilTier.L3_THANATOS,
    "athanatoi": CouncilTier.L3_THANATOS,
    # Episteme
    "episteme": CouncilTier.L3_EPISTEME,
    "erc": CouncilTier.L3_EPISTEME,
    "zetesis": CouncilTier.L3_EPISTEME,
    "gnosis": CouncilTier.L3_EPISTEME,
    "katalogos": CouncilTier.L3_EPISTEME,
    "metron": CouncilTier.L3_EPISTEME,
    "kriterion": CouncilTier.L3_EPISTEME,
    "analusis": CouncilTier.L3_EPISTEME,
    "syllogismos": CouncilTier.L3_EPISTEME,
    "mneme": CouncilTier.L3_EPISTEME,
    # Aletheia
    "aletheia": CouncilTier.L3_ALETHEIA,
    "phaneron": CouncilTier.L3_ALETHEIA,
    "homologia": CouncilTier.L3_ALETHEIA,
    "exetasis": CouncilTier.L3_ALETHEIA,
    "apodeixis": CouncilTier.L3_ALETHEIA,
    "dikaiosyne": CouncilTier.L3_ALETHEIA,
    "eilikrineia": CouncilTier.L3_ALETHEIA,
    "orthotes": CouncilTier.L3_ALETHEIA,
    "aletheuein": CouncilTier.L3_ALETHEIA,
    # Dianoia
    "dianoia": CouncilTier.L3_DIANOIA,
    "mythos": CouncilTier.L3_DIANOIA,
    "schema": CouncilTier.L3_DIANOIA,
    "hermeneia": CouncilTier.L3_DIANOIA,
    "noesis": CouncilTier.L3_DIANOIA,
    "dialogos": CouncilTier.L3_DIANOIA,
    "synthesis_d": CouncilTier.L3_DIANOIA,
    "euresis": CouncilTier.L3_DIANOIA,
    "phantasia": CouncilTier.L3_DIANOIA,
    # Panepistimion
    "panepistimion": CouncilTier.L3_PANEPISTIMION,
    "didaskalia": CouncilTier.L3_PANEPISTIMION,
    "technitai": CouncilTier.L3_PANEPISTIMION,
    "epistatai": CouncilTier.L3_PANEPISTIMION,
    "scholarchia": CouncilTier.L3_PANEPISTIMION,
    "kanon": CouncilTier.L3_PANEPISTIMION,
    "epignosis": CouncilTier.L3_PANEPISTIMION,
    "sumboulion": CouncilTier.L3_PANEPISTIMION,
    "episkope": CouncilTier.L3_PANEPISTIMION,
    # Nomos
    "nomos": CouncilTier.L3_NOMOS,
    # Kybernesis
    "kybernesis": CouncilTier.L3_KYBERNESIS,
    "politeia": CouncilTier.L3_KYBERNESIS,
    "boule": CouncilTier.L3_KYBERNESIS,
    "ecclesia": CouncilTier.L3_KYBERNESIS,
    "dikasterion": CouncilTier.L3_KYBERNESIS,
    "strategia": CouncilTier.L3_KYBERNESIS,
    "agora": CouncilTier.L3_KYBERNESIS,
    "koinonia": CouncilTier.L3_KYBERNESIS,
    # Glossa
    "glossa": CouncilTier.L3_GLOSSA,
    "ergon": CouncilTier.L3_GLOSSA,
    "praxis": CouncilTier.L3_GLOSSA,
    "ponos": CouncilTier.L3_GLOSSA,
    "cheirourgia": CouncilTier.L3_GLOSSA,
    "misthos": CouncilTier.L3_GLOSSA,
    "synergia": CouncilTier.L3_GLOSSA,
    "askesis": CouncilTier.L3_GLOSSA,
    # Oikonomia
    "oikonomia": CouncilTier.L3_OIKONOMIA,
    "mimesis": CouncilTier.L3_OIKONOMIA,
    "time": CouncilTier.L3_OIKONOMIA,
    "merismos": CouncilTier.L3_OIKONOMIA,
    "oikologia": CouncilTier.L3_OIKONOMIA,
    "manteia": CouncilTier.L3_OIKONOMIA,
    "logismos": CouncilTier.L3_OIKONOMIA,
    "chrematismos": CouncilTier.L3_OIKONOMIA,
    "rhetra": CouncilTier.L3_OIKONOMIA,
    "eudaimonia": CouncilTier.L3_OIKONOMIA,
    "eikon": CouncilTier.L3_OIKONOMIA,
    "phone": CouncilTier.L3_OIKONOMIA,
    "kinesis": CouncilTier.L3_OIKONOMIA,
    "charis": CouncilTier.L3_OIKONOMIA,
    "poiesis": CouncilTier.L3_OIKONOMIA,
    "drama": CouncilTier.L3_OIKONOMIA,
    "rhythmos": CouncilTier.L3_OIKONOMIA,
    "aisthesis": CouncilTier.L3_OIKONOMIA,
    # Curious, Logos, Nous
    "curious": CouncilTier.L1_CURIOUS,
    "logos": CouncilTier.L2_LOGOS,
    "nous": CouncilTier.L2_NOUS,
}


class FilesystemApparatusCatalogReader:
    """Reads apparatus configurations and council member dossiers from repository paths."""

    def __init__(
        self,
        root: Path,
        directorates_path: Path = DIRECTORATES_SUBPATH,
        bureaus_path: Path = BUREAUS_SUBPATH,
        forms_path: Path = FORMS_SUBPATH,
    ) -> None:
        self.root = root
        self.directorates_dir = root / directorates_path
        self.bureaus_dir = root / bureaus_path
        self.forms_dir = root / forms_path

    def load_directorate(self, directorate_id: str) -> Result[DirectorateInfo, Refusal]:
        # Check canonical domain definition first
        for did, dinfo in CANONICAL_DIRECTORATES.items():
            if did.value == directorate_id or did.name.lower() == directorate_id.lower():
                return Ok(dinfo)

        # Attempt to read YAML file if custom directorate
        yaml_file = self.directorates_dir / f"{directorate_id}.yaml"
        if not yaml_file.is_file():
            return Err(
                Refusal(
                    RefusalCode.SUBJECT_MISSING,
                    f"Directorate {directorate_id} not found",
                )
            )

        try:
            doc = yaml.safe_load(yaml_file.read_text(encoding="utf-8"))
            if not isinstance(doc, dict):
                return Err(Refusal(RefusalCode.UNREADABLE_SUBJECT, "Not a YAML mapping"))
            d_dict = doc.get("directorate", {})
            info = DirectorateInfo(
                directorate_id=DirectorateId(directorate_id),
                name_en=d_dict.get("name_en", directorate_id),
                name_ru=d_dict.get("name_ru", ""),
                fictional_scope=d_dict.get("fictional_scope", ""),
                primary_council_vector=d_dict.get("primary_council_vector", "General Council"),
                operatives=tuple(d_dict.get("operatives", ())),
            )
            return Ok(info)
        except Exception as exc:
            return Err(Refusal(RefusalCode.UNREADABLE_SUBJECT, str(exc)))

    def load_bureau(self, bureau_id: str) -> Result[BureauInfo, Refusal]:
        # Check canonical domain definition first
        for bid, binfo in CANONICAL_BUREAUS.items():
            if bid.value == bureau_id or bid.name.lower() == bureau_id.lower():
                return Ok(binfo)

        yaml_file = self.bureaus_dir / f"{bureau_id}.yaml"
        if not yaml_file.is_file():
            return Err(
                Refusal(
                    RefusalCode.SUBJECT_MISSING,
                    f"Bureau {bureau_id} not found",
                )
            )

        try:
            doc = yaml.safe_load(yaml_file.read_text(encoding="utf-8"))
            if not isinstance(doc, dict):
                return Err(Refusal(RefusalCode.UNREADABLE_SUBJECT, "Not a YAML mapping"))
            dept = doc.get("department", doc)
            info = BureauInfo(
                bureau_id=BureauId(bureau_id),
                name_en=dept.get("name_en", dept.get("display_name", bureau_id)),
                name_ru=dept.get("name_ru", ""),
                fictional_scope=dept.get("fictional_scope", dept.get("mission", "")),
                operatives=tuple(dept.get("operatives", ())),
                protocols=tuple(dept.get("protocols", ())),
            )
            return Ok(info)
        except Exception as exc:
            return Err(Refusal(RefusalCode.UNREADABLE_SUBJECT, str(exc)))

    def load_council_dossier(self, actor_id: str) -> Result[CouncilMemberDossier, Refusal]:
        if not self.forms_dir.is_dir():
            return Err(
                Refusal(
                    RefusalCode.SUBJECT_MISSING,
                    f"Forms directory missing at {self.forms_dir}",
                )
            )

        # Check direct filename match first, then search files
        candidate_file = self.forms_dir / f"{actor_id}.yaml"
        if not candidate_file.is_file():
            # Search by actor_id or stem in directory
            matched_file = None
            for p in self.forms_dir.glob("*.yaml"):
                if p.stem == actor_id or p.stem.startswith(actor_id):
                    matched_file = p
                    break
            if not matched_file:
                return Err(
                    Refusal(
                        RefusalCode.APPARATUS_TARGET_NOT_FOUND,
                        f"Council dossier for actor '{actor_id}' not found",
                    )
                )
            candidate_file = matched_file

        try:
            doc = yaml.safe_load(candidate_file.read_text(encoding="utf-8"))
            if not isinstance(doc, dict):
                return Err(Refusal(RefusalCode.UNREADABLE_SUBJECT, "Dossier not a mapping"))

            model = doc.get("anomalon_actor_model", {})
            meta = model.get("metadata", {})
            parsed_actor_id = meta.get("actor_id", actor_id)
            display_name = meta.get("display_name", candidate_file.stem)

            # Determine council tier from tags, sub-council map, or filename
            tags = meta.get("tags", [])
            file_stem = candidate_file.stem.lower()
            council_tier = CouncilTier.L2_LOGOS
            found_tier = None
            for key, ct in FIBRATION_SUB_COUNCIL_MAP.items():
                if key in tags or file_stem.startswith(key) or key in file_stem:
                    found_tier = ct
                    break
            if found_tier is not None:
                council_tier = found_tier
            else:
                for ct in CouncilTier:
                    if ct.value in tags or ct.value in candidate_file.name:
                        council_tier = ct
                        break

            cat_bindings = model.get("catalog_bindings", {})
            cog_sci = cat_bindings.get("cognitive_science", {})
            cog_sec = cat_bindings.get("cognitive_security", {})

            concept_refs = tuple(cog_sci.get("concept_refs", ()))
            bias_refs = tuple(cog_sci.get("bias_refs", ()))
            exploit_refs = tuple(cog_sec.get("exploit_refs", ()))
            defense_refs = tuple(cog_sec.get("defense_refs", ()))

            dossier = CouncilMemberDossier(
                actor_id=parsed_actor_id,
                display_name=display_name,
                council_tier=council_tier,
                role=meta.get("display_name", "Council Member"),
                concept_refs=concept_refs,
                bias_refs=bias_refs,
                exploit_refs=exploit_refs,
                defense_refs=defense_refs,
                authority_effect="none",
            )
            return Ok(dossier)
        except Exception as exc:
            return Err(Refusal(RefusalCode.UNREADABLE_SUBJECT, str(exc)))

    def list_all_dossiers(self) -> Result[tuple[str, ...], Refusal]:
        if not self.forms_dir.is_dir():
            return Err(
                Refusal(
                    RefusalCode.SUBJECT_MISSING,
                    f"Forms directory missing at {self.forms_dir}",
                )
            )
        files = tuple(p.stem for p in sorted(self.forms_dir.glob("*.yaml")))
        return Ok(files)
