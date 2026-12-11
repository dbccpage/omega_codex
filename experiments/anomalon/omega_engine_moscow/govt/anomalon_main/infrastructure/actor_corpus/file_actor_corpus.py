"""Filesystem adapter implementing council inventory ports.

AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path

from omega_engine_cognitive_operations.infrastructure.corpus_paths import FORMS_SUBPATH
from omega_engine_governance.domain.actor_corpus.social_graph import Actor

from .actor_skill_binding import CANON_SKILLS_SUBPATH, discover_skills
from .social_graph import load_actors, load_corpus


class FileActorCorpus:
    def corpus(self, repo_root: Path) -> tuple[list[Actor], dict[str, list[str]]]:
        return load_corpus(repo_root / FORMS_SUBPATH)

    def actors(self, repo_root: Path) -> list[Actor]:
        return load_actors(repo_root / FORMS_SUBPATH)

    def skills(
        self, repo_root: Path, host: str = CANON_SKILLS_SUBPATH.parent.as_posix()
    ) -> list[str]:
        return discover_skills(repo_root, host)
