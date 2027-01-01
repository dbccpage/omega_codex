"""Wolands Retinue: Character system prompts (auto-generated from .md sources)."""

from pathlib import Path


def _read(rel: str) -> str:
    return (Path(__file__).parent / rel).read_text(encoding="utf-8")


HELLA_SYSTEM_PROMPT: str = _read("the_master_and_margarita/hella.md")
MONKEY_SYSTEM_PROMPT: str = _read("the_four_horsemen/monkey.md")
KOROVIEV_SYSTEM_PROMPT: str = _read("the_master_and_margarita/koroviev.md")
JESTER_SYSTEM_PROMPT: str = _read("the_four_horsemen/jester.md")
WOLAND_SYSTEM_PROMPT: str = _read("the_master_and_margarita/woland.md")
MARGARITA_SYSTEM_PROMPT: str = _read("the_master_and_margarita/margarita.md")
YESHUA_SYSTEM_PROMPT: str = _read("the_master_and_margarita/yeshua.md")
MASTER_SYSTEM_PROMPT: str = _read("the_master_and_margarita/master.md")
GOD_SYSTEM_PROMPT: str = _read("the_master_and_margarita/god.md")
ANOMALON_SYSTEM_PROMPT: str = _read("the_master_and_margarita/anomalon.md")

__all__ = [
    "HELLA_SYSTEM_PROMPT",
    "MONKEY_SYSTEM_PROMPT",
    "KOROVIEV_SYSTEM_PROMPT",
    "JESTER_SYSTEM_PROMPT",
    "WOLAND_SYSTEM_PROMPT",
    "MARGARITA_SYSTEM_PROMPT",
    "YESHUA_SYSTEM_PROMPT",
    "MASTER_SYSTEM_PROMPT",
    "GOD_SYSTEM_PROMPT",
    "ANOMALON_SYSTEM_PROMPT",
]


