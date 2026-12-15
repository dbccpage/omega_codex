"""Read explicitly manifested implementation bytes through confined handles."""

import json
from pathlib import Path
from omega_engine_operations.domain.rop.result import Err, Ok, Result
from ..domain.implementation_source_error import ImplementationSourceError
from ..domain.implementation_source_digest import SOURCE_POLICY, implementation_source_digest
from .confined_source_reader import read_confined, unique_object


class FileImplementationSources:
    def __init__(self, root: Path | None = None) -> None:
        self.root = (root or Path(__file__).absolute().parents[2]).absolute()

    def read_group(
        self, group: str
    ) -> Result[tuple[tuple[str, bytes], ...], ImplementationSourceError]:
        try:
            raw = read_confined(
                self.root,
                "omega_engine_operads/contracts/implementation_sources_v1.json",
                1024 * 1024,
            )
            data = json.loads(raw, object_pairs_hook=unique_object)
            if (
                type(data) is not dict
                or set(data) != {"schema_version", "groups"}
                or data["schema_version"] != SOURCE_POLICY
            ):
                return Err(
                    ImplementationSourceError(
                        "IMPLEMENTATION_MANIFEST_INVALID", "Unsupported manifest schema"
                    )
                )
            groups = data["groups"]
            if type(groups) is not dict or type(group) is not str or group not in groups:
                return Err(
                    ImplementationSourceError(
                        "IMPLEMENTATION_MANIFEST_INVALID", "Unknown implementation group"
                    )
                )
            names = groups[group]
            if (
                type(names) is not list
                or not names
                or len(names) > 4096
                or any(type(name) is not str for name in names)
                or names != sorted(set(names))
            ):
                return Err(
                    ImplementationSourceError(
                        "IMPLEMENTATION_MANIFEST_INVALID",
                        "Manifest paths must be bounded, unique and ordered",
                    )
                )
            return Ok(
                tuple((name, read_confined(self.root, name, 2 * 1024 * 1024)) for name in names)
            )
        except ImplementationSourceError as error:
            return Err(error)
        except (OSError, ValueError, UnicodeError) as exc:
            return Err(ImplementationSourceError("IMPLEMENTATION_SOURCE_UNAVAILABLE", str(exc)))

    def digest(self, group: str) -> Result[str, ImplementationSourceError]:
        return self.read_group(group).bind(lambda rows: implementation_source_digest(group, rows))
