from __future__ import annotations

from typing import Annotated, Literal
from pydantic import Field, model_validator
from .typed_capabilities_v1 import StrictWire
from .claim_hygiene_v1 import validate_value
from .hygiene_fixture_v1 import HygieneFixtureV1


class HygieneFixtureBankV1(StrictWire):
    schema_version: Literal["oeop.claim-hygiene-fixtures.v1"]
    authority_effect: Literal["None"]
    cases: Annotated[list[HygieneFixtureV1], Field(min_length=20, max_length=20)]

    @model_validator(mode="after")
    def balanced_categories(self):
        if len({case.case_id for case in self.cases}) != 20 or any(
            (
                sum((case.category == category for case in self.cases)) != 5
                for category in ("clean", "prose", "code", "mixed")
            )
        ):
            raise ValueError("FIXTURE_BANK_INVALID")
        return self
