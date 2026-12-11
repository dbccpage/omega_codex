# Operand registry source

`omega_engine_operads/skill_operad/json/operand_registry.json` is the canonical
operand registry. Its associated Python data models and YAML schema live in
`omega_engine_operads/skill_operad/operad_data_type.py` and
`omega_engine_operads/skill_operad/yaml/operad_data_type.yaml`.

These three files were copied byte for byte from `.agents/skill_operads/`;
the host files remain unchanged projections. Some source descriptions inside
the preserved bytes still mention that host path. Current consumers should
read the canonical OEOP paths. The registry's contents and status fields do
not by themselves authorize, execute, or prove admission of an operand.
