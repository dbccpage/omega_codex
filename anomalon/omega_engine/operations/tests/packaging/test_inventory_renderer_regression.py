"""Regression tests for inventory renderer key parsing and sanitization."""

from __future__ import annotations


from anomalon.omega_engine.operations.use_cases.packaging.inventory.renderer import (
    _sanitize_key,
    _sanitized_top_level_keys,
)


def test_sanitize_key_normalizes_characters():
    assert _sanitize_key("valid_key-1.0") == "valid_key-1.0"
    assert _sanitize_key("invalid key!@#") == "invalid_key"
    assert _sanitize_key("api_key") == "<sensitive-key>"
    assert _sanitize_key("secret_token") == "<sensitive-key>"
    assert _sanitize_key("   ") == "<empty-key>"


def test_sanitized_top_level_keys_json():
    json_bytes = b'{"name": "test", "version": "1.0", "api_token": "hidden"}'
    keys = _sanitized_top_level_keys("manifest.json", json_bytes)
    assert keys == ["<sensitive-key>", "name", "version"]


def test_sanitized_top_level_keys_yaml():
    yaml_bytes = b"name: package\nversion: 2.0\nauthor: alice\n"
    keys = _sanitized_top_level_keys("config.yaml", yaml_bytes)
    assert keys == ["author", "name", "version"]


def test_sanitized_top_level_keys_toml():
    toml_bytes = b'title = "TOML Test"\ndescription = "testing"\n'
    keys = _sanitized_top_level_keys("pyproject.toml", toml_bytes)
    assert keys == ["description", "title"]


def test_sanitized_top_level_keys_text_colon_equal():
    text_bytes = b"KEY1: value1\nKEY2 = value2\n"
    keys = _sanitized_top_level_keys("plain.txt", text_bytes)
    assert keys == ["KEY1", "KEY2"]


def test_sanitized_top_level_keys_empty_or_corrupt():
    assert _sanitized_top_level_keys("empty.json", b"") == []
    assert _sanitized_top_level_keys("bad.json", b"{not valid json") == []
    assert _sanitized_top_level_keys("bad.toml", b"[unterminated section") == []
    assert _sanitized_top_level_keys("bad.bin", b"\xff\xfe\x00\x00\x00\x00") == []
