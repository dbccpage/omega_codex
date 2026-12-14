"""Pinned source and receipt helpers for gate cost."""
import unicodedata


def letters(text):
    return "".join(c for c in unicodedata.normalize("NFKC", text).casefold() if c.isalnum())
