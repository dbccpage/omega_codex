"""TextDoc compatibility module for governance digest and apply.

AuthorityEffect: None. Forwarding facade to text_document.py.
"""

from __future__ import annotations

from .text_document import TextDoc, TextDocument

__all__ = ["TextDoc", "TextDocument"]
