"""
--- yaml
title: langwire_sentences
file_name: langwire_sentences.py
file_location: ~/anomalon/anomalon_kernel/application/services/publisher/langwire_sentences.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""Langwire DB query for the most relevant Russian sentence (Linguistic Proof).

Dataset: 29,401 Russian sentences. Table/schema to be confirmed (e.g. documents.texts
with language = 'ru', or a dedicated sentences table). Uses parameterized queries;
credentials from env (LANGWIRE_DATABASE_URL or LANGWIRE_PG_*). No hardcoded secrets.
"""

import os
import re
from urllib.parse import quote_plus

import structlog

logger = structlog.get_logger()

# Env: full URL or separate LANGWIRE_PG_* (default db name: llangwire)
LANGWIRE_DATABASE_URL_ENV = "LANGWIRE_DATABASE_URL"
LANGWIRE_PG_HOST_ENV = "LANGWIRE_PG_HOST"
LANGWIRE_PG_PORT_ENV = "LANGWIRE_PG_PORT"
LANGWIRE_PG_DB_ENV = "LANGWIRE_PG_DB"
LANGWIRE_PG_USER_ENV = "LANGWIRE_PG_USER"
LANGWIRE_PG_PASSWORD_ENV = "LANGWIRE_PG_PASSWORD"


def _langwire_database_url() -> str | None:
    """Build langwire DB URL from env; None if not configured."""
    url = os.getenv(LANGWIRE_DATABASE_URL_ENV)
    if url and url.strip():
        return url.strip()
    host = os.getenv(LANGWIRE_PG_HOST_ENV) or os.getenv("PG_HOST") or "localhost"
    port = os.getenv(LANGWIRE_PG_PORT_ENV) or os.getenv("PG_PORT") or "5432"
    db = os.getenv(LANGWIRE_PG_DB_ENV) or "llangwire"
    user = os.getenv(LANGWIRE_PG_USER_ENV) or os.getenv("PG_USER") or "postgres"
    password = os.getenv(LANGWIRE_PG_PASSWORD_ENV) or os.getenv("PG_PASSWORD") or ""
    if not user:
        return None
    # URL-encode credentials to handle special characters (@, :, /)
    user_encoded = quote_plus(user)
    password_encoded = quote_plus(password)
    return f"postgresql://{user_encoded}:{password_encoded}@{host}:{port}/{db}"


def _tokenize_for_keywords(text: str) -> list[str]:
    """Extract simple keywords (words 3+ chars) for relevance match."""
    words = re.findall(r"[a-zA-Zа-яА-ЯёЁ0-9]{3,}", text)
    return list(dict.fromkeys(words))[:10]


async def get_relevant_russian_sentence(query: str) -> str:
    """Return one Russian sentence most relevant to the query context.

    Uses keyword match against langwire DB (e.g. documents.texts with language = 'ru').
    If pgvector/embeddings exist in langwire, implementation can be swapped to
    embedding similarity. Returns empty string if DB not configured or query fails.

    Args:
        query: Claim text or keyword/phrase to match.

    Returns:
        Single Russian sentence, or "" if none found / not configured.
    """
    url = _langwire_database_url()
    if not url:
        logger.debug("Langwire DB not configured; skip Russian sentence lookup")
        return ""

    try:
        import asyncpg
    except ImportError:
        logger.warning("asyncpg not available for langwire_sentences")
        return ""

    keywords = _tokenize_for_keywords(query)
    # Parameterized queries only. Schema assumption: documents.texts (content, document_id),
    # documents.documents (id, language). Swap implementation if your schema differs.
    try:
        conn = await asyncpg.connect(url)
        try:
            # Prefer a row that contains the first keyword (relevance hint)
            if keywords:
                row = await conn.fetchrow(
                    """
                    SELECT t.content
                    FROM documents.texts t
                    JOIN documents.documents d ON d.id = t.document_id
                    WHERE d.language = 'ru'
                      AND t.content IS NOT NULL AND trim(t.content) != ''
                      AND t.content ILIKE '%' || $1 || '%'
                    ORDER BY random()
                    LIMIT 1
                    """,
                    keywords[0],
                )
                if row and row["content"]:
                    return (row["content"] or "").strip()
            # Fallback: any Russian sentence
            row = await conn.fetchrow(
                """
                SELECT t.content
                FROM documents.texts t
                JOIN documents.documents d ON d.id = t.document_id
                WHERE d.language = 'ru'
                  AND t.content IS NOT NULL AND trim(t.content) != ''
                ORDER BY random()
                LIMIT 1
                """
            )
            return (row["content"] or "").strip() if row else ""
        finally:
            await conn.close()
    except Exception as e:
        logger.warning("Langwire Russian sentence query failed: %s", e)
        return ""
