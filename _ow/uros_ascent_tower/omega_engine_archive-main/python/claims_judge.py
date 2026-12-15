"""
--- yaml
title: claims_judge
file_name: claims_judge.py
file_location: ~/anomalon/anomalon_kernel/application/services/claims_judge.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

ClaimsJudge — Frankfurtian epistemic auditor: extract claims, score, decompose subclaims.

Reads: news.text_blobs WHERE status='pending' (FOR UPDATE SKIP LOCKED)
Writes: news.claims, news.claim_scores, news.subclaims
Updates: text_blobs.status -> 'done' | 'error'

Three-phase pipeline:
  1. Extract claims from text3_dedup
  2. Score claims (6 dimensions, v2-frankfurtian)
  3. Decompose subclaims per claim

Sprint 131 STORY-131-004. Do not import from anomalon_kernel.application.services.service_lib.
"""

from __future__ import annotations

import argparse
import asyncio
import json
import logging
import re
import sys
from typing import Any

from sqlalchemy import text
from sqlalchemy.ext.asyncio import AsyncSession
from sqlalchemy.orm import Session

from anomalon_kernel.application.services.cognitive_warfare.service import CognitiveWarfareService
from anomalon_kernel.application.services.service_base import Engine, EngineInput, EngineOutput
from anomalon_kernel.infrastructure.configuration.config_service import ConfigService
from anomalon_kernel.infrastructure.connections.db_connections import get_database_registry

logger = logging.getLogger(__name__)

PROMPT_VERSION = "v2-frankfurtian"
SCORING_WEIGHTS = {
    "falsifiability": 0.25,
    "specificity": 0.20,
    "source_attribution": 0.20,
    "hedging_honesty": 0.15,
    "emotional_loading": 0.10,
    "internal_consistency": 0.10,
}


def _weighted_bullshit_score(component_scores: dict[str, float]) -> float:
    total = 0.0
    for dim, weight in SCORING_WEIGHTS.items():
        total += weight * (component_scores.get(dim, 0.5))
    return round(min(1.0, max(0.0, total)), 4)


class ClaimsJudge(Engine):
    """Frankfurtian epistemic auditor for news claims.

    Three-phase pipeline: extract claims -> score (6 dimensions) -> decompose subclaims.
    """

    name = "claims_judge"
    prompt_version: str = PROMPT_VERSION

    def __init__(
        self,
        worker_id: int = 0,
        poll_interval: float = 5.0,
        llm_client: Any | None = None,
    ) -> None:
        # Pass None as pool since we use registry
        super().__init__(pool=None, worker_id=worker_id, poll_interval=poll_interval)  # type: ignore
        self._llm_client = llm_client
        
        # Load configuration
        self.config = ConfigService()
        self.registry = get_database_registry()
        self.llm_model = self.config.get_anthropic_model()

        if llm_client is None:
            try:
                # Use settings directly for API key as ConfigService might not expose it (yet)
                from anomalon_kernel.infrastructure.settings import get_settings
                settings = get_settings()
                key = settings.anthropic_api_key
                if key:
                    import anthropic

                    self._llm_client = anthropic.AsyncAnthropic(api_key=key)
            except Exception as e:
                logger.debug("ClaimsJudge: no Anthropic client (%s), using mock", e)
                self._llm_client = None
        if self._llm_client is None:
            logger.warning("ANTHROPIC_API_KEY not set; ClaimsJudge using mock responses")

    async def _extract_claims(self, text: str, tags: dict | None, kvp: dict | None) -> list[dict[str, Any]]:
        if self._llm_client is None:
            return self._mock_extract_claims(text)
        prompt = self._build_extract_prompt(text, tags or {}, kvp or {})
        response = await self._llm_client.messages.create(
            model=self.llm_model,
            max_tokens=4096,
            messages=[{"role": "user", "content": prompt}],
        )
        return self._parse_claims_response(response)

    def _build_extract_prompt(self, text_input: str, tags: dict, kvp: dict) -> str:
        title = (kvp or {}).get("title", "") or (tags or {}).get("title", "")
        # SECURITY: Use XML tags to delimit untrusted input (OWASP LLM-01)
        return f"""Extract factual claims from the article. For each claim provide: claim_text, claim_type (factual|causal|predictive|normative|attribution), source_role (title|headline|body|quote|caption), speaker (if any), evidence_fragments (list of supporting snippets).

<title>
{title}
</title>

<text>
{text_input[:12000]}
</text>

Return a JSON array of objects with keys: claim_text, claim_type, source_role, speaker, evidence_fragments. Only valid JSON array."""

    def _parse_claims_response(self, response: Any) -> list[dict[str, Any]]:
        text_content = ""
        for block in getattr(response, "content", []):
            if getattr(block, "text", None):
                text_content += block.text
        match = re.search(r"\[[\s\S]*\]", text_content)
        if not match:
            return []
        try:
            return json.loads(match.group())
        except json.JSONDecodeError:
            return []

    def _mock_extract_claims(self, text_input: str) -> list[dict[str, Any]]:
        sentences = [s.strip() for s in text_input.split(". ") if len(s.strip()) > 30]
        return [
            {"claim_text": s, "claim_type": "factual", "source_role": "body", "speaker": None, "evidence_fragments": []}
            for s in sentences[:5]
        ] or [
            {
                "claim_text": "(no claims)",
                "claim_type": "factual",
                "source_role": "body",
                "speaker": None,
                "evidence_fragments": [],
            }
        ]

    async def _score_claims(self, claim_texts: list[str]) -> list[dict[str, Any]]:
        # 1. Detect Cognitive Warfare Signals
        cw_contexts = []
        try:
            cw_contexts = await self._detect_cw_signals_async(claim_texts)
        except Exception as e:
            logger.warning(f"Cognitive Warfare Service unavailable: {e}")
            cw_contexts = [None] * len(claim_texts)

        if self._llm_client is None:
            return self._mock_score_claims(claim_texts)

        prompt = self._build_frankfurtian_score_prompt(claim_texts, cw_contexts)
        response = await self._llm_client.messages.create(
            model=self.llm_model,
            max_tokens=4096,
            messages=[{"role": "user", "content": prompt}],
        )
        return self._parse_scores_response(response, len(claim_texts))

    async def _detect_cw_signals_async(self, claim_texts: list[str]) -> list[Any]:
        """Async wrapper for Cognitive Warfare signal detection."""
        async with self.registry.get_session("cognitive_warfare") as session:
             return await session.run_sync(lambda sync_sess: self._detect_cw_signals_sync(sync_sess, claim_texts))

    def _detect_cw_signals_sync(self, session: Session, claim_texts: list[str]) -> list[Any]:
        """Synchronous implementation using Sync Session."""
        svc = CognitiveWarfareService(session)
        contexts = []
        for text_input in claim_texts:
            signals = svc.detect_signals_in_text(text_input)
            if signals:
                codes = [s.signal_code for s in signals]
                ctx = svc.get_cognitive_context_for_claim(codes)
                contexts.append(ctx)
            else:
                contexts.append(None)
        return contexts

    def _build_frankfurtian_score_prompt(self, claim_texts: list[str], cw_contexts: list[dict] = None) -> str:
        claims_list = []
        for i, (text_item, ctx) in enumerate(zip(claim_texts, cw_contexts or [None]*len(claim_texts))):
            item = f"{i + 1}. {text_item}"
            if ctx:
                signals = [s['signal_code'] for s in ctx.get('signals', [])]
                exploits = [e['exploit_name'] for e in ctx.get('exploits', [])]
                if signals:
                    item += f"\n   [COGNITIVE WARFARE ALERT]: Detected signals {signals}. Potential exploits: {exploits}. Scrutinize closely for manipulation."
            claims_list.append(item)

        claims_block = "\n".join(claims_list)
        # SECURITY: Use XML tags for delimiter (OWASP LLM-01)
        return f"""You are an epistemic auditor. Judge Signal vs. Noise. Score each claim 0.0 (solid) to 1.0 (bullshit) on six dimensions:
1. falsifiability (0.25) - Can it be tested?
2. specificity (0.20) - Does it cite data/sources?
3. source_attribution (0.20) - Is the source named?
4. hedging_honesty (0.15) - Does it acknowledge uncertainty?
5. emotional_loading (0.10) - Does it bypass reason?
6. internal_consistency (0.10) - Does it contradict itself?
7. (Bonus) COGNITIVE WARFARE: Check if claim aligns with known exploits.

<claims_to_audit>
{claims_block}
</claims_to_audit>

Return a JSON array, one object per claim in order, each with: falsifiability, specificity, source_attribution, hedging_honesty, emotional_loading, internal_consistency (each 0.0-1.0), and "explanation" (short string). Only valid JSON array."""

    def _parse_scores_response(self, response: Any, n: int) -> list[dict[str, Any]]:
        text_content = ""
        for block in getattr(response, "content", []):
            if getattr(block, "text", None):
                text_content += block.text
        match = re.search(r"\[[\s\S]*\]", text_content)
        if not match:
            return [self._mock_one_score() for _ in range(n)]
        try:
            raw = json.loads(match.group())
            out = []
            for i, item in enumerate(raw):
                if i >= n:
                    break
                comp = {
                    "falsifiability": float(item.get("falsifiability", 0.5)),
                    "specificity": float(item.get("specificity", 0.5)),
                    "source_attribution": float(item.get("source_attribution", 0.5)),
                    "hedging_honesty": float(item.get("hedging_honesty", 0.5)),
                    "emotional_loading": float(item.get("emotional_loading", 0.5)),
                    "internal_consistency": float(item.get("internal_consistency", 0.5)),
                }
                bs = _weighted_bullshit_score(comp)
                out.append(
                    {
                        "bullshit_score": bs,
                        "component_scores": comp,
                        "evidence": {},
                        "score_explanation": str(item.get("explanation", ""))[:2000],
                    }
                )
            while len(out) < n:
                out.append(self._mock_one_score())
            return out
        except (json.JSONDecodeError, TypeError):
            return [self._mock_one_score() for _ in range(n)]

    def _mock_one_score(self) -> dict[str, Any]:
        comp = dict.fromkeys(SCORING_WEIGHTS, 0.5)
        return {
            "bullshit_score": 0.5,
            "component_scores": comp,
            "evidence": {},
            "score_explanation": "Mock (no API key)",
        }

    def _mock_score_claims(self, claim_texts: list[str]) -> list[dict[str, Any]]:
        return [self._mock_one_score() for _ in claim_texts]

    async def _decompose_subclaims(self, claim_text: str) -> list[dict[str, Any]]:
        if self._llm_client is None:
            return self._mock_subclaims(claim_text)
        # SECURITY: Role-based separation to prevent prompt injection (OWASP LLM-01).
        system_prompt = (
            "Decompose the user's claim into atomic subclaims (units of verification). "
            "Return a JSON array of objects with: subclaim_text, subclaim_type "
            "(factual|interpretive|framing), verification_category (list of strings), "
            "justification (optional). Only valid JSON array, no other text."
        )
        # Sanitize: truncate and strip control characters from untrusted input
        sanitized_claim = claim_text[:2000].replace("\x00", "")
        response = await self._llm_client.messages.create(
            model=self.llm_model,
            max_tokens=2048,
            system=system_prompt,
            messages=[{"role": "user", "content": sanitized_claim}],
        )
        text_content = ""
        for block in getattr(response, "content", []):
            if getattr(block, "text", None):
                text_content += block.text
        match = re.search(r"\[[\s\S]*\]", text_content)
        if not match:
            return self._mock_subclaims(claim_text)
        try:
            raw = json.loads(match.group())
            return [
                {
                    "subclaim_type": str(x.get("subclaim_type", "factual")),
                    "subclaim_text": str(x.get("subclaim_text", ""))[:5000],
                    "ambiguity_flags": {},
                    "verification_category": x.get("verification_category") or [],
                    "justification": str(x.get("justification", ""))[:1000],
                }
                for x in raw
            ]
        except (json.JSONDecodeError, TypeError):
            return self._mock_subclaims(claim_text)

    def _mock_subclaims(self, claim_text: str) -> list[dict[str, Any]]:
        return [
            {
                "subclaim_type": "factual",
                "subclaim_text": claim_text[:2000],
                "ambiguity_flags": {},
                "verification_category": [],
                "justification": "",
            }
        ]

    async def _fetch_job(self, session: AsyncSession) -> dict | None:
        """Fetch job using AsyncSession in transaction."""
        # Use raw SQL for FOR UPDATE SKIP LOCKED
        query = text("""
            WITH job AS (
                SELECT id, site_scrape_url_id, text3_dedup, tags, kvp
                FROM news.text_blobs
                WHERE status = 'pending'
                ORDER BY created_at
                FOR UPDATE SKIP LOCKED
                LIMIT 1
            )
            UPDATE news.text_blobs AS t
            SET status = 'processing'
            FROM job
            WHERE t.id = job.id
            RETURNING job.id, job.site_scrape_url_id, job.text3_dedup, job.tags, job.kvp
        """)
        result = await session.execute(query)
        row = result.mappings().fetchone()
        
        if row:
            return {
                "id": row.id,
                "site_scrape_url_id": row.site_scrape_url_id,
                "text3_dedup": row.text3_dedup,
                "tags": row.tags,
                "kvp": row.kvp
            }
        return None

    async def _complete_job(self, session: AsyncSession, text_blob_id: int) -> None:
        await session.execute(
            text("UPDATE news.text_blobs SET status = 'done' WHERE id = :id"),
            {"id": text_blob_id}
        )

    async def _fail_job(self, session: AsyncSession, text_blob_id: int, error: str) -> None:
        await session.execute(
            text("UPDATE news.text_blobs SET status = 'error', error_message = :msg, last_error_at = NOW() WHERE id = :id"),
            {"id": text_blob_id, "msg": str(error)[:1000]}
        )

    async def _save_claims(self, session: AsyncSession, site_scrape_url_id: int, claims: list[dict[str, Any]]) -> list[int]:
        ids = []
        for idx, c in enumerate(claims):
            query = text("""
                INSERT INTO news.claims (
                    site_scrape_url_id, claim_text, claim_index, claim_type, source_role, speaker, evidence_fragments, llm_model, prompt_version
                ) VALUES (:url_id, :text, :idx, :ctype, :role, :speaker, :ev, :model, :ver)
                RETURNING id
            """)
            res = await session.execute(query, {
                "url_id": site_scrape_url_id,
                "text": c.get("claim_text", ""),
                "idx": idx,
                "ctype": c.get("claim_type", "factual"),
                "role": c.get("source_role", "body"),
                "speaker": c.get("speaker"),
                "ev": json.dumps(c.get("evidence_fragments") or []),
                "model": self.llm_model,
                "ver": self.prompt_version
            })
            inserted_id = res.scalar()
            ids.append(inserted_id)
        return ids

    async def _save_scores(self, session: AsyncSession, claim_ids: list[int], scores: list[dict[str, Any]]) -> None:
        for claim_id, score_data in zip(claim_ids, scores, strict=True):
            query = text("""
                INSERT INTO news.claim_scores (claim_id, bullshit_score, component_scores, evidence, score_explanation, llm_model, prompt_version)
                VALUES (:cid, :bs, :comps, :ev, :expl, :model, :ver)
            """)
            await session.execute(query, {
                "cid": claim_id,
                "bs": score_data.get("bullshit_score", 0.5),
                "comps": json.dumps(score_data.get("component_scores") or {}),
                "ev": json.dumps(score_data.get("evidence") or {}),
                "expl": (score_data.get("score_explanation") or "")[:5000],
                "model": self.llm_model,
                "ver": self.prompt_version
            })

    async def _save_subclaims(self, session: AsyncSession, claim_ids: list[int], all_subclaims: list[list[dict[str, Any]]]) -> None:
        for claim_id, subclaims in zip(claim_ids, all_subclaims, strict=True):
            for sub_idx, sub in enumerate(subclaims):
                query = text("""
                    INSERT INTO news.subclaims (claim_id, subclaim_type, subclaim_text, subclaim_index, ambiguity_flags, verification_category, justification, llm_model, prompt_version)
                    VALUES (:cid, :stype, :stxt, :sidx, :amb, :vcat, :just, :model, :ver)
                """)
                await session.execute(query, {
                    "cid": claim_id,
                    "stype": sub.get("subclaim_type", "factual"),
                    "stxt": sub.get("subclaim_text", ""),
                    "sidx": sub_idx,
                    "amb": json.dumps(sub.get("ambiguity_flags") or {}),
                    "vcat": sub.get("verification_category") or [],
                    "just": sub.get("justification", "") or "",
                    "model": self.llm_model,
                    "ver": self.prompt_version
                })

    async def run_once(self) -> bool:
        """Run one iteration of the claims processing pipeline."""
        async with self.registry.get_session("news") as session:
             # Transaction 1: Fetch and Lock
            async with session.begin():
                job = await self._fetch_job(session)
            
            if not job:
                return False

            text_blob_id = job["id"]
            
            try:
                # Process logic (LLM calls are independent of DB transaction)
                text3 = job["text3_dedup"] or ""
                if not text3.strip():
                    raise ValueError("No text content to analyze")

                # Phase 2: Extract Claims (Async LLM)
                claims_raw = await self._extract_claims(text3, job["tags"], job["kvp"])
                if not claims_raw:
                    # Transaction 2: Complete (empty)
                    async with session.begin():
                         await self._complete_job(session, text_blob_id)
                    return True

                # Phase 3: Save Claims
                # We can save and commit intermediate results or do all at once.
                # Let's do all at once to allow rollback on error, or incremental?
                # The original code did them in separate transactions/calls.
                # Let's try to keep one transaction for the results if possible, 
                # but long LLM waits might make holding transaction bad.
                # Since LLM calls are slow, we shouldn't hold the transaction across them.
                
                # Transaction 3: Save Claims
                async with session.begin():
                    claim_ids = await self._save_claims(session, job["site_scrape_url_id"], claims_raw)

                # Phase 4: Score Claims (Async LLM)
                claim_texts = [c.get("claim_text", "") for c in claims_raw]
                scores = await self._score_claims(claim_texts)
                
                while len(scores) < len(claim_ids):
                    scores.append(self._mock_one_score())
                scores = scores[: len(claim_ids)]

                # Transaction 4: Save Scores
                async with session.begin():
                    await self._save_scores(session, claim_ids, scores)

                # Phase 6: Subclaims (Async LLM)
                all_subclaims = []
                for claim_text in claim_texts[:len(claim_ids)]:
                    subclaims = await self._decompose_subclaims(claim_text)
                    all_subclaims.append(subclaims)
                
                # Transaction 5: Save Subclaims and Complete
                async with session.begin():
                    await self._save_subclaims(session, claim_ids, all_subclaims)
                    await self._complete_job(session, text_blob_id)

            except Exception as e:
                logger.warning("ClaimsJudge failed for text_blob %s: %s", text_blob_id, e)
                # Failure Transaction
                async with session.begin():
                    await self._fail_job(session, text_blob_id, str(e))
            
            return True

    async def process(self, input: EngineInput) -> EngineOutput:
        had = await self.run_once()
        return EngineOutput(
            request_id=input.request_id,
            result={"processed": had},
            success=True,
        )


def _main() -> None:
    logging.basicConfig(
        level=logging.INFO,
        format="%(asctime)s - %(name)s - %(levelname)s - %(message)s",
    )
    parser = argparse.ArgumentParser(description="ClaimsJudge: epistemic audit of text_blobs")
    parser.add_argument("--once", action="store_true", help="Run once and exit")
    parser.add_argument("--workers", type=int, default=1, help="Worker ID")
    parser.add_argument("--interval", type=float, default=5.0, help="Poll interval in seconds")
    args = parser.parse_args()

    async def run() -> None:
        engine = ClaimsJudge(worker_id=args.workers, poll_interval=args.interval)
        try:
            if args.once:
                await engine.run_once()
            else:
                await engine.run_forever()
        except KeyboardInterrupt:
            pass

    asyncio.run(run())
    sys.exit(0)


if __name__ == "__main__":
    _main()
