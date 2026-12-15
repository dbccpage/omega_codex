"""
--- yaml
title: Gemini Cloud Invoker
file_name: gemini_invoker.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/adapters/
status: Crystal
invariance_level: Tier 2 (Substrate)
logic_system: REST / Google API
substrate: Python / Google GenAI
---

Concrete implementation of InvokerProtocol using Google Gemini (Vertex AI).
Provides Cloud reasoning capabilities for the Green Agent.
"""

from __future__ import annotations
import os
import logging
import json
from typing import Any, Dict

# Import the Google GenAI SDK (v1.0+)
try:
    from google import genai
    from google.genai import types
    HAS_GENAI = True
except ImportError:
    HAS_GENAI = False

from anomalon_kernel.infrastructure.adapters.invoker import InvokerProtocol, PhaseConfigProtocol

logger = logging.getLogger(__name__)

class GeminiInvoker(InvokerProtocol):
    """
    Cloud Invoker via Google Gemini.
    """
    def __init__(self, api_key: str | None = None, model: str = "gemini-1.5-pro-latest"):
        self.api_key = api_key or os.environ.get("GOOGLE_API_KEY")
        self.model = model
        self.client = None
        
        if not HAS_GENAI:
            logger.warning("google-genai library not found. GeminiInvoker disabled.")
            return

        if not self.api_key:
            logger.warning("GOOGLE_API_KEY not found. GeminiInvoker initialized in dormant state.")
        else:
            try:
                self.client = genai.Client(api_key=self.api_key)
                logger.info(f"GeminiInvoker active. Model: {self.model}")
            except Exception as e:
                logger.error(f"Failed to initialize Gemini Client: {e}")

    def invoke_phase(
        self,
        config: PhaseConfigProtocol,
        previous_output: dict[str, Any] | None = None,
    ) -> dict[str, Any]:
        """
        Invoke the Gemini model for a given phase.
        """
        if not HAS_GENAI:
            raise RuntimeError("google-genai library is missing. Install 'google-genai>=1.0.0'.")
            
        if not self.client:
             raise RuntimeError("Gemini Client not initialized (Check GOOGLE_API_KEY).")

        prompt = self._construct_prompt(config, previous_output)
        
        try:
            # Generate content
            response = self.client.models.generate_content(
                model=self.model,
                contents=prompt,
                config=types.GenerateContentConfig(
                    temperature=0.7, 
                )
            )
            
            # Simple parsing of response text
            return self._parse_response(response.text)
            
        except Exception as e:
            logger.error(f"Gemini Invocation Failed: {e}")
            raise RuntimeError(f"Gemini Error: {e}")

    def _construct_prompt(self, config: PhaseConfigProtocol, prev: dict | None) -> str:
        """
        Construct the prompt from the phase configuration and previous context.
        """
        context_str = json.dumps(prev, indent=2) if prev else "None"
        
        return (
            f"You are {config.agent_code} (Tier {config.model_tier}).\n"
            f"Task: {config.description}\n\n"
            f"Context from previous phase:\n{context_str}\n\n"
            f"Output your response clearly."
        )

    def _parse_response(self, text: str) -> dict:
        """
        Parse the raw text response into a structured dict.
        Attempts to find JSON if possible, otherwise wraps raw text.
        """
        # TODO: Add robust JSON extraction (Markdown block stripping)
        return {
            "summary": text[:200] + "...",
            "raw_output": text,
            "model_used": self.model,
            "provider": "gemini"
        }
