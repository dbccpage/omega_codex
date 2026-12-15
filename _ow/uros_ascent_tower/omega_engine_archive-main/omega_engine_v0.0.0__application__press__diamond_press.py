"""
--- yaml
title: diamond_press
file_name: diamond_press.py
file_location: ~/anomalon/anomalon_kernel/application/press/diamond_press.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
---
title: diamond_press
file_name: diamond_press.py
file_location: anomalon_kernel/application/press/diamond_press.py
status: Diamond
invariance_level: Tier 0
logic_system: Sovereign Inversion
substrate: Python (Hardened Wrapper)
description: |
  The Diamond Press (Tier 0).
  Executes the Sovereign Inversion:
  - Input: Raw User Prompt + Rust Geometry
  - Output: Hardened Lambda (Code/Answer)
  
  The Press DOES NOT THINK. It COMPILS.
  It injects the Rust-derived Type Signature into the LLM's system prompt,
  forcing it to act as a Kernel Executor.
---
"""

import logging
from typing import Optional

from anomalon_kernel.omega_py.omega_engine.python.prompt_geometry import (
    PromptGeometry,
    rs_out_prompt,
)
from anomalon_kernel.infrastructure.configuration.config_service import ConfigService
from anomalon_kernel.infrastructure.settings import get_settings

logger = logging.getLogger(__name__)

class DiamondPress:
    """
    The Diamond Press (Tier 0).
    Wraps the LLM call with strict Kernel Geometry enforcement.
    """

    def __init__(self):
        self.config = ConfigService()
        self.anthropic_model = self.config.get_anthropic_model()
        
        settings = get_settings()
        self.anthropic_key = settings.anthropic_api_key
        # Fallback to env var if not in settings, or just use settings
        if not self.anthropic_key:
             # Try OS environ as last resort legacy
             import os
             self.anthropic_key = os.environ.get("ANTHROPIC_API_KEY")

        self.openai_key = os.environ.get("OPENAI_API_KEY") # Keep OpenAI as legacy env var for now unless in settings
        
        if not self.anthropic_key:
            logger.warning("No Anthropic API key found for Diamond Press. Execution may fail.")

    def invoke(self, prompt: str, geometry: PromptGeometry) -> str:
        """
        Invoke the Diamond Press.
        
        Args:
            prompt: The raw user prompt
            geometry: The perceived geometry (Rust)
            
        Returns:
            The raw LLM output (Hardened Lambda)
        """
        # 1. Generate the Sovereign Inversion System Prompt
        # This is the "Type Signature" derived from Rust
        system_prompt = rs_out_prompt(prompt)
        
        logger.info(f"Diamond Press invoking with geometry: m={geometry.morphism_type}")
        
        # 2. Try Anthropic (Preferred for Code)
        if self.anthropic_key:
            try:
                import anthropic
                client = anthropic.Anthropic(api_key=self.anthropic_key)
                # Use configured model
                response = client.messages.create(
                    model=self.anthropic_model, 
                    max_tokens=4096,
                    system=system_prompt,
                    messages=[{"role": "user", "content": prompt}],
                )
                return response.content[0].text
            except Exception as e:
                logger.error(f"Diamond Press (Anthropic) failed: {e}")
        
        # 3. Try OpenAI (Fallback)
        if self.openai_key:
            try:
                import openai
                client = openai.OpenAI(api_key=self.openai_key)
                response = client.chat.completions.create(
                    model="gpt-4o",
                    messages=[
                        {"role": "system", "content": system_prompt},
                        {"role": "user", "content": prompt}
                    ],
                    max_tokens=4096,
                )
                return response.choices[0].message.content
            except Exception as e:
                logger.error(f"Diamond Press (OpenAI) failed: {e}")
                
        return "[DIAMOND PRESS FAILED - NO VALID ORACLE]"
