"""Adapters - Concrete implementations of kernel ports.

Phase 5 of Kernel Boundary Crystallization.

This package contains I/O implementations that fulfill the kernel's
protocol contracts defined in anomalon_kernel.ports.

Architecture (Hexagonal / Ports & Adapters):
    - Ports (kernel): Protocol definitions, no I/O
    - Adapters (here): Concrete implementations with I/O

Adapters:
    - AnthropicInvoker: InvokerProtocol -> Anthropic API
    - OpenAIEmbedder: EmbeddingProtocol -> OpenAI embeddings
    - VertexEmbedder: EmbeddingProtocol -> Vertex AI embeddings (TODO)
"""

from backend.adapters.anthropic_invoker import AnthropicInvoker
from backend.adapters.openai_embedder import OpenAIEmbedder

__all__ = [
    "AnthropicInvoker",
    "OpenAIEmbedder",
]
