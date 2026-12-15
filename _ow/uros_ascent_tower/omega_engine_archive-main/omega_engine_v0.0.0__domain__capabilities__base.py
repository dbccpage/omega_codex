"""
--- yaml
title: base
file_name: base.py
file_location: ~/anomalon/anomalon_kernel/domain/capabilities/base.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
LEVEL 0: THE SOVEREIGN CAPABILITY (The Root)

This module defines the Level 0 abstraction: The Sovereign Capability.
Every executable unit in the Anomalon system must implement this protocol.

Concept: Start with a generic Profunctor P[Input, Output].
"""

from typing import Protocol, TypeVar, Generic, Callable, Any, runtime_checkable

I = TypeVar("I", contravariant=True)  # Input (Contravariant)
O = TypeVar("O", covariant=True)      # Output (Covariant)
I_prime = TypeVar("I_prime")
O_prime = TypeVar("O_prime")

@runtime_checkable
class Capability(Protocol[I, O]):
    """
    The Sovereign Capability Protocol.
     Represents a computation that transforms Input I to Output O, 
    invariant under the laws of the domain.
    """

    def run(self, input_data: I) -> O:
        """
        Execute the capability.
        This is the primary effect.
        """
        ...

    def dimap(
        self, 
        pre: Callable[[I_prime], I], 
        post: Callable[[O], O_prime]
    ) -> "Capability[I_prime, O_prime]":
        """
        Profunctor dimap operation.
        Transforms the capability by pre-processing input and post-processing output.
        
        Args:
            pre: Function to transform new input I'prime to original input I.
            post: Function to transform original output O to new output O_prime.
            
        Returns:
            A new Capability[I_prime, O_prime].
        """
        ...

    @property
    def implementation_vector(self) -> str:
        """The Vector Symbolic Architecture (VSA) signature of this capability."""
        ...

