"""Grothendieck Fibration and transport coherence for the Omega tower.

Implements the Grothendieck construction for Inv: L_Omega^op -> Cat
and validates transport coherence (chi-certificates and pasting laws).
"""

from typing import Any, Callable, Dict
from omega_category_theory.category import Category, Morphism
from omega_category_theory.invariants import (
    InvariantPacket,
)
from omega_homotopy_type_theory.types import Result, Success, Refusal


class LayerTransition(Morphism):
    """Morphism representing a layer transition u: L1 -> L2 in L_Omega."""

    __slots__ = ("chi_certificate",)

    def __init__(
        self,
        source: str,
        target: str,
        pullback_carrier: Callable[[Any], Any],
        chi_certificate: Any,
        name: str = "",
    ) -> None:
        super().__init__(source, target, pullback_carrier, name)
        # Morphism.__init__ seals the instance (_sealed = True) as its final
        # step, and Morphism.__setattr__ then refuses any further assignment
        # to enforce arrow immutability. Bypass that guard the same way a
        # frozen dataclass would (object.__setattr__) instead of relaxing
        # Morphism's immutability contract for this subclass.
        object.__setattr__(self, "chi_certificate", chi_certificate)

    def validate(self) -> Result:
        """Validate that the transition carries a chi-certificate and a callable map.

        Returns ``Success(True)`` when both are present; otherwise a typed
        ``Refusal``.
        """
        if self.chi_certificate is None:
            return Refusal(
                reason="MissingChiCertificate",
                details=f"LayerTransition {self.name} has no chi_certificate",
            )
        if not callable(self.mapping):
            return Refusal(
                reason="NonCallableTransitionMap",
                details=f"LayerTransition {self.name} mapping is not callable",
            )
        return Success(True)


class GrothendieckConstruction(Category):
    """The global fibration category: integral_L Inv -> L_Omega.

    Objects are pairs (L, packet) where packet is an InvariantPacket in Inv(L).
    Morphisms are pairs (u, theta) where u: L' -> L is a LayerTransition and
    theta: packet' -> u*(packet) is a CertifiedInvariantMorphism in Inv(L').
    """

    def __init__(self, name: str) -> None:
        super().__init__(name)
        # Pullback maps: transition_name -> Callable[[InvariantPacket], InvariantPacket]
        self.pullbacks: Dict[str, Callable[[InvariantPacket], InvariantPacket]] = {}

    def register_pullback(
        self,
        transition_name: str,
        pullback_func: Callable[[InvariantPacket], InvariantPacket],
    ) -> None:
        self.pullbacks[transition_name] = pullback_func

    def check_transport_coherence(
        self,
        t1: LayerTransition,
        t2: LayerTransition,
        t_comp: LayerTransition,
        packet: InvariantPacket,
    ) -> Result:
        """Verify the transport coherence triangle / pentagon.

        Specifically, for t1: L1 -> L2 and t2: L2 -> L3:
        (t2 o t1)* (packet) == t1* (t2* (packet)).
        """
        # Get pullbacks
        pb1 = self.pullbacks.get(t1.name)
        pb2 = self.pullbacks.get(t2.name)
        pb_comp = self.pullbacks.get(t_comp.name)

        if not pb1 or not pb2 or not pb_comp:
            return Refusal("MissingPullbackDefinitions")

        # Validate each transition before comparing pathways.
        for transition in (t1, t2, t_comp):
            transition_check = transition.validate()
            if isinstance(transition_check, Refusal):
                return transition_check

        # Compute both pathways
        # Comp: (t2 o t1)* packet
        comp_packet = pb_comp(packet)

        # Iterated: t1* (t2* packet)
        iterated_packet = pb1(pb2(packet))

        # Compare packet metadata, not only computed values.
        if comp_packet.layer != iterated_packet.layer:
            return Refusal(
                reason="TransportCoherenceFailure",
                details=f"Composed layer {comp_packet.layer} != Iterated layer {iterated_packet.layer}",
            )

        if comp_packet.value_object != iterated_packet.value_object:
            return Refusal(
                reason="TransportCoherenceFailure",
                details=(
                    f"Composed value_object {comp_packet.value_object} != "
                    f"Iterated value_object {iterated_packet.value_object}"
                ),
            )

        if comp_packet.preserve != iterated_packet.preserve:
            return Refusal(
                reason="TransportCoherenceFailure",
                details=(
                    f"Composed preserve {comp_packet.preserve} != "
                    f"Iterated preserve {iterated_packet.preserve}"
                ),
            )

        # Check equivalence of computed values.
        comp_val = comp_packet.compute()
        iter_val = iterated_packet.compute()

        if comp_val != iter_val:
            return Refusal(
                reason="TransportCoherenceFailure",
                details=f"Composed value {comp_val} != Iterated value {iter_val}",
            )

        return Success(True)
