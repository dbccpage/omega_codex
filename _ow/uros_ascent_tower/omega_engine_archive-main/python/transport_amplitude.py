import math


class OperatorUniqueness:
    """Diagnostic transport-amplitude calculator with hard-coded assumptions.

    Encoded assumptions (all diagnostic, not derived here):
        - ``N = 3``: a minimal 3-site cyclic transport sector (the smallest
          nontrivial cycle); the primary angular cell is ``2*pi / N``.
        - edge degree / sector width: each site has ``edge_degree = 2`` (one
          incoming, one outgoing edge on the cycle), so the per-edge sector
          width is ``primary_cell / 2`` and the half-width ``bound`` is
          ``sector_width / 2``.
        - expected cycle amplitude ``3 / pi``: the reference value the bare
          amplitude is compared against for the N=3 cyclic transport.
        - spectral normalization: the transport operator is normalized by
          ``1 / pi`` (see related ``TransportAmplitude.get_physical_transport_operator``).
    These constants describe one fixed configuration; this stays diagnostic.
    """

    def __init__(self):
        self.N = 3

    def calculate_bounds(self) -> tuple[float, float]:
        primary_cell = (2 * math.pi) / self.N
        edge_degree = 2
        sector_width = primary_cell / edge_degree
        bound = sector_width / 2.0
        return bound, sector_width

    def bare_transport_amplitude(self) -> float:
        """
        Candidate transport amplitude:
        a = (1 / sector_width) * int_{-bound}^{bound} cos(theta) dtheta
        """
        bound, sector_width = self.calculate_bounds()
        integral_eval = math.sin(bound) - math.sin(-bound)
        return (1.0 / sector_width) * integral_eval
