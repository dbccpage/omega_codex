"""Tests for Tier 0 — Score semiring and Latch profunctor."""
from __future__ import annotations

from anomalon_kernel.domain.invariants.bedrock import Bedrock, GenesisLedger
from anomalon_kernel.domain.invariants.latch import Latch, Score, equals, in_range, size_le


class TestScore:
    """Score semiring laws and behavior."""

    def test_clamp_above(self) -> None:
        assert Score(1.5).v == 1.0

    def test_clamp_below(self) -> None:
        assert Score(-0.3).v == 0.0

    def test_identity_one(self) -> None:
        assert Score.one().v == 1.0

    def test_identity_zero(self) -> None:
        assert Score.zero().v == 0.0

    # -- Semiring laws --------------------------------------------------

    def test_additive_identity(self) -> None:
        """a ⊕ 0 == a."""
        a = Score(0.7)
        assert (a | Score.zero()).v == a.v

    def test_multiplicative_identity(self) -> None:
        """a ⊗ 1 == a."""
        a = Score(0.7)
        assert (a & Score.one()).v == a.v

    def test_additive_commutative(self) -> None:
        """a ⊕ b == b ⊕ a."""
        a, b = Score(0.3), Score(0.8)
        assert (a | b).v == (b | a).v

    def test_multiplicative_commutative(self) -> None:
        """a ⊗ b == b ⊗ a."""
        a, b = Score(0.3), Score(0.8)
        assert (a & b).v == (b & a).v

    def test_additive_associative(self) -> None:
        """(a ⊕ b) ⊕ c == a ⊕ (b ⊕ c)."""
        a, b, c = Score(0.2), Score(0.5), Score(0.9)
        assert ((a | b) | c).v == (a | (b | c)).v

    def test_multiplicative_associative(self) -> None:
        """(a ⊗ b) ⊗ c == a ⊗ (b ⊗ c)."""
        a, b, c = Score(0.2), Score(0.5), Score(0.9)
        assert ((a & b) & c).v == (a & (b & c)).v

    def test_idempotent_add(self) -> None:
        """a ⊕ a == a."""
        a = Score(0.6)
        assert (a | a).v == a.v

    def test_idempotent_mul(self) -> None:
        """a ⊗ a == a."""
        a = Score(0.6)
        assert (a & a).v == a.v

    def test_annihilation(self) -> None:
        """a ⊗ 0 == 0."""
        a = Score(0.9)
        assert (a & Score.zero()).v == 0.0

    def test_passed_property(self) -> None:
        assert Score.one().passed
        assert not Score(0.5).passed
        assert not Score.zero().passed


class TestLatch:
    """Latch profunctor laws and composition."""

    def test_measure(self) -> None:
        latch = Latch(lambda x: x * 2)
        assert latch.measure(5) == 10

    # -- Profunctor laws -----------------------------------------------

    def test_dimap_identity(self) -> None:
        """dimap(id, id) ≡ id."""
        latch = Latch(lambda x: x + 1)
        mapped = latch.dimap(lambda x: x, lambda x: x)
        assert latch.measure(5) == mapped.measure(5)

    def test_dimap_composition(self) -> None:
        """dimap(f, g) . dimap(h, k) ≡ dimap(h∘f, g∘k)."""
        base = Latch(lambda x: x * 2)

        # Step-wise
        step1 = base.dimap(lambda x: x + 1, lambda x: x * 3)
        step2 = step1.dimap(lambda x: x * 10, lambda x: x - 1)

        # Composed
        composed = base.dimap(
            lambda x: (x * 10) + 1,  # h ∘ f
            lambda x: (x * 3) - 1,   # g ∘ k (outer applied to inner result)
        )

        # Both should yield the same result
        assert step2.measure(2) == composed.measure(2)

    def test_then_parallel(self) -> None:
        """Parallel composition with min combiner."""
        l1 = Latch(lambda x: Score(0.8 if x > 0 else 0.2))
        l2 = Latch(lambda x: Score(0.6 if x > 0 else 0.1))
        combined = l1.then(l2, lambda a, b: a & b)
        result = combined.measure(1)
        assert result.v == 0.6

    def test_compose_sequential(self) -> None:
        """Sequential Kleisli-style composition."""
        l1 = Latch(lambda x: x + 10)
        l2 = Latch(lambda x: x * 2)
        composed = l1.compose(l2)
        assert composed.measure(5) == 30  # (5 + 10) * 2


class TestBuiltinLatches:
    """Built-in latch constructors."""

    def test_size_le(self) -> None:
        g = GenesisLedger()
        g.register("MAX_SIZE", Bedrock.from_str("MAX_SIZE=5"))
        latch = size_le("MAX_SIZE", g)
        assert latch.measure(b"abc").passed        # 3 <= 5
        assert not latch.measure(b"toolong").passed # 7 > 5

    def test_equals(self) -> None:
        g = GenesisLedger()
        g.register("EXPECTED", Bedrock.from_str("EXPECTED=hello"))
        latch = equals("EXPECTED", g)
        assert latch.measure(b"hello").passed
        assert not latch.measure(b"world").passed

    def test_in_range(self) -> None:
        g = GenesisLedger()
        g.register("RANGE", Bedrock.from_str("RANGE=1..10"))
        latch = in_range("RANGE", g)
        assert latch.measure(5).passed
        assert latch.measure(1).passed
        assert latch.measure(10).passed
        assert not latch.measure(0).passed
        assert not latch.measure(11).passed
