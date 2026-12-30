import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Localization.FractionRing

namespace Science

theorem MinimalModels.exists_derivation_extend {R S T N : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T] [Algebra.FormallyEtale S T]
    [AddCommGroup N] [Module R N] [Module S N] [Module T N] [IsScalarTower R S N]
    [IsScalarTower S T N] [IsScalarTower R T N] (d : Derivation R S N) :
    ∃ d' : Derivation R T N, ∀ s, d' (algebraMap S T s) = d s := by
  have h := KaehlerDifferential.isBaseChange_of_formallyEtale R S T
  refine ⟨(h.lift d.liftKaehlerDifferential).compDer (KaehlerDifferential.D R T), fun s ↦ ?_⟩
  change h.lift d.liftKaehlerDifferential (KaehlerDifferential.D R T (algebraMap S T s)) = _
  rw [← KaehlerDifferential.map_D R R S T, ← d.liftKaehlerDifferential_comp_D s]
  exact h.lift_eq _ _

theorem AxSchanuel.exists_extension_fractionRing {R S k : Type*} [CommRing R] [CommRing S] [Field k] [Algebra R S]
    [Algebra R k] [Algebra S k] [IsScalarTower R S k] [IsFractionRing S k] (d : Derivation R S S) :
    ∃ dk : Derivation R k k, ∀ a, dk (algebraMap S k a) = algebraMap S k (d a) := by
  have : Algebra.FormallyEtale S k := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors S)
  obtain ⟨d', h⟩ := MinimalModels.exists_derivation_extend (T := k) ((Algebra.linearMap S k).compDer d)
  exact ⟨d', fun a => by simpa using h a⟩

end Science
