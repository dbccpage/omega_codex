import Mathlib
import Gln.AlgebraicGeometry.Resolution.Derivations.DerivativeIdeal
import Gln.AlgebraicGeometry.Resolution.Derivations.LogDerivativeIdeal
import Gln.AlgebraicGeometry.Resolution.Derivations.QuotientDerivation

namespace Hironaka

variable (k : Type*) [CommRing k] {S T : Type*} [CommRing S] [CommRing T]
  [Algebra k S] [Algebra k T]

theorem map_logDerivIdeal_ker_le_derivIdeal_map (f : S →ₐ[k] T)
    (hf : Function.Surjective f) (J : Ideal S) :
    Ideal.map f.toRingHom (logDerivIdeal k (RingHom.ker f.toRingHom) J)
      ≤ derivIdeal k (Ideal.map f.toRingHom J) := by
  rw [Ideal.map_le_iff_le_comap, logDerivIdeal_le_iff]
  constructor
  · intro x hx
    rw [Ideal.mem_comap]
    exact le_derivIdeal k (Ideal.map f.toRingHom J) (Ideal.mem_map_of_mem f.toRingHom hx)
  · intro D hD x hx
    have hD' : ∀ s ∈ RingHom.ker f.toRingHom, D s ∈ RingHom.ker f.toRingHom :=
      (mem_tangentDerivations k (RingHom.ker f.toRingHom) D).mp hD
    have hmem : f x ∈ Ideal.map f.toRingHom J := Ideal.mem_map_of_mem f.toRingHom hx
    have h2 := derivation_apply_mem_derivIdeal k (Ideal.map f.toRingHom J)
      (inducedDerivation f hf D hD') hmem
    rw [inducedDerivation_apply] at h2
    rw [Ideal.mem_comap]
    exact h2

theorem map_logDerivIdealIter_ker_le_derivIdealIter_map (f : S →ₐ[k] T)
    (hf : Function.Surjective f) (r : ℕ) (J : Ideal S) :
    Ideal.map f.toRingHom (logDerivIdealIter k (RingHom.ker f.toRingHom) r J)
      ≤ derivIdealIter k r (Ideal.map f.toRingHom J) := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
      rw [logDerivIdealIter_succ, derivIdealIter_succ]
      exact (map_logDerivIdeal_ker_le_derivIdeal_map k f hf _).trans (derivIdeal_mono k ih)

theorem map_logDerivIdeal_le_derivIdeal_map_of_eq_ker (f : S →ₐ[k] T)
    (hf : Function.Surjective f) {P : Ideal S} (hP : P = RingHom.ker f.toRingHom)
    (J : Ideal S) :
    Ideal.map f.toRingHom (logDerivIdeal k P J) ≤ derivIdeal k (Ideal.map f.toRingHom J) := by
  subst hP
  exact map_logDerivIdeal_ker_le_derivIdeal_map k f hf J

theorem map_logDerivIdealIter_le_derivIdealIter_map_of_eq_ker (f : S →ₐ[k] T)
    (hf : Function.Surjective f) {P : Ideal S} (hP : P = RingHom.ker f.toRingHom)
    (r : ℕ) (J : Ideal S) :
    Ideal.map f.toRingHom (logDerivIdealIter k P r J)
      ≤ derivIdealIter k r (Ideal.map f.toRingHom J) := by
  subst hP
  exact map_logDerivIdealIter_ker_le_derivIdealIter_map k f hf r J

end Hironaka
