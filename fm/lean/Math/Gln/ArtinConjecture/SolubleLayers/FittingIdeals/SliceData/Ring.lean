import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs

namespace ArtinSoluble.R

open IsLocalRing

structure SliceRing (p : ℕ) [Fact p.Prime] (d : ℕ) where
  Λ : Type
  [commRing : CommRing Λ]
  [isDomain : IsDomain Λ]
  [isNoetherianRing : IsNoetherianRing Λ]
  [isLocalRing : IsLocalRing Λ]
  [isAdicComplete : IsAdicComplete (maximalIdeal Λ) Λ]
  [isIntegrallyClosed : IsIntegrallyClosed Λ]
  [charZero : CharZero Λ]
  [algebra : Algebra ℤ_[p] Λ]
  𝔓 : Ideal Λ
  [isPrime : 𝔓.IsPrime]
  height_eq : 𝔓.height = 1
  p_mem : (p : Λ) ∈ 𝔓
  𝔽 : Type
  [field : Field 𝔽]
  [charP : CharP 𝔽 p]
  [isAlgClosed : IsAlgClosed 𝔽]
  axis : MvPowerSeries (Fin d) 𝔽 →+* Λ ⧸ 𝔓
  axis_injective : Function.Injective axis
  axis_finite : axis.Finite

namespace SliceRing

attribute [instance] commRing isDomain isNoetherianRing isLocalRing isAdicComplete isIntegrallyClosed
  charZero algebra isPrime field charP isAlgClosed

variable {p : ℕ} [Fact p.Prime] {d : ℕ} (A : SliceRing p d)

abbrev Λbar : Type := A.Λ ⧸ A.𝔓

noncomputable def axis₀ : MvPowerSeries (Fin d) (ZMod p) →+* A.Λbar :=
  A.axis.comp (MvPowerSeries.map (ZMod.castHom (dvd_refl p) A.𝔽))

instance : CharP A.Λbar p :=
  (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    simpa using Ideal.Quotient.eq_zero_iff_mem.2 A.p_mem)

instance : IsLocalRing A.Λbar :=
  IsLocalRing.of_surjective' (Ideal.Quotient.mk A.𝔓) Ideal.Quotient.mk_surjective

theorem 𝔓_le : A.𝔓 ≤ maximalIdeal A.Λ := le_maximalIdeal A.isPrime.ne_top

theorem p_mem_maximalIdeal : (p : A.Λ) ∈ maximalIdeal A.Λ := A.𝔓_le A.p_mem

class Principal where
  u : A.Λ
  span_u : A.𝔓 = Ideal.span {u}
  normal : IsIntegrallyClosed A.Λbar
  bigCM : CA.HasBigCM A.Λ

def u [h : A.Principal] : A.Λ := h.u

theorem span_u [h : A.Principal] : A.𝔓 = Ideal.span {A.u} := h.span_u

instance [h : A.Principal] : IsIntegrallyClosed A.Λbar := h.normal

instance [h : A.Principal] : CA.HasBigCM A.Λ := h.bigCM

theorem u_mem [A.Principal] : A.u ∈ A.𝔓 := A.span_u ▸ Ideal.mem_span_singleton_self _

theorem u_dvd_p [A.Principal] : A.u ∣ (p : A.Λ) := Ideal.mem_span_singleton.1 (A.span_u ▸ A.p_mem)

theorem u_ne_zero [A.Principal] : A.u ≠ 0 := fun h => by
  have := A.u_dvd_p
  rw [h, zero_dvd_iff] at this
  exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast this)

end SliceRing

end ArtinSoluble.R
