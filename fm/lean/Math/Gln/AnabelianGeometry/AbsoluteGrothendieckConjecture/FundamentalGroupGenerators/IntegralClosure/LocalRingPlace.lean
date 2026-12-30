import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.IntegralClosure.PrimitiveElement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.IntermediateStatements

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators.IntegralClosureInertia
open Polynomial
noncomputable section

attribute [local instance 10] polAlg

variable {L : Type} [Field L] [Algebra (RatFunc ℂ) L] [Algebra ℂ L] [IsScalarTower ℂ (RatFunc ℂ) L]
  [FiniteDimensional (RatFunc ℂ) L] [IsGalois (RatFunc ℂ) L]

theorem isDedekindDomain_Rg : IsDedekindDomain (PolynomialIntegralClosure₂ L) := integralClosure.isDedekindDomain ℂ[X] (RatFunc ℂ) L

def polynomialToIntegralClosure (c : ℂ[X]) : PolynomialIntegralClosure₂ L := ⟨algebraMap ℂ[X] L c, isIntegral_algebraMap⟩

theorem x_sub (c : ℂ) : ((xg L - algebraMap ℂ (PolynomialIntegralClosure₂ L) c : PolynomialIntegralClosure₂ L) : L) = algebraMap ℂ[X] L (X - C c) := by
  rw [← coe_aeval, map_sub, aeval_X, aeval_C]

theorem x_sub_ne (c : ℂ) : (xg L - algebraMap ℂ (PolynomialIntegralClosure₂ L) c : PolynomialIntegralClosure₂ L) ≠ 0 := fun h => by
  have h1 : ((xg L - algebraMap ℂ (PolynomialIntegralClosure₂ L) c : PolynomialIntegralClosure₂ L) : L) = 0 := by rw [h]; rfl
  rw [x_sub] at h1
  exact X_sub_C_ne_zero c (polAlg_inj (h1.trans (map_zero _).symm))

theorem frac (z : L) : ∃ p q : PolynomialIntegralClosure₂ L, q ≠ 0 ∧ z * (q : L) = p := by
  obtain ⟨c, hc, hi⟩ := exists_mult z
  refine ⟨⟨_, hi⟩, polynomialToIntegralClosure c, fun h => hc (polAlg_inj (show algebraMap ℂ[X] L c = algebraMap ℂ[X] L 0 from
    (congrArg Subtype.val h).trans (map_zero _).symm)), mul_comm _ _⟩

def LocalSubringAtPoint (P : PolynomialIntegralClosure₂ L →ₐ[ℂ] ℂ) : Subring L where
  carrier := {z | ∃ a b : PolynomialIntegralClosure₂ L, P b ≠ 0 ∧ z * b = a}
  mul_mem' := by
    rintro z w ⟨a, b, hb, h⟩ ⟨a', b', hb', h'⟩
    refine ⟨a * a', b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_⟩
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, ← h, ← h']; ring
  one_mem' := ⟨1, 1, by rw [map_one]; exact one_ne_zero, by simp⟩
  add_mem' := by
    rintro z w ⟨a, b, hb, h⟩ ⟨a', b', hb', h'⟩
    refine ⟨a * b' + a' * b, b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_⟩
    rw [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_mul, ← h, ← h']; ring
  zero_mem' := ⟨0, 1, by rw [map_one]; exact one_ne_zero, by simp⟩
  neg_mem' := by
    rintro z ⟨a, b, hb, h⟩
    exact ⟨-a, b, hb, by rw [Subalgebra.coe_neg, ← h]; ring⟩

theorem mem_or_inv_mem_localRing (P : PolynomialIntegralClosure₂ L →ₐ[ℂ] ℂ) (z : L) : z ∈ LocalSubringAtPoint P ∨ z⁻¹ ∈ LocalSubringAtPoint P := by
  classical
  let _ := isDedekindDomain_Rg (L := L)
  set m : Ideal (PolynomialIntegralClosure₂ L) := RingHom.ker P with hm
  have hmax : m.IsMaximal := RingHom.ker_isMaximal_of_surjective P fun c => ⟨algebraMap ℂ _ c, P.commutes c⟩
  have := hmax.isPrime
  have hne : m ≠ ⊥ := fun h => x_sub_ne (L := L) (P (xg L)) (by
    have : xg L - algebraMap ℂ (PolynomialIntegralClosure₂ L) (P (xg L)) ∈ m := by
      rw [hm, RingHom.mem_ker, map_sub, AlgHom.commutes]; simp
    rwa [h, Ideal.mem_bot] at this)
  let _ : IsDomain (Localization.AtPrime m) :=
    IsLocalization.isDomain_localization m.primeCompl_le_nonZeroDivisors
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (PolynomialIntegralClosure₂ L) hne (Localization.AtPrime m)
  by_cases hz : z = 0
  · left; rw [hz]; exact zero_mem _
  obtain ⟨p, q, hq, hpq⟩ := frac z
  have hq' : (q : L) ≠ 0 := fun h => hq (Subtype.ext h)
  have hp : (p : L) ≠ 0 := by rw [← hpq]; exact mul_ne_zero hz hq'
  have hs : ∀ s : m.primeCompl, P s ≠ 0 := fun s h0 => s.2 (RingHom.mem_ker.2 h0)
  obtain ⟨c, hc | hc⟩ := ValuationRing.cond (algebraMap (PolynomialIntegralClosure₂ L) (Localization.AtPrime m) p)
    (algebraMap (PolynomialIntegralClosure₂ L) (Localization.AtPrime m) q)
  · obtain ⟨⟨c1, s⟩, hcs⟩ := IsLocalization.mk'_surjective m.primeCompl c
    dsimp only at hcs
    subst hcs
    have h1 : p * c1 = q * s := IsLocalization.injective (Localization.AtPrime m)
      m.primeCompl_le_nonZeroDivisors (by rw [map_mul, map_mul, ← hc, mul_assoc, IsLocalization.mk'_spec])
    have h2 : (p : L) * c1 = q * ((s : PolynomialIntegralClosure₂ L) : L) := by
      rw [← Subalgebra.coe_mul, ← Subalgebra.coe_mul, h1]
    right
    refine ⟨c1, s, hs s, ?_⟩
    apply mul_right_cancel₀ hp
    linear_combination (-(z⁻¹ * ((s : PolynomialIntegralClosure₂ L) : L))) * hpq + (((s : PolynomialIntegralClosure₂ L) : L) * q) * (inv_mul_cancel₀ hz) - h2
  · obtain ⟨⟨c1, s⟩, hcs⟩ := IsLocalization.mk'_surjective m.primeCompl c
    dsimp only at hcs
    subst hcs
    have h1 : q * c1 = p * s := IsLocalization.injective (Localization.AtPrime m)
      m.primeCompl_le_nonZeroDivisors (by rw [map_mul, map_mul, ← hc, mul_assoc, IsLocalization.mk'_spec])
    have h2 : (q : L) * c1 = p * ((s : PolynomialIntegralClosure₂ L) : L) := by
      rw [← Subalgebra.coe_mul, ← Subalgebra.coe_mul, h1]
    left
    refine ⟨c1, s, hs s, ?_⟩
    apply mul_right_cancel₀ hq'
    linear_combination ((s : PolynomialIntegralClosure₂ L) : L) * hpq - h2

def ValuationRingAtPoint (P : PolynomialIntegralClosure₂ L →ₐ[ℂ] ℂ) : ValuationSubring L := { LocalSubringAtPoint P with mem_or_inv_mem' := mem_or_inv_mem_localRing P }

theorem place_of (P : PolynomialIntegralClosure₂ L →ₐ[ℂ] ℂ) : ∃ V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place ℂ L,
    ∀ z : L, z ∈ V.1 ↔ ∃ a b : PolynomialIntegralClosure₂ L, P b ≠ 0 ∧ z * b = a := by
  refine ⟨Subtype.mk (ValuationRingAtPoint P) ⟨fun c => ⟨algebraMap ℂ (PolynomialIntegralClosure₂ L) c, 1, by simp, by simp⟩, fun h => ?_⟩,
    fun z => Iff.rfl⟩
  have hz0 : ((xg L - algebraMap ℂ (PolynomialIntegralClosure₂ L) (P (xg L)) : PolynomialIntegralClosure₂ L) : L) ≠ 0 := fun h0 =>
    x_sub_ne (P (xg L)) (Subtype.ext h0)
  have hmem : ((xg L - algebraMap ℂ (PolynomialIntegralClosure₂ L) (P (xg L)) : PolynomialIntegralClosure₂ L) : L)⁻¹ ∈ ValuationRingAtPoint P := by
    rw [h]; exact ValuationSubring.mem_top _
  obtain ⟨a, b, hb, hab⟩ := hmem
  apply hb
  have h1 : b = (xg L - algebraMap ℂ (PolynomialIntegralClosure₂ L) (P (xg L))) * a := Subtype.ext (by
    rw [Subalgebra.coe_mul, ← hab, ← mul_assoc, mul_inv_cancel₀ hz0, one_mul])
  rw [h1, map_mul, map_sub, AlgHom.commutes]
  simp

end
end AbsoluteGrothendieck.CurveFundamentalGroupGenerators.IntegralClosureInertia
