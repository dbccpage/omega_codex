import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionDescent.Defs
import Gln.AnabelianGeometry.Foundations.Curves.ReductionDescent.PrimePowerDegreeSeparable
import Gln.AnabelianGeometry.Foundations.Curves.ReductionDescent.ResidueGaloisGroup
import Gln.AnabelianGeometry.Foundations.Curves.ReductionDescent.GaloisInvariants

noncomputable section

namespace PadicSections
namespace G

open PadicSections.V Pointwise

theorem reduction_isGalois_holds : GaloisGroupOfReduction := by
  intro E _ O F _ _ Fb _ _ l a hS hl hl0 Gd F' _ _ _ _ _ _ Fb' _ _ _ _ _ Gd' hdeg hcom huniq hred
    hfin
  have hσ : ∀ (σ : F' ≃ₐ[F] F') (x : F'), x ∈ Gd'.A → σ x ∈ Gd'.A :=
    fun σ x hx => galois_algEquiv_mem_of_unique_over Gd.A Gd'.A huniq hcom σ x hx
  letI iAB : Algebra Gd.A Gd'.A := (ValuationSubringMapOfComap Gd.A Gd'.A hcom).toAlgebra
  letI iAct : MulSemiringAction (F' ≃ₐ[F] F') Gd'.A := GaloisActionStableValuation Gd'.A hσ
  haveI iComm : SMulCommClass (F' ≃ₐ[F] F') Gd.A Gd'.A := smulCommClass_of_galois_stable Gd.A Gd'.A hcom hσ
  haveI iInv : Algebra.IsInvariant Gd.A Gd'.A (F' ≃ₐ[F] F') :=
    isInvariant_of_galois_stable Gd.A Gd'.A hcom hσ
  have hc : ∀ c : Gd.A, Gd'.res (algebraMap Gd.A Gd'.A c) = algebraMap Fb Fb' (Gd.res c) := by
    intro c
    have h1 := hred c.1 c.2
    have hm : algebraMap F F' c.1 ∈ Gd'.A := (algebraMap Gd.A Gd'.A c).2
    rw [Defs_red_mem Gd' hm, Defs_red_mem Gd c.2] at h1
    exact h1
  have hstab : ∀ g : F' ≃ₐ[F] F', g • RingHom.ker Gd'.res = RingHom.ker Gd'.res := by
    intro g
    haveI hmax : (RingHom.ker Gd'.res).IsMaximal := RingHom.ker_isMaximal_of_surjective _ Gd'.res_surj
    have hQ : RingHom.ker Gd'.res = IsLocalRing.maximalIdeal Gd'.A := IsLocalRing.eq_maximalIdeal hmax
    rw [hQ]
    ext b
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, IsLocalRing.mem_maximalIdeal,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff]
    exact not_congr (isUnit_map_iff (MulSemiringAction.toRingEquiv _ Gd'.A g⁻¹) b)
  have hlFb : (l : Fb) ≠ 0 := by
    intro h
    apply hl0
    apply (algebraMap (IsLocalRing.ResidueField O) Fb).injective
    rw [map_natCast, map_zero]; exact h
  haveI hsep : Algebra.IsSeparable Fb Fb' :=
    isSeparable_of_finrank_eq_prime_pow Fb Fb' l a hl hlFb (hfin.trans hdeg)
  have hcard : Nat.card (F' ≃ₐ[F] F') = Module.finrank Fb Fb' := by
    rw [IsGalois.card_aut_eq_finrank, hfin]
  obtain ⟨hG, φ, hφ⟩ := isGalois_residue_of_card_eq_finrank (F' ≃ₐ[F] F') Fb Fb' Gd.res Gd'.res Gd.res_surj
    Gd'.res_surj hc hstab hcard
  refine ⟨hG, φ, fun σ x hx => ?_⟩
  rw [Defs_red_mem Gd' hx, Defs_red_mem Gd' (hσ σ x hx)]
  exact hφ σ ⟨x, hx⟩

end G
end PadicSections
