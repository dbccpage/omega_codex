import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionSubfields.GaloisFundamentalIdentity
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.IntegralClosureAction
import Gln.AnabelianGeometry.Foundations.Curves.PlacesAndDivisors.FundamentalIdentity
import Gln.AnabelianGeometry.Foundations.Curves.DivisorOfNorm.ResidueFieldCard
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.AutomorphismCount
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.DecompositionGroup
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.RestrictionToConstants

noncomputable section
open scoped Classical Pointwise

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open PadicSections.B PadicSections.H IsDedekindDomain

section

variable {K F' F : Type} [Field K] [Field F'] [Field F] [Algebra K F'] [Algebra K F]
  [Algebra F' F] [IsScalarTower K F' F] [FiniteDimensional F' F] [IsGalois F' F]
  (P : HPlace K F') [Algebra P.1 F] [IsScalarTower P.1 F' F] [IsDiscreteValuationRing P.1]

set_option linter.unusedSectionVars false

attribute [local instance] isDedekindDomain_integralClosure_place isFractionRing_integralClosure_place finite_integralClosure_place isTorsionFree_integralClosure

theorem constantExtension_decomposition_bound [Finite K] (hK : IsFunField K F') {ka' : Type} [Field ka'] [Algebra K ka']
    [Algebra ka' F] (m : ℕ) (hm : 1 ≤ m) (hcard : Nat.card ka' = Nat.card K ^ m)
    (hcl : Subfield.closure (Set.range (algebraMap F' F) ∪ Set.range (algebraMap ka' F)) = ⊤)
    (Q0 : HPlace K F) (hQ0 : LNormA_res (F' := F') Q0 = P) :
    (heightOnePrimeOfPlaceAbove P Q0 hQ0).asIdeal.ramificationIdx P.1 *
      (heightOnePrimeOfPlaceAbove P Q0 hQ0).asIdeal.inertiaDeg P.1 * Nat.gcd m P.deg ≤ m := by
  classical
  have hq : 2 ≤ Nat.card K := Finite.one_lt_card
  haveI : Finite ka' := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ (by omega))
  let B := integralClosure P.1 F
  letI := IsIntegralClosure.MulSemiringAction P.1 F' F B
  haveI : Module.Free P.1 B := Module.free_of_finite_type_torsion_free'
  haveI : IsGaloisGroup (F ≃ₐ[F'] F) P.1 B := IsGaloisGroup.of_isFractionRing _ P.1 B F' F
  set p := IsLocalRing.maximalIdeal P.1
  set P0 := (heightOnePrimeOfPlaceAbove P Q0 hQ0).asIdeal
  haveI := (heightOnePrimeOfPlaceAbove P Q0 hQ0).isPrime
  haveI hlo : P0.LiesOver p := LNormC_liesOver (O := P.1) _
  haveI hfin : Finite (P.1 ⧸ p) := PuncturedLineFrobeniusOrbits.finite_residueField_of_isFunField hK P
  haveI : Finite p.ResidueField :=
    Finite.of_surjective _ (Ideal.bijective_algebraMap_quotient_residueField p).2
  have hst := Ideal.card_stabilizer_eq (G := F ≃ₐ[F'] F) p P0
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx p P0 (F ≃ₐ[F'] F),
    ← Ideal.inertiaDegIn_eq_inertiaDeg p P0 (F ≃ₐ[F'] F), ← hst]
  set g := Nat.gcd m P.deg with hg
  haveI := Fintype.ofFinite K
  obtain ⟨n0, hp0, hcK⟩ := FiniteField.card K (ringChar K)
  set p0 := ringChar K
  haveI : Fact p0.Prime := ⟨hp0⟩
  haveI : CharP ka' p0 := charP_of_injective_algebraMap (algebraMap K ka').injective p0
  haveI : ExpChar ka' p0 := ExpChar.prime hp0
  have hqK : Nat.card K = p0 ^ (n0 : ℕ) := by rw [Nat.card_eq_fintype_card, hcK]
  have hd : Nat.card (P.1 ⧸ p) = Nat.card K ^ P.deg := (card_pow_deg_eq_card_residueField (k := K) P hfin).symm
  have hc2 : 2 ≤ Nat.card (P.1 ⧸ p) := Finite.one_lt_card
  have hdeg1 : 1 ≤ P.deg := by
    rcases Nat.eq_zero_or_pos P.deg with h0 | h0
    · rw [hd, h0, pow_zero] at hc2; omega
    · exact h0
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hgm : g ∣ m := Nat.gcd_dvd_left _ _
  have hgd : g ∣ P.deg := Nat.gcd_dvd_right _ _
  set Q' := p0 ^ ((n0 : ℕ) * g)
  have hn0 : 1 ≤ (n0 : ℕ) := n0.2
  have hQ2 : 2 ≤ Q' := Nat.one_lt_pow (by positivity) hp0.one_lt
  have hN : Nat.card (P.1 ⧸ p) = Q' ^ (P.deg / g) := by
    rw [hd, hqK, ← pow_mul, ← pow_mul, mul_assoc, Nat.mul_div_cancel' hgd]
  have hcard' : Nat.card ka' = Q' ^ (m / g) := by
    rw [hcard, hqK, ← pow_mul, ← pow_mul, mul_assoc, Nat.mul_div_cancel' hgm]
  have hk : 1 ≤ m / g := Nat.div_pos (Nat.le_of_dvd (by omega) hgm) hgpos
  have h2 : 2 ≤ Q' ^ (P.deg / g) := by rw [← hN]; exact hc2
  let S := {σ : F ≃ₐ[F'] F // ∀ a : ka', a ^ Q' = a → σ (algebraMap ka' F a) = algebraMap ka' F a}
  have hS : Nat.card S ≤ m / g := by
    refine card_le_of_ringHom_fixing_subfield (F := ka') p0 ((n0 : ℕ) * g) (m / g) hk hQ2 hcard' S
      (fun s => autRestrictConstants (K := F') s.1) ?_ ?_
    · intro s t h
      exact Subtype.ext (autRestrictConstants_inj hcl h)
    · intro s a ha
      exact (algebraMap ka' F).injective (by rw [autRestrictConstants_spec, s.2 a ha])
  have hB : ∀ a : ka', IsIntegral P.1 (algebraMap ka' F a) := by
    intro a
    by_cases ha0 : a = 0
    · rw [ha0, map_zero]; exact isIntegral_zero
    · haveI := Fintype.ofFinite ka'
      have hc1 : 0 < Fintype.card ka' - 1 := by
        have : 2 ≤ Fintype.card ka' := by rw [← Nat.card_eq_fintype_card]; exact Finite.one_lt_card
        omega
      refine IsIntegral.of_pow hc1 ?_
      rw [← map_pow, FiniteField.pow_card_sub_one_eq_one a ha0, map_one]
      exact isIntegral_one
  have hmax : P0.IsMaximal := (heightOnePrimeOfPlaceAbove P Q0 hQ0).isMaximal
  have hlo' : P0.comap (algebraMap P.1 B) = p := hlo.over.symm
  have hstab : Nat.card (MulAction.stabilizer (F ≃ₐ[F'] F) P0) ≤ Nat.card S := by
    refine Nat.card_le_card_of_injective
      (fun σ => ⟨σ.1, fun a ha => decomposition_fixes_const_of_pow_eq_self P (algebraMap ka' F) hB
        (fun τ b => exists_const_eq_algEquiv_const τ b) P0 hmax hlo' Q' (P.deg / g) hN h2 σ.1
        (MulAction.mem_stabilizer_iff.1 σ.2) a ha⟩) ?_
    intro σ τ h
    have h' := congrArg Subtype.val h
    exact Subtype.ext h'
  calc Nat.card (MulAction.stabilizer (F ≃ₐ[F'] F) P0) * g ≤ (m / g) * g :=
        Nat.mul_le_mul_right _ (hstab.trans hS)
    _ = m := Nat.div_mul_cancel hgm

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
