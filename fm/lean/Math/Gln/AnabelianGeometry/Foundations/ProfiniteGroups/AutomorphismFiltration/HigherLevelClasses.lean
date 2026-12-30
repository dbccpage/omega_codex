import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.AutomorphismFiltration.HigherLevelStatement
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.Lemmas
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.CharacterSeparation
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.ConjugationPower

noncomputable section

namespace PadicSections
namespace G
namespace AutFiltrationInduction

open NrLE GenusZeroNumberField

theorem higher_level_class_identity : HigherLevelClassIdentity := by
  intro l _ D _ _ _ _ _ I _ _ x i0 ch hne hD j hj B P Q G hB hP hE V hV n hn hdiv
  have hG : Gen x := hD.2.2.1
  have hCe : Ce x := hD.2.2.2.1
  have hA : IsDualCharacterFamily₂ l x ch := hD.2.2.2.2.2.1
  have hAb : AbelianizationIndependence x := (padicCharactersFirstFiltrationStep_holds l D I x i0 ch hA hne hD.1).1 hD.2.2.2.2.2.2.2
  have e1 := conjugatorClassMultiplicative_holds D I x i0 hG hCe hAb hne
  obtain ⟨fB, hfB⟩ := hB
  obtain ⟨fE, hfE⟩ := hE
  set E := P.symm.trans (B.symm.trans P) with hEdef
  obtain ⟨f', hf'C, hf'2⟩ := conjugatorClassUnderConjugation_holds D I x i0 hG P Q G hP j (by omega) E fE hfE
  have hBsC := conjugatorFamily_symm hfB
  have hf'B : ConjugatorsAgreeModCentralTerm x i0 j B.symm f' := by
    refine ⟨fun i => ?_, hf'C.2⟩
    rw [← hf'C.1 i]
    show B.symm (x i) = P.symm (P (B.symm (P.symm (P (x i)))))
    simp
  have hfeq : f' = fun i => B.symm (fB i)⁻¹ := (e1.1 j hj B.symm f' _ hf'B hBsC)
  subst hfeq
  have h5a := (e1.2.2.2.2.1 j hj B B.symm fB (fun i => B.symm (fB i)⁻¹) hfB hBsC).2
  have h5b := e1.2.2.2.2.1 j hj E B fE fB hfE hfB
  refine ⟨_, h5b.1, fun i => ?_⟩
  have := closedLowerCentralSeries_normal (G := D) (j + 1)
  set a := fB i * (fB i0)⁻¹ with ha
  have E2 := QuotientGroup.eq.2 (h5a i)
  have E1 := QuotientGroup.eq.2 (hf'2 i)
  have E3 := QuotientGroup.eq.2 (h5b.2 i)
  simp only [ContinuousMulEquiv.apply_symm_apply, inv_mul_cancel, mul_inv_cancel,
    QuotientGroup.mk_mul, QuotientGroup.mk_one, QuotientGroup.mk_inv, QuotientGroup.mk_pow] at E1 E2 E3
  obtain ⟨k, hk⟩ := hdiv
  set c := (a ^ (-k)) ^ n with hc
  have hcV : c ∈ V := hn _
  have hcq : (QuotientGroup.mk c : D ⧸ ClosedLowerCentralTerm D (j + 1)) =
      QuotientGroup.mk (E (fB i) * fE i * (E (fB i0) * fE i0)⁻¹) := by
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, ← E3, ← E1]
    have hA2 : (QuotientGroup.mk (B.symm (fB i)⁻¹) : D ⧸ ClosedLowerCentralTerm D (j + 1)) *
        (QuotientGroup.mk (B.symm (fB i0)⁻¹))⁻¹ = (QuotientGroup.mk a)⁻¹ := by
      rw [ha, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      exact eq_inv_of_mul_eq_one_left E2
    rw [hA2, hc, QuotientGroup.mk_pow, QuotientGroup.mk_zpow, ← zpow_natCast, ← zpow_mul, inv_pow,
      ← zpow_natCast, ← zpow_neg]
    rw [ha, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    rw [show -k * (n : ℤ) = 1 + -((Q ^ j : ℕ) : ℤ) by push_cast; linarith, zpow_add, zpow_one]
  have hmem := QuotientGroup.eq.1 hcq
  have : E (fB i) * fE i * (E (fB i0) * fE i0)⁻¹ = c * (c⁻¹ * (E (fB i) * fE i * (E (fB i0) * fE i0)⁻¹)) := by group
  rw [this, sup_comm]
  exact Subgroup.mul_mem_sup hcV hmem

end AutFiltrationInduction
end G
end PadicSections
