import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ExponentOne.KummerExtensionAction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ExponentOne.DistinctConstants

noncomputable section

namespace PadicSections
namespace G

theorem kummerExtensionSeparable_holds : KummerExtensionSeparable := by
  intro p _ m c hck r hr hrp k u hu
  set R := RatFunc (ZMod p)
  have : CharP R p := charP_of_injective_algebraMap (algebraMap (ZMod p) R).injective p
  have hconst : ∀ x ∈ HE.kSet (K := R) p, IsSeparable R x := by
    intro x ⟨n, hn, hx⟩
    have hsep : (Polynomial.X ^ (p ^ n) - Polynomial.X : Polynomial R).Separable :=
      galois_poly_separable p (p ^ n) (dvd_pow_self p (by omega))
    have hroot : Polynomial.aeval x (Polynomial.X ^ (p ^ n) - Polynomial.X : Polynomial R) = 0 := by
      simp [hx]
    exact hsep.of_dvd (minpoly.dvd R x hroot)
  set K1 := HE.kz (F := ZMod p) p with hK1
  have : Algebra.IsSeparable R K1 := (IntermediateField.isSeparable_adjoin_iff_isSeparable (F := R) (E := HE.Cl R)
    (S := HE.kSet (K := R) p)).mpr hconst
  have : CharP K1 p := charP_of_injective_algebraMap (algebraMap R K1).injective p
  have hzzK : HE.ratFuncVariableInClosure (F := ZMod p) ∈ K1 := K1.algebraMap_mem _
  have hcK : ∀ i, c i ∈ K1 := fun i => IntermediateField.subset_adjoin _ _ (hck i)
  have haK : (∏ i, (HE.ratFuncVariableInClosure (F := ZMod p) - c i) ^ (k i)) ∈ K1 :=
    prod_mem (fun i _ => zpow_mem (sub_mem hzzK (hcK i)) _)
  have ha0 : (∏ i, (HE.ratFuncVariableInClosure (F := ZMod p) - c i) ^ (k i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => zpow_ne_zero _ (variableNotConstant_holds p (c i) (hck i)))
  set a' : K1 := ⟨_, haK⟩ with ha'
  have ha'0 : a' ≠ 0 := by
    intro h; apply ha0; have := congrArg (fun y : K1 => (y : HE.Cl R)) h; simpa [ha'] using this
  have hr0 : (r : K1) ≠ 0 := by
    intro h
    have := (CharP.cast_eq_zero_iff K1 p r).mp h
    exact hrp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hr).mp this).symm
  have hsepu : IsSeparable K1 u := by
    have hsep := Polynomial.separable_X_pow_sub_C a' hr0 ha'0
    have hroot : Polynomial.aeval u (Polynomial.X ^ r - Polynomial.C a') = 0 := by
      rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hu]
      rw [sub_eq_zero]; rfl
    exact hsep.of_dvd (minpoly.dvd K1 u hroot)
  have hsepR : IsSeparable R u := IsSeparable.of_algebra_isSeparable_of_isSeparable (F := R) hsepu
  have hle : kummerExtensionField p u ≤ separableClosure R (HE.Cl R) := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro y hy
    rcases hy with hy | hy
    · exact hconst y hy
    · rw [Set.mem_singleton_iff] at hy; rw [hy]; exact hsepR
  intro x hx
  exact hle hx

end G
end PadicSections
