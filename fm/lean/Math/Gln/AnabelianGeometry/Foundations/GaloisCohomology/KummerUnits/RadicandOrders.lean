import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerUnits.Statement
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityTame.RadicandOrderDivisibility
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityGlobal.ConstantExtensionUniformizer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AbsoluteProL.DivisorOfFunction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.ValuationExtension

noncomputable section

namespace PadicSections
namespace G
namespace SUnitKummerRepresentation

open HE FunctionFieldLFunctionRoots

theorem kummer_radicand_order_dvd_holds : KummerRadicandOrderDivisible := by
  intro p hp ka' K _ _ _ _ _ hK M hM hpM f hf0 r hr v hv H
  letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka' K).injective p
  have : CharP (Cl K) p := charP_of_injective_algebraMap (algebraMap K (Cl K)).injective p
  have : Algebra.IsAlgebraic (constantExtensionSubfield p K) (Cl K) := isAlgebraic_closure_over_subfield (constantExtensionSubfield p K) (fun a => constantExtensionSubfield_K a)
  obtain ⟨hAC, hF⟩ := isFunField_constantExtension₂ hp hK
  haveI := hAC
  obtain ⟨O, hO⟩ := ptAvgVal_ext (F := K) (E := Cl K) v
  have hOb : below O = v := hO
  have hOt : O ≠ ⊤ := by
    rintro rfl; apply hv; rw [← hOb]; ext a; simp [below]
  let x : B.HPlace ka' K := ⟨v, fun c => hOb ▸ algebraMap_finite_mem_below O c, hv⟩
  let P := PlaceBelowValuation p hp (constantExtensionSubfield p K) (constantExtensionSubfield_k p K) O hOt
  have hP : constantExtensionPlaceOver x P.1 := by
    intro a
    change algebraMap K (Cl K) a ∈ O ↔ a ∈ v
    rw [← hOb]; rfl
  obtain ⟨t, ht⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hK x
  have htP := isUnif_constantExtension hp hK x P hP ht
  let g := toConstantExtension p K
  have hgf0 : g f ≠ 0 := (map_ne_zero g).2 hf0
  set m := divisorOfFunction hF (g f) P
  have hm : P.1.valuation (g f) = P.1.valuation (g t) ^ m := absDivisorC_spec hF hgf0 P (g t) htP
  have hdvd : (M : ℤ) ∣ m := by
    refine dvd_of_forall_prime_pow_factorization_dvd hM.ne' fun l hl => ?_
    set c := M.factorization l
    have hd : l ^ c ∣ M := Nat.ordProj_dvd M l
    have hl0 := natCast_pow_ne_zero_closureConstantField (K := K) p hpM hd
    set β := r ^ (M / l ^ c)
    have hβ : β ^ (l ^ c) = algebraMap (constantExtensionSubfield p K) (Cl K) (g f) := by
      rw [← pow_mul, Nat.div_mul_cancel hd, hr]; rfl
    refine prime_pow_dvd_order_of_inertia_fixes_root₂ p hp (constantExtensionSubfield p K) (constantExtensionSubfield_k p K) (fun a => constantExtensionSubfield_K a) hF P htP hl hl0 (g f)
      hgf0 m hm β hβ ?_
    intro w hw hwV gg hg hi
    have hb := below_eq_of_comap_constantExtension_eq x P.1 hP w hwV
    simp only [β, map_pow, H w hb gg hi]
  obtain ⟨s, hs⟩ := hdvd
  have ht0 : t ≠ 0 := (Valuation.ne_zero_iff _).1 (B.Voc_unif_ne_zero x ht)
  refine ⟨t ^ s, zpow_ne_zero _ ht0, ?_⟩
  have hm' : P.1.valuation (g f) = P.1.valuation (g (t ^ m)) := by rw [hm, map_zpow₀, map_zpow₀]
  have e : (P.1.comap g).valuation f = (P.1.comap g).valuation (t ^ m) :=
    le_antisymm ((valuation_comap_le_iff₄ g P.1 _ _).2 hm'.le) ((valuation_comap_le_iff₄ g P.1 _ _).2 hm'.ge)
  rw [comap_toConstantExtension_eq_of_placeOver hP] at e
  change v.valuation f = _ at e
  rw [e, hs, map_zpow₀, map_zpow₀, ← zpow_natCast, ← zpow_mul, mul_comm]

end SUnitKummerRepresentation
end G
end PadicSections
