import Gln.Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.WeakInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
open NumberField Filter Polynomial
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange
namespace InductionBaseChangeAdjoint
open AutomorphicTensorProduct
theorem eulerPoly_zero₂ : eulerPolynomial₂ 0 = 1 := by simp [eulerPolynomial₂]
theorem eulerPoly_cons₃ (a : ℂ) (s : Multiset ℂ) : eulerPolynomial₂ (a ::ₘ s) = (1 - C a * X) * eulerPolynomial₂ s := by simp [eulerPolynomial₂]
theorem eulerPoly_add₅ (s t : Multiset ℂ) : eulerPolynomial₂ (s + t) = eulerPolynomial₂ s * eulerPolynomial₂ t := by simp [eulerPolynomial₂]
theorem eulerPoly_map_mul₃ (s : Multiset ℂ) (x : ℂ) : eulerPolynomial₂ (s.map (· * x)) = (eulerPolynomial₂ s).comp (C x * X) := by
  induction s using Multiset.induction_on with
  | empty => simp [eulerPolynomial₂]
  | cons a s ih =>
    rw [Multiset.map_cons, eulerPoly_cons₃, eulerPoly_cons₃, ih, mul_comp]
    congr 1
    simp [C_mul, mul_assoc]
theorem tens_cons (s t : Multiset ℂ) (x : ℂ) : tens s (x ::ₘ t) = s.map (· * x) + tens s t := by
  have e : (fun a : ℂ => (x ::ₘ t).map (a * ·)) = fun a => {a * x} + t.map (a * ·) := by
    funext a; simp
  rw [tens, e, Multiset.bind_add, Multiset.bind_singleton, tens]
theorem expand_scale (p : ℂ[X]) (f : ℕ) (x : ℂ) :
    (expand ℂ f p).comp (C x * X) = expand ℂ f (p.comp (C (x ^ f) * X)) := by
  rw [expand_eq_comp_X_pow, expand_eq_comp_X_pow, comp_assoc, comp_assoc]
  congr 1
  simp [mul_pow, C_pow]
theorem proj {ι : Type*} (T : Finset ι) (f : ι → ℕ) (b : ι → Multiset ℂ) (s t : Multiset ℂ)
    (e : eulerPolynomial₂ s = ∏ w ∈ T, expand ℂ (f w) (eulerPolynomial₂ (b w))) :
    eulerPolynomial₂ (tens s t) = ∏ w ∈ T, expand ℂ (f w) (eulerPolynomial₂ (tens (b w) (t.map (· ^ f w)))) := by
  induction t using Multiset.induction_on with
  | empty => simp [tens, eulerPolynomial₂]
  | cons x t ih =>
    rw [tens_cons, eulerPoly_add₅, ih, eulerPoly_map_mul₃, e, prod_comp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [Multiset.map_cons, tens_cons, eulerPoly_add₅, map_mul, eulerPoly_map_mul₃, expand_scale]
end InductionBaseChangeAdjoint
section
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct BaseChangeAndInduction.UnitarityOfLifts
theorem adj (I : AutomorphicTensorProduct.In) (p : BaseChangeAndInduction.PoleOrderAtOneComparison) : Adj := by
  intro F K _ _ h A C A' B uA uC uA' uB hW hI
  have gl := I.glob
  have ex := I.exp
  rw [← card_pole_dual_eq_isobaricInner (le_refl F) C A uC uA, ← card_pole_dual_eq_isobaricInner h B A' uB uA']
  refine p F _ _ _ _ ?_
  filter_upwards [hI, all_sph gl A, eventually_forall_placesOver₂ h (all_sph gl A'), eventually_forall_placesOver₂ h hW] with v e1 s1 s2 s3
  rw [prod_eulerFactor_isobaricPairFamily_refl, prod_eulerFactor_isobaricPairFamily, isobaricSatake_map_dual gl ex A uA v s1]
  have eL : ∀ w ∈ ov h v, satI (A'.map D) w = ((satI A v).map (starRingEnd ℂ)).map (· ^ fd h w) := fun w hw => by
    rw [isobaricSatake_map_dual gl ex A' uA' w (s2 w hw), s3 w hw, BaseChangeAndInduction.UnitarityOfLifts.mem_placesOver₇.1 hw, conj_pow]
  rw [Finset.prod_congr rfl fun w hw => by rw [eL w hw]]
  refine InductionBaseChangeAdjoint.proj (ov h v) (fd h) (satI B) _ _ ?_
  have es : {w | und h w = v} = (↑(ov h v) : Set (AutomorphicTensorProduct.Pl K)) := by
    ext w; rw [Finset.mem_coe, BaseChangeAndInduction.UnitarityOfLifts.mem_placesOver₇]; rfl
  rw [e1, ← finprod_mem_coe_finset, ← es]
  simp only [Set.mem_ofPred_eq]
theorem bcF (I : AutomorphicTensorProduct.In) : BcF := by
  intro F K _ _ h
  refine ⟨fun A A' hW => ((I.wops F K h A A A' A').2 hW).2.1, fun A B A' B' hA hB => ((I.wops F K h A B A' B').2 hA).1 hB,
    fun A A' _ _ hW => ((I.wops F K h A A A' A').2 hW).2.2.1, ?_⟩
  intro L _ h' A A' A'' hW hW'
  exact ((I.wops F K h A A A' A').2 hW).2.2.2.2.2 L h' A'' hW'
end
end CyclicBaseChange
