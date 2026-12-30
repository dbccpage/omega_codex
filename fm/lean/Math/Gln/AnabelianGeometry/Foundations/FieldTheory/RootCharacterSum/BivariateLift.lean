import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.RootCharacterSum.Defs

noncomputable section

namespace PadicSections
namespace G

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {D : HE.Datum K}

theorem coeff_cMapE1₂ (e1 : D.Om → HE.RatFuncZModClosure p) (he0 : e1 0 = 0) (Q : Polynomial D.Om) (i : ℕ) :
    (HE.cMapE1 p D e1 Q).coeff i = e1 (Q.coeff i) := by
  simp only [HE.cMapE1, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single i (fun b _ hb => if_neg hb) (fun hn => by
    simp [Polynomial.notMem_support_iff.mp hn, he0])]
  simp

def rc2Lift (e1 : D.Om → HE.RatFuncZModClosure p) (P : Polynomial (Polynomial D.Om)) :
    Polynomial (Polynomial (HE.RatFuncZModClosure p)) :=
  ∑ n ∈ P.support, Polynomial.monomial n (HE.cMapE1 p D e1 (P.coeff n))

theorem coeff_bivariateLift (e1 : D.Om → HE.RatFuncZModClosure p) (P : Polynomial (Polynomial D.Om)) (n : ℕ) :
    (rc2Lift e1 P).coeff n = HE.cMapE1 p D e1 (P.coeff n) := by
  simp only [rc2Lift, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single n (fun b _ hb => if_neg hb) (fun hn => by
    simp [Polynomial.notMem_support_iff.mp hn, HE.cMapE1])]
  simp

theorem bivariateLift_map_eval_eq_bivariateTransport (e1 : D.Om → HE.RatFuncZModClosure p) (P : Polynomial (Polynomial D.Om)) :
    (rc2Lift e1 P).map (Polynomial.evalRingHom (HE.cX p)) = bivariateTransport e1 P := by
  simp only [rc2Lift, bivariateTransport, Polynomial.map_sum, Polynomial.map_monomial, Polynomial.coe_evalRingHom]

theorem bivariateLift_monic (e1 : D.Om → HE.RatFuncZModClosure p) (he0 : e1 0 = 0) (he1 : e1 1 = 1)
    (P : Polynomial (Polynomial D.Om)) (hP : P.Monic) : (rc2Lift e1 P).Monic := by
  apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one P.natDegree
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
    rw [coeff_bivariateLift, Polynomial.coeff_eq_zero_of_natDegree_lt hn]
    simp [HE.cMapE1]
  · rw [coeff_bivariateLift]
    have : P.coeff P.natDegree = 1 := hP
    rw [this]
    ext i
    rw [coeff_cMapE1₂ e1 he0, Polynomial.coeff_one, Polynomial.coeff_one]
    split_ifs <;> simp [he0, he1]

theorem galois_fixes_eval_X_of_constants (e1 : D.Om → HE.RatFuncZModClosure p) (he0 : e1 0 = 0) (k0 : Set D.Om) (Q : Polynomial D.Om)
    (hQ : ∀ i, Q.coeff i ∈ k0 ∨ Q.coeff i = 0) (x : HE.RatFuncZModGaloisGroup p) (hx : x ∈ HE.ConstantsFixingSubgroup₂ p D e1 k0) :
    x ((HE.cMapE1 p D e1 Q).eval (HE.cX p)) = (HE.cMapE1 p D e1 Q).eval (HE.cX p) := by
  set E := IntermediateField.adjoin (RatFunc (ZMod p)) (e1 '' k0)
  have hmem : (HE.cMapE1 p D e1 Q).eval (HE.cX p) ∈ E := by
    rw [Polynomial.eval_eq_sum_range]
    refine E.sum_mem fun i _ => E.mul_mem ?_ (pow_mem ?_ i)
    · rw [coeff_cMapE1₂ e1 he0]
      rcases hQ i with h | h
      · exact IntermediateField.subset_adjoin _ _ ⟨_, h, rfl⟩
      · rw [h, he0]; exact E.zero_mem
    · exact E.algebraMap_mem _
  exact hx ⟨_, hmem⟩

end G
end PadicSections

end
