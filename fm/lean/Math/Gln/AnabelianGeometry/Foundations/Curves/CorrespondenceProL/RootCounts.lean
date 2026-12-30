import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceProL.OrderStatement

noncomputable section

namespace PadicSections
namespace G

open Classical

theorem coeff_bivariateTransport {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {D : HE.Datum K}
    (e1 : D.Om → HE.RatFuncZModClosure p) (P : Polynomial (Polynomial D.Om)) (n : ℕ) :
    (bivariateTransport e1 P).coeff n = (HE.cMapE1 p D e1 (P.coeff n)).eval (HE.cX p) := by
  unfold bivariateTransport
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single n]
  · simp
  · intro b _ hb; simp [hb]
  · intro hn
    have h0 : P.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
    simp [h0, HE.cMapE1]

theorem level_group_fixes_polynomial_eval {p l : ℕ} [Fact p.Prime] {K : Type} [Field K] {D : HE.Datum K}
    (e1 : D.Om → HE.RatFuncZModClosure p) (m b : ℕ) (y : HE.RatFuncZModGaloisGroup p) (hy : y ∈ HE.LevelConstantsFixingSubgroup p l D e1 m b)
    (c : Polynomial D.Om) (hc : ∀ i, c.coeff i ∈ HE.LevelConstants p l D m b) :
    y ((HE.cMapE1 p D e1 c).eval (HE.cX p)) = (HE.cMapE1 p D e1 c).eval (HE.cX p) := by
  have hX : y (HE.cX p) = HE.cX p := y.commutes _
  have hfix : ∀ z ∈ HE.LevelConstants p l D m b, y (e1 z) = e1 z := by
    intro z hz
    have hmem : e1 z ∈ IntermediateField.adjoin (RatFunc (ZMod p)) (e1 '' HE.LevelConstants p l D m b) :=
      IntermediateField.subset_adjoin _ _ ⟨z, hz, rfl⟩
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hy _ hmem
  unfold HE.cMapE1
  rw [Polynomial.eval_finsetSum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_monomial, map_mul, map_pow, hX, hfix _ (hc i)]

end G
end PadicSections

end
