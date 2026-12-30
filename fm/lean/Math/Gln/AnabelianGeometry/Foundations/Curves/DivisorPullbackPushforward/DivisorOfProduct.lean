import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.TowerPairs

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem finrank_toAlgHom_toAlgebra {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
    [Algebra F E] [IsScalarTower k F E] :
    @Module.finrank F E _ _ (IsScalarTower.toAlgHom k F E).toRingHom.toAlgebra.toModule =
      Module.finrank F E := by
  have h : (IsScalarTower.toAlgHom k F E).toRingHom.toAlgebra = ‹Algebra F E› :=
    Algebra.algebra_ext _ _ (fun _ => rfl)
  rw [h]

section

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem isDivOf_one_zero : B.IsDivOf k L 1 0 := by
  intro V t _
  simp

theorem isDivOf_mul_add₁₁ {f h : L} {D E : B.HDiv k L} (hD : B.IsDivOf k L f D)
    (hE : B.IsDivOf k L h E) : B.IsDivOf k L (f * h) (D + E) := by
  intro V t ht
  rw [map_mul, hD V t ht, hE V t ht, Finsupp.add_apply, zpow_add₀ (B.Voc_unif_ne_zero V ht)]

theorem isDivOf_aut_push₂ (s : B.ConstantPreservingAut₃ k L) {f : L} {D : B.HDiv k L} (h : B.IsDivOf k L f D) :
    B.IsDivOf k L (s.σ f) (B.HDiv.push s D) := by
  intro W t ht
  obtain ⟨V, rfl⟩ : ∃ V, B.HPlace.push s V = W := ⟨_, B.HPlace.push_inv s W⟩
  rw [B.HDiv.push_apply, ← map_zpow₀, B.HPlace.push_eq_iff, map_zpow₀, map_zpow₀,
    RingEquiv.symm_apply_apply]
  exact h V _ (B.IsUnif.of_push s V ht)

theorem isDivOf_prod_aut_sum_push {ι : Type} (s : Finset ι) (σ : ι → B.ConstantPreservingAut₃ k L) {y : L} {X : B.HDiv k L}
    (hX : B.IsDivOf k L y X) :
    B.IsDivOf k L (∏ i ∈ s, (σ i).σ y) (∑ i ∈ s, B.HDiv.push (σ i) X) := by
  induction s using Finset.induction_on with
  | empty => simpa using (isDivOf_one_zero : B.IsDivOf k L 1 0)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact isDivOf_mul_add₁₁ (isDivOf_aut_push₂ (σ i) hX) ih

end

end PadicSections.G.Mv
