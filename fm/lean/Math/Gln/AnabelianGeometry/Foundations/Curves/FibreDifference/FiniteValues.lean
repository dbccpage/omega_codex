import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.NetClassMap.FiniteValues
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.FiniteValuesStatement
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.LevelSets
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.FromKernel02
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.FiniteValuesStatement

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem fibreDifference_finite_values : PadicSections.G.SaE3ValsOf := by
  intro hK p l n k F k' F' _ _ _ _ _ _ be mp y Z B₀ g W N φ hI
  have hcf : SaCoreField p k F := hI.2.2.2.2.2.2.1
  have : IsAlgClosed k := hcf.1
  obtain ⟨r, hr, hkey⟩ := hK p l n k F k' F' be mp y Z B₀ g W N φ hI
  have hDe : N.De ≠ 0 := N.Form_irreducible.ne_zero
  set P : MvPolynomial (Fin 3 ⊕ Fin 3) k :=
    MvPolynomial.rename Sum.inl N.De * MvPolynomial.rename Sum.inr N.De * r with hP
  have hP0 : P ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) hr
    · exact fun h => hDe ((MvPolynomial.rename_injective _ Sum.inl_injective) (by rw [h, map_zero]))
    · exact fun h => hDe ((MvPolynomial.rename_injective _ Sum.inr_injective) (by rw [h, map_zero]))
  obtain ⟨v, hv⟩ : ∃ v, MvPolynomial.eval v P ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hP0 (MvPolynomial.funext (fun x => by rw [hc x, map_zero]))
  set s : Fin 3 → k := v ∘ Sum.inl with hs
  set s₀ : Fin 3 → k := v ∘ Sum.inr with hs₀
  have hv' : Sum.elim s s₀ = v := by
    funext i; cases i <;> rfl
  simp only [hP, map_mul, MvPolynomial.eval_rename] at hv
  have hDs : MvPolynomial.eval s N.De ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hv)
  have hDs₀ : MvPolynomial.eval s₀ N.De ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hv)
  have hrv : MvPolynomial.eval (Sum.elim s s₀) r ≠ 0 := by rw [hv']; exact right_ne_zero_of_mul hv
  set f : Fin 3 ⊕ Fin 3 → MvPolynomial (Fin 3) k :=
    Sum.elim (fun i => MvPolynomial.C (s i)) MvPolynomial.X with hf
  have hev : ∀ s' : Fin 3 → k,
      MvPolynomial.eval s' (MvPolynomial.bind₁ f r) = MvPolynomial.eval (Sum.elim s s') r := by
    intro s'
    show MvPolynomial.eval₂Hom (RingHom.id k) s' (MvPolynomial.bind₁ f r) =
      MvPolynomial.eval₂Hom (RingHom.id k) (Sum.elim s s') r
    rw [MvPolynomial.eval₂Hom_bind₁]
    refine congrArg (fun h => MvPolynomial.eval₂Hom (RingHom.id k) h r) ?_
    funext i
    cases i <;> simp [hf]
  obtain ⟨Sg, hSg, hSgk⟩ := hkey s hDs
  refine ⟨N.De * MvPolynomial.bind₁ f r, (fun x => E3t n mp y g s - x) '' Sg, ?_, hSg.image _, ?_⟩
  · intro h0
    have := congrArg (MvPolynomial.eval s₀) h0
    rw [map_mul, hev, map_zero] at this
    exact mul_ne_zero hDs₀ hrv this
  · intro s' hs'
    rw [map_mul, hev] at hs'
    have hD' : MvPolynomial.eval s' N.De ≠ 0 := left_ne_zero_of_mul hs'
    have hr' : MvPolynomial.eval (Sum.elim s s') r ≠ 0 := right_ne_zero_of_mul hs'
    have hin : E3t n mp y g s - E3t n mp y g s' ∈ Sg := by
      by_contra hc
      exact hr' (hSgk s' hD' hc)
    exact ⟨_, hin, sub_sub_cancel _ _⟩

end G
end PadicSections

end
