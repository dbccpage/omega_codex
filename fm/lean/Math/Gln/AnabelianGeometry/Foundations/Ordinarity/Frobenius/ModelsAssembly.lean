import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.ModelStatements

universe u

namespace PadicSections
namespace O
open PadicSections.B

theorem exists_finiteFieldModel_of_descent (q : ℕ) (h0 : FrobeniusDescentToFiniteField.{u} q) (h1 : FunctionFieldHasPlace₂.{u})
    (h2 : PlaceFixedByFrobeniusPow.{u} q) : FiniteFieldModelExists.{u} q := by
  intro k F _ _ _ _ _ hq hk hF
  obtain ⟨s, pi, hs, hc, hg⟩ := h0 k F hq hk hF
  obtain ⟨V⟩ := h1 k F hF
  obtain ⟨n, hn, hV⟩ := h2 k F hq hk hF s pi hs hc hg V
  have key : ∀ (j : ℕ) (c : k),
      (ConstantPreservingAutPowers.pow pi j).σ (algebraMap k F c) = algebraMap k F (c ^ (q ^ (s * j))) := by
    intro j c
    induction j with
    | zero => simp [ConstantPreservingAutPowers.pow_zero_apply]
    | succ j ih => rw [ConstantPreservingAutPowers.pow_succ_apply, ih, hc, ← pow_mul, ← pow_add, Nat.mul_succ]
  have hgen : IntermediateField.adjoin k {x : F | (ConstantPreservingAutPowers.pow pi n).σ x = x} = ⊤ := by
    rw [eq_top_iff, ← hg]
    exact IntermediateField.adjoin.mono _ _ _ fun x hx => ConstantPreservingAutPowers.pow_fix pi x hx n
  exact ⟨⟨s * n, Nat.mul_pos hs hn, ConstantPreservingAutPowers.pow pi n, key n, hgen, V, hV⟩⟩

theorem finite_aut_of_finite_linear_aut (q : ℕ) (h : LinearAutFiniteOfGenusGeTwo.{u} q) : SemilinearAutFinite.{u} q := by
  intro k F _ _ _ _ _ hq hk hF g hg hg2 κ
  rcases Set.eq_empty_or_nonempty
      {β : ConstantPreservingAut₃ k F | ∀ c : k, β.σ (algebraMap k F c) = algebraMap k F (c ^ (q ^ κ))} with
    hE | ⟨β1, hβ1⟩
  · rw [hE]; exact Set.finite_empty
  · refine Set.Finite.of_finite_image (f := fun β => ConstantPreservingAutPowers.mul β1.inv β)
      ((h k F hq hk hF g hg hg2).subset ?_) ?_
    · rintro _ ⟨β, hβ, rfl⟩ c
      change β1.σ.symm (β.σ (algebraMap k F c)) = algebraMap k F c
      rw [hβ c, RingEquiv.symm_apply_eq, hβ1 c]
    · intro β _ β' _ hEq
      have hσ : β.σ = β'.σ := by
        ext x
        have := congrArg (fun s : ConstantPreservingAut₃ k F => β1.σ (s.σ x)) hEq
        simpa [ConstantPreservingAutPowers.mul, ConstantPreservingAut₃.inv] using this
      cases β; cases β'; cases hσ; rfl

end O
end PadicSections
