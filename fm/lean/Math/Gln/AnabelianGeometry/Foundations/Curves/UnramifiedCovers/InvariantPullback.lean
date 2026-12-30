import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedCovers.Basic

noncomputable section

namespace PadicSections
namespace G
namespace UnramifiedGaloisCover

open B V K

theorem invPull_holds : InvariantDivisorIsPullback := by
  intro k F F' _ _ _ _ _ _ _ _ _ _ c E hE
  classical
  let W : HPlace k F → HPlace k F' := fun P => (c.exists_place_above₆ P).choose
  have hRestrictFirstCoordinate : ∀ P, c.res (W P) = P := fun P => (c.exists_place_above₆ P).choose_spec.1
  have hWfib : ∀ P P', c.res P' = P ↔ ∃ τ : F' ≃ₐ[F] F', P' = HPlace.push (ConstantPreservingAut₄ τ) (W P) :=
    fun P => (c.exists_place_above₆ P).choose_spec.2
  let D : HDiv k F := Finsupp.ofSupportFinite (fun P => E (W P)) (by
    refine ((E.support.finite_toSet.image c.res)).subset ?_
    intro P hP
    simp only [Function.mem_support] at hP
    exact ⟨W P, by simpa using hP, hRestrictFirstCoordinate P⟩)
  refine ⟨D, ?_⟩
  ext P'
  rw [UnramifiedGaloisCover₂.pull_apply]
  change E P' = E (W (c.res P'))
  obtain ⟨τ, hτ⟩ := (hWfib (c.res P') P').1 rfl
  conv_lhs => rw [hτ, ← hE τ]
  exact HDiv.push_apply (ConstantPreservingAut₄ (k := k) τ) E (W (c.res P'))

end UnramifiedGaloisCover
end G
end PadicSections
