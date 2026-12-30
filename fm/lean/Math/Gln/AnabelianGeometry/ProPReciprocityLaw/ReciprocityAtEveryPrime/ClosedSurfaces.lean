import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Schemes
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Statement

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Dyadic

open CategoryTheory AlgebraicGeometry AnabelianReciprocityLaw AnabelianReciprocityLaw.Schemes AnabelianReciprocityLaw.Schemes.Join

variable {p g : ℕ} {K : Type} [Field K] {X : Extension K}

theorem isProHyperbolic_of_closed (hg : 2 ≤ g) (surface : IsProSurfaceGroup p g X.Δ) (unmarked : X.cuspGroups = ∅) :
    IsProHyperbolic p X := by
  obtain ⟨pro, a, b, word, universal⟩ := surface
  refine ⟨⟨g, 0, by omega, a, b, ![], ⟨pro, word, fun Q _ _ a' b' c' hQ h => ?_⟩, by simp [unmarked]⟩, ?_⟩
  · obtain rfl : c' = ![] := Subsingleton.elim _ _
    simpa only [eq_iff_true_of_subsingleton (α := Fin 0 → Q), and_true] using universal Q a' b' hQ h
  · simp [Extension.cuspidal, unmarked]

theorem isGroupOfCurve_of_isGroupOf [CharZero K] (unmarked : X.cuspGroups = ∅) {C : Over (Spec (.of K))}
    (h : IsGroupOf p X C) : IsGroupOfCurve p X (.id K _) C := by
  obtain ⟨smooth, proper, connected, ξ, f, Γ, above, geometric, image, kernel⟩ := h
  have hC : IsSmoothCurve C := ⟨smooth, inferInstance, inferInstance, connected⟩
  obtain ⟨D, hD, ⟨G⟩⟩ : ∃ D : FieldCurve K, D.cusps = ∅ ∧ Nonempty (GenericPoint C D) := by
    obtain ⟨D, ⟨G⟩⟩ := fieldOfCurve K C hC
    exact ⟨{ D with cusps := ∅, finite := Set.finite_empty }, rfl,
      Descent.nonempty_genericPoint proper rfl G.η G.comp_hom G.isPreimmersion G.isDominant⟩
  obtain ⟨P⟩ := (comparisonExists K C D G hC).2 ξ
  exact ⟨smooth, inferInstance, inferInstance, connected, ξ, f, Γ, above, geometric, image, kernel,
    .trans (by simp [unmarked, hD]) (image_cuspidalInertia P cuspidalInertiaEq hC f.toMonoidHom).symm⟩

end MainClauses.AnabelianReciprocity.ProP.Dyadic
