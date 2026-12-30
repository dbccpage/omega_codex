import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.PrimitiveElementCovering.PointFromRoot

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators.PrimitiveElementCovering
open Polynomial
noncomputable section

variable {R : Type} [CommRing R] [Algebra ℂ R] {G : Type} [Group G] [Fintype G]
  {ρ : G →* (R ≃ₐ[ℂ] R)} {x y : R} {F : ℂ[X][X]} {Δ : ℂ[X]}

theorem natDegree_F_pos (h : Prim ρ x y F Δ) : 0 < F.natDegree := by
  have := h.dom
  have e := congrArg natDegree h.prod
  rw [h.mon.natDegree_map, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ] at e
  rw [e]
  exact Fintype.card_pos

theorem ps_ex (h : Prim ρ x y F Δ) (u : ℂ) (hu : Δ.eval u ≠ 0) : ∃ P : R →ₐ[ℂ] ℂ, P x = u := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (F.map (evalRingHom u)) (by
    rw [h.mon.degree_map, degree_eq_natDegree h.mon.ne_zero]
    exact_mod_cast (natDegree_F_pos h).ne')
  have ht' : E2 u t F = 0 := by
    rw [E2_eq_eval_map]
    exact ht
  exact ⟨pt h u t hu ht', pt_x h u t hu ht'⟩

theorem map_F (h : Prim ρ x y F Δ) (P : R →ₐ[ℂ] ℂ) :
    F.map (evalRingHom (P x)) = ∏ g : G, (X - C (P (ρ g y))) := by
  rw [← comp_aeval, ← Polynomial.map_map, h.prod, Polynomial.map_prod]
  simp

theorem ps_trans (h : Prim ρ x y F Δ) (P Q : R →ₐ[ℂ] ℂ) (hPQ : P x = Q x)
    (hΔ : Δ.eval (P x) ≠ 0) : ∃! g : G, Rel ρ g P Q := by
  have hsep := h.sep _ hΔ
  rw [map_F h P] at hsep
  have hinj := separable_prod_X_sub_C_iff.mp hsep
  have hroot : (F.map (evalRingHom (P x))).eval (Q y) = 0 := by
    rw [← E2_eq_eval_map, hPQ, E2_F h Q]
  rw [map_F h P, eval_prod, Finset.prod_eq_zero_iff] at hroot
  obtain ⟨g, -, hg⟩ := hroot
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hg
  refine ⟨g, ?_, ?_⟩
  · have e : Q = P.comp (ρ g).toAlgHom :=
      den_unique h Q _ (by show Q x = P (ρ g x); rw [h.fix, hPQ]) (by show Q y = P (ρ g y); exact hg)
        (by rw [← hPQ]; exact hΔ)
    intro f
    rw [e]
    rfl
  · intro g' hg'
    apply hinj
    show P (ρ g' y) = P (ρ g y)
    rw [← hg' y, hg]

end
end AbsoluteGrothendieck.CurveFundamentalGroupGenerators.PrimitiveElementCovering
