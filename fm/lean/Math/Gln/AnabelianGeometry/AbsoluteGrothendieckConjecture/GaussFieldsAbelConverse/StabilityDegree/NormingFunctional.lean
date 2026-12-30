import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.StabilityDegree.BoundedDegreeSpace

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.StabilityDegree

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFieldAbelConverse

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]

theorem V_func (S : gaussFieldSetting p CC) (x : CC) (n d : ℕ) (hn : 1 ≤ n) (E : Subfield CC)
    (hE1 : ∀ P, ev S P ∈ E) (hx : x ∈ E)
    (hfun : ∀ Z : Polynomial (MvPolynomial (Fin S.g) S.C'), Z.natDegree < n →
      ∃ (η : Fin S.g → S.C') (ξ : S.C'),
        ‖((Z.eval₂ (MvPolynomial.eval η) ξ : S.C') : CC)‖ = ‖Z.eval₂ (ev S) x‖ ∧
        ∀ Z' : Polynomial (MvPolynomial (Fin S.g) S.C'), Z'.natDegree < n →
          ‖((Z'.eval₂ (MvPolynomial.eval η) ξ : S.C') : CC)‖ ≤ ‖Z'.eval₂ (ev S) x‖)
    (z : boundedMonomialSpan S x n d) :
    ∃ l : boundedMonomialSpan S x n d →ₗ[S.C'] S.C', (∀ w : boundedMonomialSpan S x n d, ‖((l w : S.C') : CC)‖ ≤ ‖(w : CC)‖) ∧
      ‖((l z : S.C') : CC)‖ = ‖(z : CC)‖ := by
  classical
  have hrep := fun (w : boundedMonomialSpan S x n d) => (exists_poly_of_mem_boundedMonomialSpan S x n d hn E hE1 hx w w.2).2
  choose Zw hZw1 _ hZw3 using hrep
  obtain ⟨η, ξ, heq, hle⟩ := hfun (Zw z) (hZw1 z)
  let ev' := Polynomial.eval₂RingHom (MvPolynomial.eval η) ξ
  have key : ∀ Z Z' : Polynomial (MvPolynomial (Fin S.g) S.C'), Z.natDegree < n →
      Z'.natDegree < n → Z.eval₂ (ev S) x = Z'.eval₂ (ev S) x → ev' Z = ev' Z' := by
    intro Z Z' h1 h2 h3
    have h4 := hle (Z - Z') ((Polynomial.natDegree_sub_le _ _).trans_lt (max_lt h1 h2))
    simp only [Polynomial.eval₂_sub, h3, sub_self, norm_zero] at h4
    have h5 := norm_le_zero_iff.mp h4
    have h6 : Z.eval₂ (MvPolynomial.eval η) ξ - Z'.eval₂ (MvPolynomial.eval η) ξ = 0 := by
      exact_mod_cast h5
    exact sub_eq_zero.mp h6
  let l : boundedMonomialSpan S x n d →ₗ[S.C'] S.C' :=
    { toFun := fun w => ev' (Zw w)
      map_add' := fun w w' => by
        rw [← map_add]
        apply key _ _ (hZw1 _)
          ((Polynomial.natDegree_add_le _ _).trans_lt (max_lt (hZw1 w) (hZw1 w')))
        simp only [Polynomial.eval₂_add, ← hZw3, Submodule.coe_add]
      map_smul' := fun c w => by
        have e1 : ev' (Polynomial.C (MvPolynomial.C c) * Zw w) = c * ev' (Zw w) := by
          rw [map_mul]; congr 1; simp [ev']
        rw [RingHom.id_apply, smul_eq_mul, ← e1]
        apply key _ _ (hZw1 _) ((Polynomial.natDegree_C_mul_le _ _).trans_lt (hZw1 w))
        simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, ← hZw3, Submodule.coe_smul,
          Algebra.smul_def, Subfield.algebraMap_ofSubfield]
        simp [ev] }
  refine ⟨l, fun w => ?_, ?_⟩
  · show ‖((ev' (Zw w) : S.C') : CC)‖ ≤ ‖(w : CC)‖
    rw [hZw3 w]; exact hle _ (hZw1 w)
  · show ‖((ev' (Zw z) : S.C') : CC)‖ = ‖(z : CC)‖
    rw [hZw3 z]; exact heq

end AbsoluteGrothendieck.GaussFieldAbelConverse.StabilityDegree

end
