import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Regions.PartialFractions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Regions.ResidueSum

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence Polynomial
open scoped Classical
theorem rg1_of_rg0 : RationalResidueSumZero → ResiduesInResidueClass := by
  intro g K _ _ _ k _ _ _ O π h c ρ u u' ξ r ⟨A, B, A', B', hc, n, e, e'⟩
  obtain ⟨A, rfl⟩ := exists_map_subtype_eq_of_coeff_mem₃ A fun i => (hc i).1
  obtain ⟨B, rfl⟩ := exists_map_subtype_eq_of_coeff_mem₃ B fun i => (hc i).2.1
  obtain rfl : A' = A.map h.hom := Polynomial.ext fun i => by rw [(hc i).2.2.1, coeff_map, coeff_map]; rfl
  obtain rfl : B' = B.map h.hom := Polynomial.ext fun i => by rw [(hc i).2.2.2, coeff_map, coeff_map]; rfl
  have key : ∀ (P Q : Option k → Prop), (∀ x, Q x ↔ ¬ P x) → ¬ P none → ∃ a : O, (∑ᶠ (x) (_ : P (cl O π c ρ x)), rs u x = a ∧ ∑ᶠ (x) (_ : Q (cl O π c ρ x)), rs u x = -a) ∧
      ∑ᶠ (x) (_ : P x), rs u' x = π a ∧ ∑ᶠ (x) (_ : Q x), rs u' x = -π a := fun P Q q z => by
    obtain ⟨A₁, A₂, B₁, B₂, rfl, rfl, m, d, r1, r2, r3, r4⟩ := exists_partialFraction_by_residue_roots h {y | P (some y)} A B n
    simp only [Polynomial.map_mul, Polynomial.map_add] at e e' n
    have n2 := right_ne_zero_of_mul n
    have k1 := finsum_residue_eq_coeff (g K) (P := fun x => P (cl O π c ρ x)) (fun x => q _) z c r (m.map O.subtype) (degree_map_le.trans_lt (by rwa [m.degree_map]))
      ((Polynomial.map_ne_zero_iff O.subtype_injective).2 fun w => n2 (by rw [w, Polynomial.map_zero])) e
      (fun x w => by simpa only [Set.mem_ofPred_eq, cl, if_pos (r1 _ w).1] using (r1 _ w).2) fun x w => by
        by_cases s : (x - c) / ρ ∈ O
        · exact r4 _ s (by simpa only [Set.mem_ofPred_eq, cl, if_pos s] using w)
        · exact (z (by simpa only [cl, if_neg s] using w)).elim
    have k2 := finsum_residue_eq_coeff (g k) q z 0 one_ne_zero (u := u') (A₁ := A₁.map h.hom) (A₂ := A₂.map h.hom) (m.map h.hom) (degree_map_le.trans_lt (by rwa [m.degree_map])) n2
      (by rw [map_zero, map_one, sub_zero, div_one, one_mul, ← RatFunc.algebraMap_X, aeval_algebraMap_apply, aeval_algebraMap_apply, aeval_X_left_apply, aeval_X_left_apply]; exact e')
      (fun x w => r2 x (by simpa using w)) fun x w => by simpa only [sub_zero, div_one] using r3 x w
    rw [m.natDegree_map, coeff_map] at k1 k2
    exact ⟨_, k1, k2⟩
  cases ξ with
  | none =>
    obtain ⟨a, ⟨-, k1⟩, -, k2⟩ := key (· ≠ none) (· = none) (fun _ => not_not.symm) (fun q => q rfl)
    rw [finsum_cond_eq_left] at k2
    rw [k1, k2]; exact ⟨neg_mem a.2, h.neg a.2⟩
  | some ξ =>
    obtain ⟨a, ⟨k1, -⟩, k2, -⟩ := key (· = some ξ) _ (fun _ => Iff.rfl) nofun
    rw [finsum_cond_eq_left] at k2
    rw [k1, k2]; exact ⟨a.2, rfl⟩
end ProPGrothendieck.NodalCurveReduction
