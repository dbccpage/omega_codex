import Gln.AnabelianGeometry.Foundations.TraceFormula.FibreTrace.FrobeniusFixesPoints

noncomputable section

namespace PadicSections
namespace G
namespace TrFibD

open Polynomial PadicSections.G.TrFibA PadicSections.G.TrFibB

variable {R : Type} [CommRing R] [IsLocalRing R] [Finite R] {G : R[X]}

lemma eval_unit_of_no_pt (hu : IsUnit (aeval (AdjoinRoot.root G) (derivative G))) (t : R)
    (h : ∀ x : AdjoinRoot G →ₐ[R] R, rt x - t ∉ IsLocalRing.maximalIdeal R) :
    IsUnit (G.eval t) := by
  by_contra hn
  have hm : G.eval t ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal _).mpr hn
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  obtain ⟨U, rfl⟩ := AdjoinRoot.mk_surjective v
  have hv' : AdjoinRoot.mk G (derivative G * U) = AdjoinRoot.mk G 1 := by
    rw [map_mul, map_one, ← AdjoinRoot.aeval_eq]; exact hv
  obtain ⟨K, hK⟩ := AdjoinRoot.mk_eq_mk.mp hv'
  have hK' := congrArg (eval t) hK
  rw [eval_sub, eval_mul, eval_one, eval_mul] at hK'
  have hd : IsUnit ((derivative G).eval t) := by
    have h1 : IsUnit ((derivative G).eval t * U.eval t) :=
      unit_of_sub_mem isUnit_one (by rw [hK']; exact Ideal.mul_mem_right _ _ hm)
    exact isUnit_of_mul_isUnit_left h1
  obtain ⟨r, ⟨hr1, hr2⟩, -⟩ := existsUnique_nilpotent_sub_and_aeval_eq_zero (x := t) (P := G)
    (by rw [coe_aeval_eq_eval]; exact nil_of_mem hm) (by rw [coe_aeval_eq_eval]; exact hd)
  let x : AdjoinRoot G →ₐ[R] R :=
    AdjoinRoot.liftAlgHom G (Algebra.ofId R R) r (by rw [← hr2, aeval_def]; rfl)
  apply h x
  have hx : rt x = r := AdjoinRoot.liftAlgHom_root _ _ _ _
  rw [hx, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have h3 : IsNilpotent (r - t) := by rw [← neg_sub]; exact hr1.neg
  exact h3.not_isUnit

lemma unit_sub (t : R) (h : IsUnit (G.eval t)) :
    IsUnit (AdjoinRoot.root G - algebraMap R (AdjoinRoot G) t) := by
  obtain ⟨k, hk⟩ := X_sub_C_dvd_sub_C_eval (a := t) (p := G)
  have h1 := congrArg (aeval (AdjoinRoot.root G)) hk
  rw [map_sub, map_mul, map_sub, aeval_X, aeval_C, aeval_C, aeval_self] at h1
  have h2 : algebraMap R (AdjoinRoot G) (Ring.inverse (G.eval t)) *
      algebraMap R (AdjoinRoot G) (G.eval t) = 1 := by
    rw [← map_mul, Ring.inverse_mul_cancel _ h, map_one]
  refine isUnit_iff_exists_inv.mpr
    ⟨-(aeval (AdjoinRoot.root G) k * algebraMap R _ (Ring.inverse (G.eval t))), ?_⟩
  linear_combination (algebraMap R (AdjoinRoot G) (Ring.inverse (G.eval t))) * h1 + h2

omit [IsLocalRing R] [Finite R] in
lemma field_prod (K : Type) [Field K] [Fintype K] :
    ∏ a : K, (X - C a) = (X ^ Fintype.card K - X : K[X]) := by
  have hm : (X ^ Fintype.card K - X : K[X]).Monic := by
    apply Polynomial.monic_X_pow_sub; rw [degree_X]; exact_mod_cast Fintype.one_lt_card
  have h := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm (by
    rw [FiniteField.roots_X_pow_card_sub_X,
      FiniteField.X_pow_card_sub_X_natDegree_eq K Fintype.one_lt_card]; rfl)
  rw [FiniteField.roots_X_pow_card_sub_X] at h
  exact h

omit [Finite R] in
lemma exists_X_pow_sub_X_sub_prod_residue_lifts (p Q : ℕ) (hm : IsLocalRing.maximalIdeal R = Ideal.span {(p : R)})
    [Fintype (IsLocalRing.ResidueField R)] (hQ : Fintype.card (IsLocalRing.ResidueField R) = Q) :
    ∃ w : R[X], X ^ Q - X - ∏ a : IsLocalRing.ResidueField R,
      (X - C (Function.surjInv (IsLocalRing.residue_surjective (R := R)) a)) = C (p : R) * w := by
  have h0 : mapRingHom (IsLocalRing.residue R) (X ^ Q - X - ∏ a : IsLocalRing.ResidueField R,
      (X - C (Function.surjInv (IsLocalRing.residue_surjective (R := R)) a))) = 0 := by
    simp only [coe_mapRingHom, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_prod, Polynomial.map_C, Function.surjInv_eq]
    rw [field_prod, hQ, sub_self]
  have h1 := RingHom.mem_ker.mpr h0
  rw [ker_mapRingHom, IsLocalRing.ker_residue, hm, Ideal.map_span, Set.image_singleton,
    Ideal.mem_span_singleton'] at h1
  obtain ⟨w, hw⟩ := h1
  exact ⟨w, by rw [← hw, mul_comm]⟩

end TrFibD
end G
end PadicSections
