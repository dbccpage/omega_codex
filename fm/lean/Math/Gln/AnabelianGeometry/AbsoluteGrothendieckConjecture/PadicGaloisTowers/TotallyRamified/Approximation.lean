import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.TotallyRamified.SpectralNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.ResidueField.FiniteResidues

noncomputable section

namespace AbsoluteGrothendieck.PadicGaloisTowers.TotallyRamified₂

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

variable (p) in
def maxUnramifiedIntegers : Subring (completedMaxUnramified p) where
  carrier := {x | ‖(x : ℂ_[p])‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    show ‖(a : ℂ_[p]) * (b : ℂ_[p])‖ ≤ 1
    rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by show ‖(1 : ℂ_[p])‖ ≤ 1; simp
  add_mem' {a b} ha hb := by
    show ‖(a : ℂ_[p]) + (b : ℂ_[p])‖ ≤ 1
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  zero_mem' := by show ‖(0 : ℂ_[p])‖ ≤ 1; simp
  neg_mem' {a} ha := by
    show ‖-(a : ℂ_[p])‖ ≤ 1
    rw [norm_neg]; exact ha

theorem exists_norm_sub_lt_one_of_monic (z : ℂ_[p]) : ∀ N : ℕ, ∀ Q : (maxUnramifiedIntegers p)[X], Q.Monic → Q.natDegree = N →
    ‖aeval z (Q.map (maxUnramifiedIntegers p).subtype)‖ < 1 → ∃ x ∈ completedMaxUnramified p, ‖z - x‖ < 1 := by
  intro N
  induction N with
  | zero =>
    intro Q hQ hN h
    rw [eq_one_of_monic_natDegree_zero hQ hN, Polynomial.map_one, map_one, norm_one] at h
    exact absurd h (lt_irrefl 1)
  | succ N ih =>
    intro Q hQ hN h
    have hm : (Q.map (maxUnramifiedIntegers p).subtype).Monic := hQ.map _
    have hd : (Q.map (maxUnramifiedIntegers p).subtype).natDegree = N + 1 := by
      rw [natDegree_map_eq_of_injective (Subring.subtype_injective _), hN]
    have hc : ∀ i, ‖(((Q.map (maxUnramifiedIntegers p).subtype).coeff i : completedMaxUnramified p) : ℂ_[p])‖ ≤ 1 :=
      fun i => by rw [coeff_map]; exact (Q.coeff i).2
    obtain ⟨x, hxK, hx1, hxQ⟩ := AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Res.completedMaxUnramified_exists_norm_aeval_lt_one (Q.map (maxUnramifiedIntegers p).subtype) hm
      (by omega) hc
    let x' : maxUnramifiedIntegers p := ⟨⟨x, hxK⟩, hx1⟩
    have hdiv : C (Q.eval x') + (X - C x') * (Q /ₘ (X - C x')) = Q := by
      have := modByMonic_add_div Q (X - C x')
      rwa [modByMonic_X_sub_C_eq_C_eval] at this
    have hmap : ∀ w : ℂ_[p], aeval w (Q.map (maxUnramifiedIntegers p).subtype) =
        (((Q.eval x' : maxUnramifiedIntegers p) : completedMaxUnramified p) : ℂ_[p]) +
          (w - x) * aeval w ((Q /ₘ (X - C x')).map (maxUnramifiedIntegers p).subtype) := by
      intro w
      conv_lhs => rw [← hdiv]
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, map_C, map_X, map_C,
        map_add, map_mul, map_sub, aeval_C, aeval_X, aeval_C]
      rfl
    have hcx : ‖(((Q.eval x' : maxUnramifiedIntegers p) : completedMaxUnramified p) : ℂ_[p])‖ < 1 := by
      have := hmap x
      rw [sub_self, zero_mul, add_zero] at this
      rw [← this]; exact hxQ
    have hprod : ‖(z - x) * aeval z ((Q /ₘ (X - C x')).map (maxUnramifiedIntegers p).subtype)‖ < 1 := by
      have e : (z - x) * aeval z ((Q /ₘ (X - C x')).map (maxUnramifiedIntegers p).subtype) =
          aeval z (Q.map (maxUnramifiedIntegers p).subtype) - (((Q.eval x' : maxUnramifiedIntegers p) : completedMaxUnramified p) : ℂ_[p]) := by
        rw [hmap z]; ring
      rw [e, sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h ?_)
      rwa [norm_neg]
    rw [norm_mul] at hprod
    by_cases hzx : ‖z - x‖ < 1
    · exact ⟨x, hxK, hzx⟩
    · have hR1 : ‖aeval z ((Q /ₘ (X - C x')).map (maxUnramifiedIntegers p).subtype)‖ < 1 := by
        rw [not_lt] at hzx
        by_contra hge
        rw [not_lt] at hge
        have := mul_le_mul hzx hge zero_le_one (norm_nonneg _)
        linarith
      refine ih _ ?_ ?_ hR1
      · refine Monic.of_mul_monic_left (monic_X_sub_C x') ?_
        have e : (X - C x') * (Q /ₘ (X - C x')) = Q - C (Q.eval x') :=
          eq_sub_of_add_eq' hdiv
        rw [e]
        refine hQ.sub_of_left (degree_C_le.trans_lt ?_)
        exact natDegree_pos_iff_degree_pos.1 (by omega)
      · rw [natDegree_divByMonic Q (monic_X_sub_C x'), natDegree_X_sub_C, hN]
        rfl

theorem residueFieldApproximation_holds : residueFieldApproximation p := by
  intro E hE z hz hz1
  let y : E := ⟨z, hz⟩
  have hcoef := norm_minpoly_coeff_le_one E y hz1
  have hsub : (↑(minpoly (completedMaxUnramified p) y).coeffs : Set (completedMaxUnramified p)) ⊆ maxUnramifiedIntegers p := by
    intro c hc
    obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 hc
    exact hcoef n
  have hQm : ((minpoly (completedMaxUnramified p) y).toSubring (maxUnramifiedIntegers p) hsub).Monic :=
    (monic_toSubring _ _ _).2 (minpoly.monic (Algebra.IsIntegral.isIntegral y))
  refine exists_norm_sub_lt_one_of_monic z _ _ hQm rfl ?_
  rw [map_toSubring]
  show ‖aeval (algebraMap E ℂ_[p] y) (minpoly (completedMaxUnramified p) y)‖ < 1
  rw [aeval_algebraMap_apply, minpoly.aeval, map_zero, norm_zero]
  exact zero_lt_one

end AbsoluteGrothendieck.PadicGaloisTowers.TotallyRamified₂
