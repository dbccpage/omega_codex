import Gln.AbelianVarieties.ThetaFunctions.Reduction.Statement
import Gln.AbelianVarieties.ThetaFunctions.Reduction.IntegralChart

namespace Five.ValuativeLift

open CategoryTheory AlgebraicGeometry MonObj Filter ArithmeticLemmas Algebra.TensorProduct
open scoped TensorProduct
variable {M : Fld} [NumberField M] {A : AbVar M} (C : Chart A.X.hom) {C₀ : Chart A.X.hom} {ε : C₀.R →+* M}
  (hε : η[A.X].left = sp ε ≫ C₀.ι) {o : C₀.R →ₐ[M] Qb} (h1 : Rep C₀ 1 o)
  (h2 : ∀ a, o a = algebraMap M Qb (ε a))
include hε h2

theorem exists_data : ∃ F H : Fin C₀.n → C.R ⊗[M] C.R, ForAlmostAllPrimes fun _ _ e => ∀ r, 0 ≤ r → r < 1 →
    ∀ P P' w w', Rep C P w → Rep C P' w' → Close C.x e r w w' → ∃ u, Rep C₀ (P / P') u ∧ ∀ l,
      ‖e (productMap w w' (F l)) - 1‖ ≤ r ∧ (e (u (C₀.x l)) - e (o (C₀.x l))) *
        e (productMap w w' (F l)) = e (productMap w w' (H l)) := by
  obtain ⟨f, g, k, h3, h4⟩ := exists_diff C C₀ hε
  refine ⟨fun l => f ^ k (C₀.x l),
    fun l => g (C₀.x l) - algebraMap M _ (ε (C₀.x l)) * f ^ k (C₀.x l),
    ((lip₂ C.x C.gen f).and (ForAlmostAllPrimes.all fun l => lip₂ C.x C.gen (f ^ k (C₀.x l)))).mono
      fun p _ e h r r0 r1 P P' w w' k1 k2 k3 => ?_⟩
  have h5 := (h.1 r r0 _ _ _ _ (k3.refl r0) k3.symm).2.1
  obtain ⟨u, h6, h7⟩ := h4 P P' w w' k1 k2 fun h0 => by
    rw [h0, h3, map_zero, map_one, zero_sub, norm_neg, norm_one] at h5
    exact h5.not_gt r1
  refine ⟨u, h6, fun l => ⟨?_, ?_⟩⟩
  · have := (h.2 l r r0 _ _ _ _ (k3.refl r0) k3.symm).2.1
    rwa [map_pow (productMap w w), h3, one_pow, map_one] at this
  · rw [map_sub, map_mul, AlgHom.commutes, ← h2, ← h7, ← map_sub, ← map_mul, sub_mul]

include h1

theorem diff_close : ForAlmostAllPrimes fun _ _ e => ∀ r, 0 ≤ r → r < 1 → ∀ P P' w w', Rep C P w → Rep C P' w' →
    Close C.x e r w w' → ∃ u, Rep C₀ (P / P') u ∧ Close C₀.x e r u o := by
  obtain ⟨F, H, h3⟩ := exists_data C hε h2
  refine (h3.and ((ForAlmostAllPrimes.all fun l => lip₂ C.x C.gen (H l)).and
    (ForAlmostAllPrimes.all fun l => forAlmostAllPrimes_norm_le_one (ε (C₀.x l))))).mono fun p _ e h r r0 r1 P P' w w' k1 k2 k3 => ?_
  obtain ⟨u, h4, h5⟩ := h.1 r r0 r1 P P' w w' k1 k2 k3
  obtain ⟨u', h6, h7⟩ := h.1 r r0 r1 P P w w k1 k1 (k3.refl r0)
  obtain rfl := h1.unique (div_self' P ▸ h6)
  have h8 : ∀ l, ‖e (u (C₀.x l)) - e (o (C₀.x l))‖ ≤ r := fun l => by
    have k4 := (h.2.1 l r r0 _ _ _ _ (k3.refl r0) k3.symm).2.1
    have k5 : ‖e (productMap w w' (F l))‖ = 1 := by
      rw [eq_of_sub_lt (a := (1 : PadicAlgCl p))
        (by rw [norm_sub_rev, norm_one]; exact (h5 l).1.trans_lt r1), norm_one]
    rwa [← (h7 l).2, sub_self, zero_mul, sub_zero, ← (h5 l).2, norm_mul, k5,
      _root_.mul_one] at k4
  have h9 : ∀ l, ‖e (o (C₀.x l))‖ ≤ 1 := fun l => (h2 _).symm ▸ h.2.2 l
  exact ⟨u, h4, fun l => by simpa using add_le ((h8 l).trans r1.le) (h9 l), h9, h8⟩

omit C in
theorem diff_two : ForAlmostAllPrimes fun _ _ e => ∀ r, 0 ≤ r → r < 1 → ∀ P P' w w' u, Rep C₀ P w →
    Rep C₀ P' w' → Rep C₀ (P / P') u → Close C₀.x e r w o → Close C₀.x e r w' o →
    Close C₀.x e r u o → ∀ l, ‖e (u (C₀.x l)) - e (o (C₀.x l)) -
      (e (w (C₀.x l)) - e (w' (C₀.x l)))‖ ≤ r * r := by
  obtain ⟨F, H, h3⟩ := exists_data C₀ hε h2
  refine (h3.and (ForAlmostAllPrimes.all fun l => lip₂ C₀.x C₀.gen (H l))).mono
    fun p _ e h r r0 r1 P P' w w' u k1 k2 k3 k4 k5 k6 l => ?_
  obtain ⟨_, a1, a2⟩ := h.1 r r0 r1 P P' w w' k1 k2 (k4.trans k5.symm)
  obtain ⟨_, b1, b2⟩ := h.1 r r0 r1 P 1 w o k1 h1 k4
  obtain ⟨_, c1, c2⟩ := h.1 r r0 r1 P' 1 w' o k2 h1 k5
  obtain ⟨_, d1, d2⟩ := h.1 r r0 r1 P' P' w' w' k2 k2 (k5.refl r0)
  obtain rfl := k3.unique a1
  obtain rfl := k1.unique (div_one P ▸ b1)
  obtain rfl := k2.unique (div_one P' ▸ c1)
  obtain rfl := h1.unique (div_self' P' ▸ d1)
  have s1 := (h.2 l r r0 _ _ _ _ k4 k5).2.2
  have s2 := (h.2 l r r0 _ _ _ _ k5 k5).2.2
  convert sub_le (add_le (sub_le (sub_le s1 s2) (mul_le' (k6.sub l) (a2 l).1))
    (mul_le' (k4.sub l) (b2 l).1)) (mul_le' (k5.sub l) (c2 l).1) using 2
  linear_combination (a2 l).2 - (b2 l).2 + (c2 l).2 - (d2 l).2

omit C in
theorem torsion_free : ForAlmostAllPrimes fun p _ e => ∀ Q u, Rep C₀ Q u → ∀ r < 1, Close C₀.x e r u o →
    ∀ N : ℕ, N.Coprime p → Q ^ N = 1 → Q = 1 := by
  refine ((diff_close C₀ hε h1 h2).and (diff_two hε h1 h2)).mono
    fun p hp e h Q u k1 r₀ r1 k2 N hN hQ => ?_
  obtain ⟨r, hr⟩ : ∃ r, r = ‖fun l => e (u (C₀.x l)) - e (o (C₀.x l))‖ := ⟨_, rfl⟩
  have r0 : 0 ≤ r := hr ▸ norm_nonneg _
  have r2 : r < 1 := hr ▸ (pi_norm_lt_iff one_pos).2 fun l => (k2.sub l).trans_lt r1
  have k3 : Close C₀.x e r u o := ⟨k2.left, k2.right, fun l => hr ▸ norm_le_pi_norm
    (fun l => e (u (C₀.x l)) - e (o (C₀.x l))) l⟩
  have key : ∀ n : ℕ, ∃ v, Rep C₀ (Q⁻¹ ^ n) v ∧ Close C₀.x e r v o ∧ ∀ l,
      ‖e (v (C₀.x l)) - e (o (C₀.x l)) + n * (e (u (C₀.x l)) - e (o (C₀.x l)))‖ ≤ r * r := by
    intro n
    induction n with
    | zero => exact ⟨o, h1, k3.symm.refl r0, fun l => by simpa using mul_nonneg r0 r0⟩
    | succ n ih =>
      obtain ⟨v, a1, a2, a3⟩ := ih
      obtain ⟨v', b1, b2⟩ := h.1 r r0 r2 _ _ _ _ a1 k1 (a2.trans k3.symm)
      refine ⟨v', by rwa [pow_succ, ← div_eq_mul_inv], b2, fun l => ?_⟩
      convert add_le (h.2 r r0 r2 _ _ _ _ _ a1 k1 b1 a2 k3 b2 l) (a3 l) using 2
      push_cast
      ring
  obtain ⟨v, a1, -, a3⟩ := key N
  rw [inv_pow, hQ, inv_one] at a1
  obtain rfl := h1.unique a1
  have hN' : ‖(N : PadicAlgCl p)‖ = 1 := (IsUltrametricDist.norm_natCast_le_one _ _).antisymm
    (not_lt.1 fun k => hp.out.coprime_iff_not_dvd.1 hN.symm (nat_lt_iff.1 k))
  have h3 : r ≤ r * r := hr.trans_le ((pi_norm_le_iff_of_nonneg (mul_nonneg r0 r0)).2 fun l => by
    simpa [hN'] using a3 l)
  have h4 : r = 0 := by nlinarith
  exact k1.eq h1 fun l => e.injective (sub_eq_zero.1 (norm_le_zero_iff.1 (h4 ▸ k3.sub l)))

omit C hε h1 h2 in
theorem almost : AlmostUnramified := by
  intro M _ A
  obtain ⟨J, _, C, hC⟩ := exists_charts A.X.hom
  obtain ⟨j₀, ε, hε⟩ := exists_origin C hC
  obtain ⟨o, h1, h2⟩ := rep_one hε
  obtain ⟨m, hm⟩ := ((integral_chart C hC).and ((ForAlmostAllPrimes.all fun j => diff_close (C j) hε h1 h2).and
    (torsion_free hε h1 h2))).exists
  refine ⟨m, fun p _ e hp N hN ψ hψ hI P hP => ?_⟩
  obtain ⟨k1, k2, k3⟩ := hm p hp e
  obtain ⟨j, w, a1, a2⟩ := k1 P
  obtain ⟨w', b1, b2⟩ := a1.act ⟨ψ, hψ⟩
  have c1 : ∀ l, ‖e (w' ((C j).x l)) - e (w ((C j).x l))‖ < 1 := fun l => by
    simpa [b2] using hI _ (a2 l)
  have c2 := (pi_norm_lt_iff one_pos).2 c1
  obtain ⟨u, d1, d2⟩ := k2 j _ (norm_nonneg _) c2 _ _ _ _ b1 a1
    ⟨fun l => by simpa using add_le (c1 l).le (a2 l), a2, norm_le_pi_norm
      fun l => e (w' ((C j).x l)) - e (w ((C j).x l))⟩
  exact (ActionOnPoints.moves_iff ⟨ψ, hψ⟩).2 (div_eq_one.1 (k3 _ u d1 _ c2 d2 N hN
    (by rw [div_pow, ← map_pow, hP, map_one, div_one])))

end Five.ValuativeLift
