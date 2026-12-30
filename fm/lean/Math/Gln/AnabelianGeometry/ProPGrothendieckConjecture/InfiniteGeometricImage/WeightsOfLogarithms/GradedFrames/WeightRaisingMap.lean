import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.GradedFrames.ValueAtOrigin

noncomputable section
namespace ProPGrothendieck.SO.F
open PowerSeries Matrix ProPGrothendieck.SO.P
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
variable {k Ω : Type} [Field k] [CharZero k] [Field Ω] [Algebra k Ω] {j : k⟦X⟧ →ₐ[k] Ω}
theorem eq_zero_and_eq_zero_of_natCast_add_eq_zero {a b : ℕ} (h : (a : k) + b = 0) : a = 0 ∧ b = 0 := by rw [← Nat.cast_add, Nat.cast_eq_zero] at h; omega
omit [CharZero k] in
theorem Up_succ_of_eq_zero {I A : Type} [Zero A] {μ : I → k} {m m' : k} {x : I → A} (u : Up μ m x) (e : m' = m + 1) (z : ∀ a, μ a = m → x a = 0) : Up μ m' x := fun a n => (u a n).elim fun i o => by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := i) (by rintro rfl; exact n (z a (by simpa using o)))
  exact ⟨i, by rw [o, e]; push_cast; ring⟩
theorem weightRaising_leading_part {I J : Type} [Fintype I] {μ : I → k} {ν : J → k} {m m' : k} {T : Matrix J I (PolynomialPowerSeries k⟦X⟧)} {y : I → Ω} (u : Up μ m y) (H : ∀ a b (i s : ℕ), μ b = m + i → cf s 0 0 (T a b) ≠ 0 → ν a = m' + i + s) :
    Up ν m' (T.map (ez j) *ᵥ y) ∧ ∀ a, ν a = m' → (T.map (ez j) *ᵥ y) a = ∑ b, algebraMap k Ω (cf 0 0 0 (T a b)) * y b :=
  ⟨weight_filtration_mulVec u fun a b i e z => by_contra fun c => z ((eval_origin_eq_coeff_mul_X_pow (i := 0) fun s o => (c ⟨i + s, by rw [H a b i s e o]; push_cast; ring⟩).elim).trans (by rw [show cf 0 0 0 (T a b) = 0 from by_contra fun o => c ⟨i, by simpa using H a b i 0 e o⟩, map_zero, zero_mul])),
    fun a o => Finset.sum_congr rfl fun b _ => (eq_or_ne (y b) 0).elim (fun z => by rw [z, mul_zero, mul_zero]) fun z => (u b z).elim fun i e => congrArg (· * y b)
      ((eval_origin_eq_coeff_mul_X_pow (i := 0) fun s w => (eq_zero_and_eq_zero_of_natCast_add_eq_zero (k := k) (a := i) (by linear_combination o - H a b i s e w)).2).trans (by rw [pow_zero, mul_one]))⟩
variable {h n : ℕ} {β : k} {P : GeneratorValueData k h} {μ : Fin h ⊕ Fin h → k} {g g' B : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) (PolynomialPowerSeries k⟦X⟧)} {φ : PolynomialPowerSeries k⟦X⟧}
theorem WeightRaisingCondition.ld (G : WeightRaisingCondition n β P μ g g' B φ) {m m' : k} {y : _ → Ω} (u : Up μ m y) (e : m' = m + 1) : Up μ m' (B.map (ez j) *ᵥ y) ∧ ∀ a, μ a = m' → (B.map (ez j) *ᵥ y) a = ∑ b, algebraMap k Ω (cf 0 0 0 (B a b)) * y b :=
  weightRaising_leading_part u fun a b i s o z => by have := G.2.2.2.1 a b s 0 0 z; push_cast at this; linear_combination this + o - e
omit [CharZero k] in
theorem WeightRaisingCondition.cc (G : WeightRaisingCondition n β P μ g g' B φ) : c0 g * c0 g' = 1 ∧ c0 g' * c0 g = 1 ∧ ∀ y, c0 B *ᵥ (c0 g' *ᵥ y) = -(c0 g' *ᵥ (c0 P.B *ᵥ y)) := by
  obtain ⟨c, e, -⟩ := exists_ringHom_constant_coeff_leibniz (k := k)
  have a : F.c0 g * F.c0 g' = 1 ∧ F.c0 g' * F.c0 g = 1 := by simp [F.c0, ← e, ← Matrix.map_mul, G.1]
  refine ⟨a.1, a.2, fun y => ?_⟩
  rw [← Matrix.one_mul (F.c0 B), ← a.2, Matrix.mul_assoc, G.2.2.2.2.1, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, a.1, Matrix.mul_one, Matrix.mul_neg, neg_mulVec, mulVec_mulVec]
omit [CharZero k] in
theorem constant_mulVec_linear_coeff_eq (oP : P.IsCocycleOperatorPair 0 n) (o : cf 0 0 0 ∘ P.ξ = 0) : c0 P.B *ᵥ (cf 0 0 1 ∘ P.ξ) = cf 1 0 0 ∘ P.ξ := (low_coeff_comp_mulVec_eq_constant_mulVec P.B o).2.1.symm.trans (funext fun a =>
  (congrArg (cf 0 0 1) (show (1 - 0 : k) • (X * dw (P.ξ a)) = (P.B *ᵥ P.ξ) a from sub_eq_zero.1 (congrFun oP.2.2.1 a))).symm.trans (by rw [sub_zero, one_smul]; exact (cf_aw (f := P.ξ a) 0 0 0).1.trans (by simp)))
theorem exists_graded_frame_of_linear_coeff_ne_zero (g1 : G1) [IsAlgClosed k] (b : β = 0 ∨ β = 1) (oP : P.IsCocycleOperatorPair β n) (o : P.O1) (a : cf 0 0 1 ∘ P.ξ ≠ 0) : ∃ μ g g' B φ, WeightRaisingCondition n β P μ g g' B φ :=
  let ⟨μ, _, B, φ, ⟨g, rfl⟩, G⟩ := g1 k h P β n b oP o a; ⟨μ, g.1, g.2, B, φ, ⟨g.3, g.4⟩, G⟩
theorem auxiliary_claim_of_inputs (lz : ResidueMapsRaiseWeight) (g1 : G1) (gt : GradedCohomologyBasis) (sq : StrictAtGoodPoint) : TA := by
  intro k Ω _ _ _ _ _ j j' h P Q j0 jj oP oQ o go eq u0 hu
  classical
  have a0 : cf 0 0 1 ∘ P.ξ ≠ 0 := fun z => o.2.1 (by rw [← constant_mulVec_linear_coeff_eq oP o.1, z, mulVec_zero])
  obtain ⟨μ, g, g', B, φ, G⟩ := exists_graded_frame_of_linear_coeff_ne_zero g1 (.inl rfl) oP o a0
  obtain ⟨r, ν, p, q, B', H⟩ := gt k h Q 0 _ (.inl rfl) oQ go.1
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := intertwining_at_origin_and_exists_smul_eq_sub lz j0 jj oP oQ o.1 go.1 eq G H rfl rfl
  obtain ⟨c1, -, c3⟩ := G.cc
  have e := c3 u0
  rw [hu, ← (low_coeff_comp_mulVec_eq_constant_mulVec g' o.1).2.1] at e
  let z : _ → Ω := fun b => if μ b = -1 then algebraMap k Ω ((c0 g' *ᵥ u0) b) else 0
  have uz : Up μ (-1) z := fun b w => ⟨0, by simpa using by_contra fun c => w (if_neg c)⟩
  have lz := G.ld (j := j) uz (neg_add_cancel 1).symm
  have l0 : ∀ a, μ a = 0 → (B.map (ez j) *ᵥ z) a = -algebraMap k Ω (cf 0 0 1 ((g' *ᵥ P.ξ) a)) := fun a w => by
    rw [lz.2 a w, ← map_neg, show -cf 0 0 1 ((g' *ᵥ P.ξ) a) = _ from (congrFun e a).symm, mulVec, dotProduct, map_sum]
    refine Finset.sum_congr rfl fun b _ => (eq_or_ne (cf 0 0 0 (B a b)) 0).elim (fun c => by simp [c]) fun c => ?_
    rw [map_mul, show z b = _ from if_pos (by have := G.2.2.2.1 a b 0 0 0 c; push_cast at this; linear_combination w - this)]; rfl
  have m0 : ∀ a, cf 0 0 1 ((g' *ᵥ P.ξ) a) ≠ 0 → μ a = 0 := fun a w => by simpa using G.xi oP.2.1 w
  have v := weight_filtration_sub (b1 _ (Up_succ_of_eq_zero (weight_filtration_sub lz.1 (y := -algebraMap k Ω ∘ cf 0 0 1 ∘ (g' *ᵥ P.ξ)) fun a w => ⟨0, by simpa using m0 a (by simpa using w)⟩) (zero_add 1).symm fun a w => sub_eq_zero.2 (l0 a w))) b2
  rw [← mulVec_sub, sub_neg_eq_add, add_sub_cancel_right, ← (b6 z (G.cy o.1 uz)).1] at v
  obtain ⟨x, x1, x2⟩ := (sq k Ω j' h r Q _ ν p q B' (B'.map (ez j')) oQ go H rfl _).2.2 v
  have dn : ∀ {y : _ → Ω}, Up μ 0 y → Up μ (-1) y := fun u a w => (u a w).elim fun i e => ⟨i + 1, by rw [e]; push_cast; ring⟩
  have y1 := (b3 x).1 x1
  have w := weight_filtration_sub uz (dn y1)
  obtain ⟨c, t⟩ := (b6 _ (G.cy o.1 (dn (G.ld (j := j) w (neg_add_cancel 1).symm).1))).2
  rw [← (b6 _ (G.cy o.1 w)).1, mulVec_sub (q.map _ * _), mulVec_mulVec x, b4, one_mulVec, mulVec_sub (B'.map _), x2, sub_self, mulVec_zero, sub_zero, mulVec_sub] at t
  obtain ⟨a, n⟩ := Function.ne_iff.1 (show cf 0 0 1 ∘ (g' *ᵥ P.ξ) ≠ 0 from fun z => a0 (by rw [← one_mulVec (_ ∘ _), ← c1, ← mulVec_mulVec, ← (low_coeff_comp_mulVec_eq_constant_mulVec g' o.1).2.1, z, mulVec_zero]))
  have z1 : ∀ {y : _ → Ω}, Up μ 1 y → y a = 0 := fun u => by_contra fun w => (u a w).elim fun i e => one_ne_zero (eq_zero_and_eq_zero_of_natCast_add_eq_zero (k := k) (a := 1) (b := i) (by push_cast; linear_combination m0 a n - e)).1
  have := congrFun t a
  rw [Pi.smul_apply, z1 b5, Pi.sub_apply, l0 a (m0 a n), z1 (G.ld y1 (zero_add 1).symm).1] at this
  exact n (by simpa using this)
end ProPGrothendieck.SO.F
