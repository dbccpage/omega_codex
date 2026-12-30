import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.SubPadicGalois

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Polynomial

theorem mem_range_of_not_missesAlgebraicNumber {K F : Type} [Field K] [Field F] [CharZero F] (h : ¬ MissesAlgebraicNumber K) (ι : K →+* F) {b : F} (hb : IsAlgebraic ℚ b) : b ∈ ι.range := by
  obtain ⟨f, f0, fb⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ F).2 hb
  have d : 0 < f.natDegree := natDegree_pos_of_aeval_root f0 fb (by simp)
  have s : (f.map (Int.castRingHom K)).Splits := by
    by_contra c
    exact h ⟨f, d, c⟩
  have e : (f.map (Int.castRingHom K)).map ι = f.map (algebraMap ℤ F) := by rw [Polynomial.map_map]; congr 1; ext; simp
  have : b ∈ ((f.map (Int.castRingHom K)).map ι).roots := by
    rw [e, mem_roots ((Polynomial.map_ne_zero_iff (algebraMap ℤ F).injective_int).2 f0), IsRoot.def, eval_map_algebraMap, fb]
  rw [s.roots_map, Multiset.mem_map] at this
  obtain ⟨a, -, ha⟩ := this
  exact ⟨a, ha⟩

theorem exists_isAlgebraic_norm_sub_lt₄ {p : ℕ} [Fact p.Prime] (a : PadicAlgCl p) {δ : ℝ} (h : 0 < δ) : ∃ b, IsAlgebraic ℚ b ∧ ‖a - b‖ < δ := by
  have i : IsIntegral ℚ_[p] a := Algebra.IsIntegral.isIntegral a
  have n := (minpoly.natDegree_pos i).ne'
  have m : 0 < max ‖a‖ 1 := by positivity
  have e : 0 < (δ / max ‖a‖ 1) ^ (minpoly ℚ_[p] a).natDegree / ((minpoly ℚ_[p] a).natDegree + 1) := by positivity
  obtain ⟨g, g1, g2, g3⟩ := exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt (K := ℚ) (Padic.denseRange_ratCast p) (minpoly.monic i) e
  obtain ⟨b, b1, b2⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt e (minpoly.aeval _ a) (minpoly.monic i) (g1.map _) (g2 ▸ g.natDegree_map _) g3 (IsAlgClosed.splits _)
  refine ⟨b, ⟨g, g1.ne_zero, by simpa using (mem_aroots.1 b1).2⟩, b2.trans_eq ?_⟩
  rw [mul_div_cancel₀ _ (by positivity), Real.pow_rpow_inv_natCast (by positivity) n, div_mul_cancel₀ _ m.ne']

theorem nonclosedMissesAlgebraic_holds : NonclosedMissesAlgebraic := by
  intro p _ K _ _ h
  refine ⟨fun a => ?_, fun {_} a => ?_⟩ <;> by_contra c <;> apply h
  · have := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
    exact IsAlgClosed.of_ringEquiv _ _ (RingEquiv.ofBijective (algebraMap K (AlgebraicClosure K))
      ⟨RingHom.injective _, fun b => mem_range_of_not_missesAlgebraicNumber c _ (Algebra.IsAlgebraic.isAlgebraic b)⟩).symm
  · let ι : K →ₐ[ℚ_[p]] PadicAlgCl p := IsAlgClosed.lift
    refine IsAlgClosed.of_ringEquiv _ _ (RingEquiv.ofBijective ι.toRingHom ⟨RingHom.injective _, fun a => ?_⟩).symm
    have i : IsIntegral ℚ_[p] a := Algebra.IsIntegral.isIntegral a
    obtain ⟨δ, d0, d⟩ := Metric.isOpen_iff.1 (((minpoly ℚ_[p] a).rootSet_finite (PadicAlgCl p)).sdiff (t := {a})).isClosed.isOpen_compl a (by simp)
    obtain ⟨b, b1, b2⟩ := exists_isAlgebraic_norm_sub_lt₄ a d0
    have k := IsKrasner.krasner (K := ℚ_[p]) (x := a) (y := b) (minpoly.irreducible i).separable (IsAlgClosed.splits _) (Algebra.IsIntegral.isIntegral b) fun a' h1 h2 =>
      b2.trans_le (not_lt.1 fun l => d (mem_ball_iff_norm'.2 l) ⟨(isConjRoot_iff_mem_minpoly_rootSet i).1 h1, h2.symm⟩)
    exact (IntermediateField.adjoin_simple_le_iff (K := ι.fieldRange)).2 (mem_range_of_not_missesAlgebraicNumber c ι.toRingHom b1) k
end ProPGrothendieck.HyperbolicCurves
