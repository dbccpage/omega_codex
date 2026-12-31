import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.ValuesAndClasses

namespace AbsoluteGrothendieck.CurvePlaceCharts
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences Polynomial
open AbsoluteGrothendieck.GoodReductionLogForms (Val Tr)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {X : Cv k}

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem aevalAeval_eq_eval_map_aeval (u y : F) (p : K[X][X]) :
    aevalAeval u y p = (p.map (aeval u : K[X] →ₐ[K] F).toRingHom).eval y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Polynomial.map_add, eval_add, hp, hq]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    simp

theorem aevalAeval_mem_adjoin_pair (u y : F) (p : K[X][X]) : aevalAeval u y p ∈ K⟮u, y⟯ := by
  have hu : K⟮u⟯ ≤ K⟮u, y⟯ := IntermediateField.adjoin.mono _ _ _ (by simp)
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    exact mul_mem (hu ((IntermediateField.mem_adjoin_simple_iff _ _).2 ⟨c, 1, by simp⟩))
      (pow_mem (IntermediateField.subset_adjoin _ _ (by simp)) n)

theorem exists_mul_aevalAeval_eq_of_mem_adjoin_pair {u y f : F} (hf : f ∈ K⟮u, y⟯) :
    ∃ p q : K[X][X], aevalAeval u y q ≠ 0 ∧ f * aevalAeval u y q = aevalAeval u y p := by
  have h : Algebra.adjoin K {u, y} ≤ (aevalAeval u y : K[X][X] →ₐ[K] F).range := Algebra.adjoin_le (by
    rintro z (rfl | rfl)
    · exact ⟨C Polynomial.X, aevalAeval_X _ _⟩
    · exact ⟨Polynomial.X, aevalAeval_Y _ _⟩)
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hf
  obtain ⟨p, rfl⟩ := h hr
  obtain ⟨q, rfl⟩ := h hs
  by_cases h0 : aevalAeval u y q = 0
  · refine ⟨0, 1, by rw [map_one]; exact one_ne_zero, ?_⟩
    show aevalAeval u y p / aevalAeval u y q * _ = _
    rw [h0, div_zero, zero_mul, map_zero]
  · exact ⟨p, q, h0, div_mul_cancel₀ _ h0⟩

theorem exists_bivariate_map_aeval_eq_C_mul_map (u : F) (m : K⟮u⟯[X]) : ∃ (G : K[X][X]) (q : K[X]), aeval u q ≠ 0 ∧
    G.map (aeval u : K[X] →ₐ[K] F).toRingHom = C (aeval u q) * m.map (algebraMap K⟮u⟯ F) := by
  induction m using Polynomial.induction_on' with
  | add a b ha hb =>
    obtain ⟨G, q, h1, h2⟩ := ha
    obtain ⟨G', q', h1', h2'⟩ := hb
    refine ⟨C q' * G + C q * G', q * q', by rw [map_mul]; exact mul_ne_zero h1 h1', ?_⟩
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, h2, h2', map_C, map_C, Polynomial.map_add,
      map_mul, map_mul]
    show C (aeval u q') * _ + C (aeval u q) * _ = _
    ring
  | monomial n c =>
    obtain ⟨r, s, h⟩ := (IntermediateField.mem_adjoin_simple_iff _ _).1 c.2
    by_cases h0 : aeval u s = 0
    · rw [h0, div_zero] at h
      refine ⟨0, 1, by rw [map_one]; exact one_ne_zero, ?_⟩
      rw [Polynomial.map_monomial, show algebraMap K⟮u⟯ F c = 0 from h]
      simp
    · refine ⟨monomial n r, s, h0, ?_⟩
      rw [Polynomial.map_monomial, Polynomial.map_monomial, show algebraMap K⟮u⟯ F c = _ from h, C_mul_monomial,
        mul_div_cancel₀ _ h0]
      rfl

theorem exists_bivariate_relation_natDegree_eq_minpoly {u : F} (hu : Transcendental K u) [FiniteDimensional K⟮u⟯ F] (y : F) : ∃ G : K[X][X],
    aevalAeval u y G = 0 ∧ G.map (evalRingHom 0) ≠ 0 ∧ G.natDegree = (minpoly K⟮u⟯ y).natDegree := by
  have hi : Function.Injective (aeval u : K[X] →ₐ[K] F).toRingHom := transcendental_iff_injective.1 hu
  obtain ⟨G, q, h1, h2⟩ := exists_bivariate_map_aeval_eq_C_mul_map u (minpoly K⟮u⟯ y)
  have hm : (minpoly K⟮u⟯ y).map (algebraMap K⟮u⟯ F) ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero_of_finite _ y)
  have hG : G ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at h2
    exact mul_ne_zero (C_ne_zero.2 h1) hm h2.symm
  have hd : G.natDegree = (minpoly K⟮u⟯ y).natDegree := by
    rw [← natDegree_map_eq_of_injective hi, h2, natDegree_C_mul h1, natDegree_map]
  have h0 : aevalAeval u y G = 0 := by
    rw [aevalAeval_eq_eval_map_aeval, h2, eval_mul, eval_map_algebraMap, minpoly.aeval, mul_zero]
  obtain ⟨n, G', g1, rfl⟩ := WfDvdMonoid.max_power_factor' (x := (C Polynomial.X : K[X][X])) hG
    (fun h => not_isUnit_X (isUnit_C.1 h))
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hu isAlgebraic_zero
  refine ⟨G', ?_, fun h => g1 ((C_dvd_iff_dvd_coeff _ _).2 fun i => X_dvd_iff.2 ?_), ?_⟩
  · rw [map_mul, map_pow, aevalAeval_X] at h0
    exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero n hu0)
  · have := congrArg (fun p => Polynomial.coeff p i) h
    simpa [coeff_map, coeff_zero_eq_eval_zero] using this
  · rw [← hd, ← C_pow, natDegree_C_mul (pow_ne_zero n X_ne_zero)]
end

theorem val_aeval_eq_eval {W : Place k X.F} {u : X.F} {a : k} (hu : Val W u a) (p : k[X]) : Val W (aeval u p) (p.eval a) := by
  induction p using Polynomial.induction_on with
  | C c => rw [aeval_C, eval_C]; exact place_val_algebraMap W c
  | add p q hp hq => rw [map_add, eval_add]; exact place_val_add₂ hp hq
  | monomial n c h => rw [pow_succ, ← mul_assoc, map_mul, eval_mul, aeval_X, eval_X]; exact place_val_mul₃ h hu

theorem val_aevalAeval_evalEval {W : Place k X.F} {u y : X.F} {a b : k} (hu : Val W u a) (hy : Val W y b) (p : k[X][X]) :
    Val W (aevalAeval u y p) (p.evalEval a b) := by
  induction p using Polynomial.induction_on with
  | C c => rw [aevalAeval_C, evalEval_C]; exact val_aeval_eq_eval hu c
  | add p q hp hq => rw [map_add, evalEval_add]; exact place_val_add₂ hp hq
  | monomial n c h => rw [pow_succ, ← mul_assoc, map_mul, evalEval_mul, aevalAeval_Y, evalEval_X]; exact place_val_mul₃ h hy

end
end AbsoluteGrothendieck.CurvePlaceCharts
