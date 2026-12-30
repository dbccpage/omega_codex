import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmallSetStatements

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.M
open Filter Classical

theorem orthogonal_vector_or_spans_up_to_multiple {R I A : Type} [CommRing R] [IsDomain R] [Fintype I] (w : A → I → R) :
    (∃ u : I → R, u ≠ 0 ∧ ∀ a, ∑ j, w a j * u j = 0) ∨
    ∀ i, ∃ (δ : R) (S : Finset A) (r : A → R), δ ≠ 0 ∧ ∀ j, (if j = i then δ else 0) = ∑ a ∈ S, r a * w a j := by
  let K := FractionRing R
  have inj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  let w' : A → I → K := fun a j => algebraMap R K (w a j)
  by_cases h : Submodule.span K (Set.range w') = ⊤
  · right
    intro i
    have hi : (Pi.single i 1 : I → K) ∈ Submodule.span K (Set.range w') := h ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hi
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) c.support c
    choose! r hr using hb
    refine ⟨b, c.support, r, nonZeroDivisors.coe_ne_zero b, fun j => inj ?_⟩
    have hj := congrFun hc j
    rw [Finsupp.sum, Finset.sum_apply] at hj
    rw [map_sum]
    have : ∑ a ∈ c.support, algebraMap R K (r a * w a j)
        = algebraMap R K b * ∑ a ∈ c.support, (c a • w' a) j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [map_mul, hr a ha, Algebra.smul_def, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [this, hj]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  · left
    obtain ⟨φ, hφ, hk⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) Finset.univ
      (fun j : I => φ (Pi.single j 1))
    choose! u hu using hb
    have hb0 : algebraMap R K b ≠ 0 := fun e =>
      nonZeroDivisors.coe_ne_zero b (inj (e.trans (map_zero _).symm))
    have key : ∀ x : I → K, φ x = ∑ j, x j * φ (Pi.single j 1) := fun x => by
      conv_lhs => rw [pi_eq_sum_univ' x]
      simp
    refine ⟨u, fun e => hφ ?_, fun a => inj ?_⟩
    · ext j
      have := hu j (Finset.mem_univ _)
      rw [e, Pi.zero_apply, map_zero, Algebra.smul_def] at this
      simpa [hb0] using this.symm
    · have h0 : φ (w' a) = 0 := hk (Submodule.subset_span ⟨a, rfl⟩)
      rw [key] at h0
      rw [map_sum, map_zero, ← mul_zero (algebraMap R K b), ← h0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, hu j (Finset.mem_univ _), Algebra.smul_def]
      simp only [w']
      ring

theorem exists_rational_expression_on_whole_line {k : Type} [Field k] (c : k → k)
    (h : ∃ f g : Polynomial k, g ≠ 0 ∧ ∀ᶠ a in cofinite, c a * g.eval a = f.eval a) :
    ∃ (D : ℕ) (f g : Fin D → k), g ≠ 0 ∧ ∀ a, c a * ∑ i, g i * a ^ (i : ℕ) = ∑ i, f i * a ^ (i : ℕ) := by
  obtain ⟨f, g, hg, h⟩ := h
  rw [Filter.eventually_cofinite] at h
  let P : Polynomial k := ∏ b ∈ h.toFinset, (Polynomial.X - Polynomial.C b)
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun b _ => Polynomial.X_sub_C_ne_zero b
  have hgP : g * P ≠ 0 := mul_ne_zero hg hP
  let D := (f * P).natDegree + (g * P).natDegree + 1
  refine ⟨D, fun i => (f * P).coeff i, fun i => (g * P).coeff i, fun e => ?_, fun a => ?_⟩
  · have := congrFun e ⟨(g * P).natDegree, by omega⟩
    exact hgP (Polynomial.leadingCoeff_eq_zero.1 this)
  · rw [Fin.sum_univ_eq_sum_range (fun i => (g * P).coeff i * a ^ i),
      Fin.sum_univ_eq_sum_range (fun i => (f * P).coeff i * a ^ i),
      ← Polynomial.eval_eq_sum_range' (by omega), ← Polynomial.eval_eq_sum_range' (by omega),
      Polynomial.eval_mul, Polynomial.eval_mul]
    by_cases ha : c a * g.eval a = f.eval a
    · rw [← ha, mul_assoc]
    · have : P.eval a = 0 := by
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero (h.mem_toFinset.2 ha) (by simp)
      simp [this]

end ProPGrothendieck.SurfaceActionLimitTower.M
