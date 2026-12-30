import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaussHyperplaneStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.GaussNormSupremum
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.CurveIntegrality.IntegralValuedPolynomials

namespace AbsoluteGrothendieck.CrossedProductTowers.GaussHyperplaneBound
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem Polynomial

noncomputable section

section Nodes
variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem norm_coeff_le_of_norm_eval_nodes_le (ι : ℂ_[p] →+* K) (hι : ∀ a, ‖ι a‖ = ‖a‖) (T : Finset ℂ_[p])
    (hle : ∀ t ∈ T, ‖t‖ ≤ 1) (hsep : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → 1 ≤ ‖t - t'‖)
    (Q : K[X]) (hdeg : Q.natDegree < T.card) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ t ∈ T, ‖Q.eval (ι t)‖ ≤ M) (k : ℕ) : ‖Q.coeff k‖ ≤ M := by
  classical
  set v : ℂ_[p] → K := fun t => ι t with hv
  have hinj : Set.InjOn v T := fun t _ t' _ h => ι.injective h
  have hdeg' : Q.degree < T.card :=
    lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hdeg)
  have hQ := Lagrange.eq_interpolate hinj hdeg'
  have hWb : ∀ i ∈ T, AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.weightedCoeffLeOne 1 (Lagrange.basis T v i) := by
    intro i hi
    unfold Lagrange.basis
    refine AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.weightedCoeffLeOne_prod one_pos _ _ fun j hj => ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hjT : j ∈ T := Finset.mem_of_mem_erase hj
    refine AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.weightedCoeffLeOne_basisDivisor one_pos _ _ ?_ ?_
    · have : v i - v j = ι (i - j) := by simp [hv]
      rw [this, hι]
      exact hsep i hi j hjT (Ne.symm hji)
    · rw [hv]; simp only; rw [hι]; exact hle j hjT
  rw [hQ]
  simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hM0 ?_
  intro i hi
  rw [norm_mul]
  have h2 : ‖(Lagrange.basis T v i).coeff k‖ ≤ 1 := by simpa using hWb i hi k
  calc ‖Q.eval (v i)‖ * ‖(Lagrange.basis T v i).coeff k‖ ≤ M * 1 :=
        mul_le_mul (hM i hi) h2 (norm_nonneg _) hM0
    _ = M := mul_one M

end Nodes

section Att
variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem norm_sum_integral_mul_le {m : ℕ} (ι : ℂ_[p] →+* K) (hι : ∀ a, ‖ι a‖ = ‖a‖) (a : Fin m → ℂ_[p])
    (ha : ∀ k, ‖a k‖ ≤ 1) (b : Fin m → K) : ‖∑ k, ι (a k) * b k‖ ≤ ‖b‖ := by
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun k _ => ?_
  rw [norm_mul, hι]
  calc ‖a k‖ * ‖b k‖ ≤ 1 * ‖b‖ := mul_le_mul (ha k) (norm_le_pi_norm b k) (norm_nonneg _) zero_le_one
    _ = ‖b‖ := one_mul _

theorem exists_integral_point_norm_sum_eq_norm (ι : ℂ_[p] →+* K) (hι : ∀ a, ‖ι a‖ = ‖a‖) {r m : ℕ} (b : Fin r → Fin m → K) :
    ∃ a : Fin m → ℂ_[p], (∀ k, ‖a k‖ ≤ 1) ∧ ∀ i, ‖∑ k, ι (a k) * b i k‖ = ‖b i‖ := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨fun k => Fin.elim0 k, fun k => Fin.elim0 k, fun i => by rw [Subsingleton.elim (b i) 0, norm_zero, Finset.univ_eq_empty, Finset.sum_empty, norm_zero]⟩
  obtain ⟨T, hcard, hle, hsep⟩ :=
    AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.exists_finset_unit_ball_one_le_norm_sub (C := ℂ_[p]) (AbsoluteGrothendieck.TiltCurvesLeaf.cl_res) (r * m + 1)
  set P : Fin r → K[X] := fun i => ∑ k, C (b i k) * X ^ (k : ℕ) with hP
  have hPe : ∀ i (t : ℂ_[p]), (P i).eval (ι t) = ∑ k : Fin m, ι (t ^ (k : ℕ)) * b i k := by
    intro i t; simp only [hP, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, map_pow]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hPd : ∀ i, (P i).natDegree < m := by
    intro i
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := m - 1) fun k _ => ?_) (by omega)
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_X_pow]; omega
  have hPc : ∀ i (k : Fin m), (P i).coeff k = b i k := by
    intro i k
    simp only [hP, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj; rw [if_neg (fun h => hj (Fin.ext h.symm))]; simp
    · simp
  set B : Fin r → Finset ℂ_[p] := fun i => T.filter fun t => ‖(P i).eval (ι t)‖ < ‖b i‖ with hB
  have hBc : ∀ i, (B i).card < m := by
    intro i
    by_contra hc
    push Not at hc
    obtain ⟨T', hT'B, hT'c⟩ := Finset.exists_subset_card_eq hc
    have hT'T : T' ⊆ T := hT'B.trans (Finset.filter_subset _ _)
    have hne : T'.Nonempty := by rw [← Finset.card_pos, hT'c]; exact hm
    obtain ⟨t0, ht0, hmax⟩ := Finset.exists_max_image T' (fun t => ‖(P i).eval (ι t)‖) hne
    have hlt : ‖(P i).eval (ι t0)‖ < ‖b i‖ := (Finset.mem_filter.mp (hT'B ht0)).2
    have hco := norm_coeff_le_of_norm_eval_nodes_le ι hι T' (fun t ht => hle t (hT'T ht))
      (fun t ht t' ht' h => hsep t (hT'T ht) t' (hT'T ht') h) (P i) (by rw [hT'c]; exact hPd i)
      _ (norm_nonneg _) hmax
    have : ‖b i‖ ≤ ‖(P i).eval (ι t0)‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k => ?_
      rw [← hPc i k]; exact hco k
    linarith
  have hU : (Finset.univ.biUnion B).card < T.card := by
    calc (Finset.univ.biUnion B).card ≤ ∑ i, (B i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin r, (m - 1) := Finset.sum_le_sum fun i _ => by have := hBc i; omega
      _ = r * (m - 1) := by simp
      _ < T.card := by rw [hcard]; have : r * (m - 1) ≤ r * m := Nat.mul_le_mul_left _ (by omega); omega
  obtain ⟨t, htT, htU⟩ : ∃ t ∈ T, t ∉ Finset.univ.biUnion B := by
    by_contra h
    push Not at h
    exact absurd (Finset.card_le_card (fun t ht => h t ht)) (not_le.mpr hU)
  have ht1 : ‖t‖ ≤ 1 := hle t htT
  refine ⟨fun k => t ^ (k : ℕ), fun k => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ht1, fun i => ?_⟩
  refine le_antisymm (norm_sum_integral_mul_le ι hι _ (fun k => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ht1) _) ?_
  rw [← hPe]
  by_contra hlt
  push Not at hlt
  exact htU (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨htT, hlt⟩⟩)

end Att

end
end AbsoluteGrothendieck.CrossedProductTowers.GaussHyperplaneBound
