import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.GaussPointBase.FixedFields
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.ResidueField

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.Base

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.GaussPointSenTheory.G AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.PB

noncomputable section

variable {p : ℕ} [Fact p.Prime] (K : IntermediateField (completedMaxUnramified p) ℂ_[p])

theorem exists_norm_aeval_lt_one_finiteExt (P : Polynomial K) (hm : P.Monic) (hd : 0 < P.natDegree)
    (hc : ∀ i, ‖(P.coeff i : ℂ_[p])‖ ≤ 1) :
    ∃ x ∈ K, ‖x‖ ≤ 1 ∧ ‖Polynomial.aeval x P‖ < 1 := by
  classical
  set n := P.natDegree with hn
  have hb : ∀ i : Fin n, ∃ b ∈ completedMaxUnramified p, ‖(P.coeff i : ℂ_[p]) - b‖ < 1 :=
    fun i => exists_completedMaxUnramified_norm_sub_lt_one _ (hc i)
  choose b hbK hbn using hb
  let b' : Fin n → completedMaxUnramified p := fun i => ⟨b i, hbK i⟩
  let Q : Polynomial (completedMaxUnramified p) := ∑ i : Fin n, Polynomial.C (b' i) * Polynomial.X ^ (i : ℕ)
  let P0 : Polynomial (completedMaxUnramified p) := Polynomial.X ^ n + Q
  have hQdeg : Q.degree < n := Polynomial.degree_sum_fin_lt b'
  have hP0m : P0.Monic := Polynomial.monic_X_pow_add hQdeg
  have hP0d : P0.natDegree = n := by
    have h1 : Q.degree < (Polynomial.X ^ n : Polynomial (completedMaxUnramified p)).degree := by
      rw [Polynomial.degree_X_pow]; exact hQdeg
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt h1, Polynomial.natDegree_X_pow]
  have hQc : ∀ k : ℕ, Q.coeff k = if h : k < n then b' ⟨k, h⟩ else 0 := by
    intro k
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨k, h⟩]
      · simp
      · intro c _ hc'
        rw [if_neg]
        intro hk
        exact hc' (Fin.ext hk.symm)
      · simp
    · refine Finset.sum_eq_zero fun c _ => ?_
      rw [if_neg]
      intro hk
      exact h (hk ▸ c.2)
  have hbnorm : ∀ i : Fin n, ‖b i‖ ≤ 1 := by
    intro i
    have h1 : b i = (P.coeff i : ℂ_[p]) + -((P.coeff i : ℂ_[p]) - b i) := by ring
    rw [h1]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hc i) ?_)
    rw [norm_neg]
    exact (hbn i).le
  have hP0c : ∀ i, ‖(P0.coeff i : ℂ_[p])‖ ≤ 1 := by
    intro i
    simp only [P0, Polynomial.coeff_add, Polynomial.coeff_X_pow, hQc]
    by_cases hi : i < n
    · rw [if_neg hi.ne, dif_pos hi, zero_add]
      exact hbnorm ⟨i, hi⟩
    · rw [dif_neg hi, add_zero]
      split_ifs <;> simp
  obtain ⟨x, hxK, hx1, hxP⟩ :=
    (AbsoluteGrothendieck.PadicGaloisTowers.Top.unramifiedDiscreteProps_holds p).K'_res P0 hP0m (by rw [hP0d]; exact hd) hP0c
  refine ⟨x, mem_intermediateField_of_mem_completedMaxUnramified K hxK, hx1, ?_⟩
  have hPx : Polynomial.aeval x P = x ^ n + ∑ i : Fin n, (P.coeff i : ℂ_[p]) * x ^ (i : ℕ) := by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, ← hn, hm.coeff_natDegree, one_smul,
      add_comm, ← Fin.sum_univ_eq_sum_range (fun i => P.coeff i • x ^ i) n]
    congr 1
  have hP0x : Polynomial.aeval x P0 = x ^ n + ∑ i : Fin n, b i * x ^ (i : ℕ) := by
    simp only [P0, Q, map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C]
    rfl
  have hdiff : ‖Polynomial.aeval x P - Polynomial.aeval x P0‖ < 1 := by
    rw [hPx, hP0x, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    set u : Fin n → ℝ := fun i => ‖(P.coeff (i : ℕ) : ℂ_[p]) - b i‖ with hu
    have hC0 : 0 ≤ (Finset.univ : Finset (Fin n)).sup' hne u :=
      le_trans (norm_nonneg _) (Finset.le_sup' u (Finset.mem_univ ⟨0, hd⟩))
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        ‖(P.coeff (i : ℕ) : ℂ_[p]) * x ^ (i : ℕ) - b i * x ^ (i : ℕ)‖ ≤
          (Finset.univ : Finset (Fin n)).sup' hne u := by
      intro i _
      rw [← sub_mul, norm_mul, norm_pow]
      have h2 : ‖x‖ ^ (i : ℕ) ≤ 1 := pow_le_one₀ (norm_nonneg _) hx1
      have h3 : u i ≤ (Finset.univ : Finset (Fin n)).sup' hne u := Finset.le_sup' u (Finset.mem_univ i)
      calc ‖(P.coeff (i : ℕ) : ℂ_[p]) - b i‖ * ‖x‖ ^ (i : ℕ)
          ≤ ‖(P.coeff (i : ℕ) : ℂ_[p]) - b i‖ * 1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
        _ = u i := mul_one _
        _ ≤ _ := h3
    refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC0 hterm) ?_
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' hne u
    rw [hj]
    exact hbn j
  have : Polynomial.aeval x P = (Polynomial.aeval x P - Polynomial.aeval x P0) +
      Polynomial.aeval x P0 := by ring
  rw [this]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hdiff hxP)

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.Base
