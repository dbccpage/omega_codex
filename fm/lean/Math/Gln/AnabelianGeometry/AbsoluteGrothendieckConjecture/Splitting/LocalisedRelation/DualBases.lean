import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.LocalisedRelation.StableJets

namespace AbsoluteGrothendieck.WeightTowerSplitting.R1
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule AbsoluteGrothendieck.OpenSubgroupModule.Sen AbsoluteGrothendieck.W71.Sn AbsoluteGrothendieck.MultivariableSenOperator.J MvPowerSeries Matrix
open AbsoluteGrothendieck.L0 (form)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
noncomputable section

theorem exists_dual_eigenvector_basis {K : Type*} [Field K] {m n : ℕ} (a : Fin m → Fin n → K) (k : Fin m → K) (M : Matrix (Fin n) (Fin n) K)
    (hli : ∀ c : Fin m → K, ∑ i, c i • a i = 0 → c = 0) (hsp : ∀ z, (∀ i, a i ⬝ᵥ z = 0) → z = 0)
    (hM : ∀ i z, a i ⬝ᵥ (M *ᵥ z) = k i * (a i ⬝ᵥ z)) :
    ∃ v : Fin m → Fin n → K, (∀ i j, i ≠ j → a i ⬝ᵥ v j = 0) ∧ (∀ j, M *ᵥ v j = k j • v j) ∧
      ∀ z, z = ∑ j, (a j ⬝ᵥ z) • v j := by
  classical
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (Fintype.linearCombination K a)
    (LinearMap.ker_eq_bot'.mpr fun c hc => hli c (by simpa [Fintype.linearCombination_apply] using hc))
  have h1 : ∀ i j, a i ⬝ᵥ (fun r => L (Pi.single r 1) j) = if i = j then 1 else 0 := fun i j => by
    have e1 : L (a i) = Pi.single i 1 := by
      simpa [Fintype.linearCombination_apply_single] using LinearMap.congr_fun hL (Pi.single i 1)
    have e2 := congrFun (LinearMap.pi_apply_eq_sum_univ L (a i)) j
    rw [e1, Pi.single_apply, Finset.sum_apply] at e2
    rw [if_congr eq_comm rfl rfl, e2]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Pi.smul_apply, smul_eq_mul]
    have e3 : (Pi.single r 1 : Fin n → K) = fun j => if r = j then 1 else 0 := by
      funext s; simp [Pi.single_apply, eq_comm]
    rw [← e3]
  refine ⟨fun j r => L (Pi.single r 1) j, fun i j hij => by rw [h1, if_neg hij], fun j => ?_, fun z => ?_⟩
  · refine sub_eq_zero.mp (hsp _ fun i => ?_)
    rw [dotProduct_sub, hM, dotProduct_smul, h1]
    split_ifs with hij
    · rw [hij, smul_eq_mul, sub_self]
    · simp
  · refine sub_eq_zero.mp (hsp _ fun i => ?_)
    rw [dotProduct_sub, dotProduct_sum]
    simp [dotProduct_smul, h1]

theorem mem_of_forall_annihilator_dotProduct_eq_zero {K : Type*} [Field K] {n : ℕ} (W : Submodule K (Fin n → K)) {v : Fin n → K}
    (hv : ∀ x, (∀ z ∈ W, x ⬝ᵥ z = 0) → x ⬝ᵥ v = 0) : v ∈ W := by
  by_contra h
  obtain ⟨f, hf, hW⟩ := Submodule.exists_le_ker_of_notMem h
  have e : ∀ z, (fun r => f fun s => if r = s then 1 else 0) ⬝ᵥ z = f z := fun z => by
    rw [LinearMap.pi_apply_eq_sum_univ f z, dotProduct_comm]; rfl
  exact hf (e v ▸ hv _ fun z hz => (e z).trans (hW hz))

variable {p : ℕ} [Fact p.Prime] {h : ℕ} {act : OpenInertiaAction p h} {N : Matrix (Fin h) (Fin h) ℂ_[p]}

theorem orderAtLeast_two_X_sub_log (k : Fin h) : OrderAtLeast₂ 2 (X k - logOneAddX₂ p k) := by
  classical
  intro e he
  have e0 : coeff e (logOneAddX₂ p k) =
    if e = Finsupp.single k (e k) ∧ 0 < e k then (-1 : ℂ_[p]) ^ (e k + 1) / (e k : ℂ_[p]) else 0 := rfl
  rw [map_sub, coeff_X, e0]
  by_cases h1 : e = Finsupp.single k 1
  · subst h1; simp
  · rw [if_neg h1, if_neg, sub_self]
    rintro ⟨h2, h3⟩
    have : e.degree = e k := by rw [h2]; simp
    exact h1 (by rw [h2]; congr 1; omega)

theorem orderAtLeast_two_derivation_linearForm_sub_smul (y : Fin h → ℂ_[p]) (w : ℂ_[p]) (hy : Nᵀ *ᵥ y = w • y) :
    OrderAtLeast₂ 2 (LogarithmicVectorField p N (∑ k, y k • X k) - w • ∑ k, y k • (X k : padicComplexPowerSeries p h)) := by
  have h1 : OrderAtLeast₂ 2 (∑ k, y k • (X k : padicComplexPowerSeries p h) - ∑ k, y k • logOneAddX₂ p k) := fun e he => by
    rw [← Finset.sum_sub_distrib, map_sum]
    exact Finset.sum_eq_zero fun k _ => by rw [← smul_sub, map_smul, orderAtLeast_two_X_sub_log k e he, smul_zero]
  have h2 : LogarithmicVectorField p N (∑ k, y k • logOneAddX₂ p k) = w • ∑ k, y k • logOneAddX₂ p k := by
    simp only [smul_eq_C_mul, GaussPointLeaf.discEuler_sum, eulerDerivation_C_mul, eulerDerivation_log, Sen.matrixLogSeries₂, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : ∑ k, y k * N k j = w * y j := by
      simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hy j
    simp only [← mul_assoc, ← map_mul]
    rw [← Finset.sum_mul, ← map_sum, this]
  have h3 := (O_iff (j := 2)).mpr ((mvSeriesVanishesToOrder_iff_le_order 1 _).mp (jet_Z_eulerDerivation (N := N) 1 _ ((mvSeriesVanishesToOrder_iff_le_order 1 _).mpr (O_iff.mp h1))))
  rw [eulerDerivation_sub, h2] at h3
  intro e he
  have h4 := h3 e he
  have h5 := h1 e he
  rw [map_sub, sub_eq_zero] at h4 h5 ⊢
  rw [h4, map_smul, map_smul, h5]

theorem X_mem_span_positive_weight_series (hL : Lat p act N) (hw : ∀ (w : ℤ) (c : Fin h → ℂ_[p]), WtF p act w c → c ≠ 0 → 1 ≤ w) (l : Fin h) :
    (X l : padicComplexPowerSeries p h) ∈
      Submodule.span ℂ_[p] {f | OrderAtLeast₂ 1 f ∧ ∃ w : ℤ, 1 ≤ w ∧ OrderAtLeast₂ 2 (LogarithmicVectorField p N f - (w : ℂ_[p]) • f)} := by
  classical
  obtain ⟨c, w, hc, hcw⟩ := hL.2.2.2.1
  have hsp := hc.span_eq_top_of_card_eq_finrank' (by simp)
  obtain ⟨y, -, hy, hz⟩ := exists_dual_eigenvector_basis c (fun k => (w k : ℂ_[p])) Nᵀ
    (fun g hg => funext (Fintype.linearIndependent_iff.mp hc g hg))
    (fun z hz => funext fun r => by
      obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).mp
        (hsp ▸ Submodule.mem_top : Pi.single r 1 ∈ Submodule.span ℂ_[p] (Set.range c))
      have := congrArg (· ⬝ᵥ z) hg
      simpa [sum_dotProduct, smul_dotProduct, hz] using this.symm)
    (fun i z => by
      rw [dotProduct_mulVec, vecMul_transpose, hL.2.2.2.2 _ _ (hcw i), smul_dotProduct, smul_eq_mul])
  have e : (X l : padicComplexPowerSeries p h) = ∑ j, (c j ⬝ᵥ Pi.single l 1) • ∑ k, y j k • (X k : padicComplexPowerSeries p h) := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have : ∀ k, ∑ j, (c j ⬝ᵥ Pi.single l 1) * y j k = (Pi.single l 1 : Fin h → ℂ_[p]) k := fun k => by
      conv_rhs => rw [hz (Pi.single l 1)]
      simp [Finset.sum_apply]
    simp only [← Finset.sum_smul, this]
    simp [Pi.single_apply]
  rw [e]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨orderAtLeast_one_iff.mpr (by simp), w j, hw _ _ (hcw j) (hc.ne_zero j), orderAtLeast_two_derivation_linearForm_sub_smul _ _ (hy j)⟩)

end
end AbsoluteGrothendieck.WeightTowerSplitting.R1
