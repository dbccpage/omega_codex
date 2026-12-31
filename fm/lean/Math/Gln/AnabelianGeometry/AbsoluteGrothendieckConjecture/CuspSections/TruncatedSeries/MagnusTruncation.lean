import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.TruncatedSeries.Multiplication
namespace AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.TruncatedMagnusSeries
noncomputable section

section ring
variable {K : Type} [CommRing K] {R n : ℕ}

theorem truncMul_apply_eq_zero_of_length_lt (t x : W0 R n → K) (ht : t emptyWord = 0) (k : ℕ)
    (hx : ∀ w : W0 R n, w.1.length < k → x w = 0) (w : W0 R n) (hw : w.1.length < k + 1) :
    truncMul t x w = 0 := by
  rw [truncMul_apply]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · have : (⟨w.1.take 0, (List.length_take_le' 0 w.1).trans w.2⟩ : W0 R n) = emptyWord := by
      apply Subtype.ext; simp
    rw [this, ht, zero_mul]
  · rw [hx _ (by simp only [List.length_drop]; omega), mul_zero]

theorem iterate_truncMul_apply_eq_zero_of_length_lt (t : W0 R n → K) (ht : t emptyWord = 0) (k : ℕ) (w : W0 R n) (hw : w.1.length < k) :
    (truncMul t)^[k] truncOne w = 0 := by
  induction k generalizing w with
  | zero => omega
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact truncMul_apply_eq_zero_of_length_lt t _ ht k ih w hw

theorem truncMul_sum {ι : Type} (s : Finset ι) (x : W0 R n → K) (f : ι → W0 R n → K) :
    truncMul x (∑ i ∈ s, f i) = ∑ i ∈ s, truncMul x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [truncMul_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, truncMul_add, ih]

theorem sum_truncMul {ι : Type} (s : Finset ι) (x : W0 R n → K) (f : ι → W0 R n → K) :
    truncMul (∑ i ∈ s, f i) x = ∑ i ∈ s, truncMul (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_truncMul]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_truncMul, ih]

theorem exists_truncMul_right_inverse (u : W0 R n → K) (hu : u emptyWord = 1) :
    ∃ u' : W0 R n → K, u' emptyWord = 1 ∧ truncMul u u' = truncOne := by
  set t : W0 R n → K := truncOne - u with ht
  have ht0 : t emptyWord = 0 := by simp [ht, truncOne, hu]
  have hut : u = truncOne - t := by rw [ht]; abel
  have h1 : truncMul u (∑ k ∈ Finset.range (n + 1), (truncMul t)^[k] truncOne) = truncOne := by
    rw [hut, sub_truncMul, truncOne_truncMul, truncMul_sum]
    have : ∀ k, truncMul t ((truncMul t)^[k] truncOne) = (truncMul t)^[k + 1] truncOne := fun k => by
      rw [Function.iterate_succ_apply']
    simp only [this]
    rw [← Finset.sum_sub_distrib, Finset.sum_range_sub']
    have h0 : (truncMul t)^[n + 1] truncOne = 0 := by
      funext w
      exact iterate_truncMul_apply_eq_zero_of_length_lt t ht0 _ w (by have := w.2; omega)
    rw [h0]; simp
  refine ⟨_, ?_, h1⟩
  have := congrFun h1 emptyWord
  rw [truncMul_emptyWord, hu, one_mul] at this
  rw [this]; simp [truncOne]

theorem exists_truncMul_inverse (u : W0 R n → K) (hu : u emptyWord = 1) :
    ∃ u' : W0 R n → K, u' emptyWord = 1 ∧ truncMul u u' = truncOne ∧ truncMul u' u = truncOne := by
  obtain ⟨u', h1, h2⟩ := exists_truncMul_right_inverse u hu
  obtain ⟨u'', _, h4⟩ := exists_truncMul_right_inverse u' h1
  refine ⟨u', h1, h2, ?_⟩
  have : u = u'' := by
    rw [← truncMul_truncOne u, ← h4, ← truncMul_assoc, h2, truncOne_truncMul]
  rw [this]; exact h4

theorem seriesLinearPart_truncMul {R : ℕ} (x y : W0 R 2 → K) :
    seriesLinearPart (truncMul x y) = x emptyWord • seriesLinearPart y + y emptyWord • seriesLinearPart x := by
  funext i
  simp only [seriesLinearPart, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [truncMul_apply_one_letter]; ring
theorem truncateLengthTwo_truncMul {R : ℕ} (x y : W0 R 3 → K) : truncateLengthTwo (truncMul x y) = truncMul (truncateLengthTwo x) (truncateLengthTwo y) := by
  funext w
  simp only [truncateLengthTwo, truncMul_apply]
end ring

variable (p : ℕ) [Fact p.Prime]

theorem app_eq {I : Type} [Fintype I] (Θ : I → I → ℂ_[p]) (u : I → ℂ_[p]) (i : I) :
    infiniteMatrixMulVec p Θ u i = ∑ j, Θ i j * u j := by
  simp only [infiniteMatrixMulVec, tsum_fintype]
theorem app_add {I : Type} [Fintype I] (Θ : I → I → ℂ_[p]) (u v : I → ℂ_[p]) :
    infiniteMatrixMulVec p Θ (u + v) = infiniteMatrixMulVec p Θ u + infiniteMatrixMulVec p Θ v := by
  funext i
  simp only [app_eq, Pi.add_apply, mul_add, Finset.sum_add_distrib]
theorem app_smul {I : Type} [Fintype I] (Θ : I → I → ℂ_[p]) (a : ℂ_[p]) (u : I → ℂ_[p]) :
    infiniteMatrixMulVec p Θ (a • u) = a • infiniteMatrixMulVec p Θ u := by
  funext i
  simp only [app_eq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring
theorem app_zero {I : Type} [Fintype I] (Θ : I → I → ℂ_[p]) :
    infiniteMatrixMulVec p Θ 0 = 0 := by
  funext i
  simp [app_eq]
theorem app_sub {I : Type} [Fintype I] (Θ : I → I → ℂ_[p]) (u v : I → ℂ_[p]) :
    infiniteMatrixMulVec p Θ (u - v) = infiniteMatrixMulVec p Θ u - infiniteMatrixMulVec p Θ v := by
  funext i
  simp only [app_eq, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
theorem app_neg {I : Type} [Fintype I] (Θ : I → I → ℂ_[p]) (u : I → ℂ_[p]) :
    infiniteMatrixMulVec p Θ (-u) = -infiniteMatrixMulVec p Θ u := by
  funext i
  simp [app_eq]
theorem app_sum {I ι : Type} [Fintype I] (Θ : I → I → ℂ_[p]) (s : Finset ι) (f : ι → I → ℂ_[p]) :
    infiniteMatrixMulVec p Θ (∑ l ∈ s, f l) = ∑ l ∈ s, infiniteMatrixMulVec p Θ (f l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [app_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, app_add, ih]

variable {V : Type} [Group V] [TopologicalSpace V] {R : ℕ} {b : Fin R → (⊤ : Subgroup V)}
  {μ : V → List (Fin R) → ℤ_[p]}

theorem magnusTruncation_mul (hμ : IsMagnusSeries₂ p b μ) (n : ℕ) (u v : V) :
    mu0 p μ n (u * v) = truncMul (mu0 p μ n u) (mu0 p μ n v) := by
  funext w
  rw [truncMul_apply]
  simp only [mu0, hμ.2.2.1 u v, wordSeriesMul, map_sum, map_mul]
theorem magnusTruncation_emptyWord (hμ : IsMagnusSeries₂ p b μ) (n : ℕ) (v : V) : mu0 p μ n v emptyWord = 1 := by
  simp only [mu0, hμ.2.1 v, map_one]
theorem magnusTruncation_one (hμ : IsMagnusSeries₂ p b μ) (n : ℕ) : mu0 p μ n 1 = truncOne := by
  obtain ⟨u', _, h2, _⟩ := exists_truncMul_inverse (mu0 p μ n (1 : V)) (magnusTruncation_emptyWord p hμ n 1)
  have h := magnusTruncation_mul p hμ n 1 1
  rw [one_mul] at h
  rw [← truncMul_truncOne (mu0 p μ n (1 : V)), ← h2, ← truncMul_assoc, ← h]

end
end AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra
