import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CharacterTranslation.Coefficients

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.Tr
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.ComponentTranslation AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf Finset
noncomputable section
variable {p : ℕ} [Fact p.Prime] {g m : ℕ} {G : GaussField₂ p g} (B : LatticeWithFormBasis G m)

def coefficientThetaIndices (k0 : Fin g) : Set (Fin g) := {k | k = k0 ∨ B.c k = 0}

def tr_rho (R : Fin (m + 1) → ℝ) : Fin g ⊕ Fin m → ℝ := Sum.elim (fun _ => R 0) fun i => R i.succ

theorem tr_rho_prod (R : Fin (m + 1) → ℝ) (I : Fin (m + 1) →₀ ℕ) {J : Fin g → ℕ}
    (hJ : J ∈ piAntidiag univ (I 0)) :
    ∏ j, tr_rho R j ^ (Sum.elim J fun i => I i.succ) j = ∏ i, R i ^ I i := by
  rw [Fintype.prod_sum_type, Fin.prod_univ_succ]
  simp only [tr_rho, Sum.elim_inl, Sum.elim_inr]
  rw [prod_pow_eq_pow_sum, (mem_piAntidiag.1 hJ).1]

theorem separatedCoordinates_mem_range (a : Fin B.h → ℤ_[p]) (j : Fin g ⊕ Fin m) : ∃ x, separatedCoordinates B a j = G.io x := by
  cases j <;> exact ⟨_, rfl⟩

theorem expSumCoeff_eq_zero {ι : Type} (S : Finset ι) (z : ι → G.CC) (u : ι → Fin B.h → ℤ_[p])
    (M : Fin g ⊕ Fin m → ℕ) (h : ∃ k, B.c k = 0 ∧ M (Sum.inl k) ≠ 0) :
    expSumCoeff S z (fun i => separatedCoordinates B (u i)) M = 0 := by
  obtain ⟨k, hk, hM⟩ := h
  refine sum_eq_zero fun i _ => ?_
  rw [prod_eq_zero (mem_univ (Sum.inl k)), mul_zero]
  simp [separatedCoordinates, hk, form, powDivFactorial, zero_pow hM]

theorem expSumCoeff_mem (k0 : Fin g) {ι : Type} (S : Finset ι) (z : ι → G.CC) (u : ι → Fin B.h → ℤ_[p])
    (hz : ∀ i ∈ S, z i ∈ tr_C1 G (coefficientThetaIndices B k0)) (M : Fin g ⊕ Fin m → ℕ) :
    expSumCoeff S z (fun i => separatedCoordinates B (u i)) M ∈ tr_C1 G (coefficientThetaIndices B k0) := by
  refine sum_mem fun i hi => mul_mem (hz i hi) (prod_mem fun j _ => ?_)
  obtain ⟨x, hx⟩ := separatedCoordinates_mem_range B (u i) j
  show powDivFactorial (separatedCoordinates B (u i) j) _ ∈ _
  rw [hx]
  have : powDivFactorial (G.io x) (M j) = G.io (x ^ M j / ((M j).factorial : ℂ_[p])) := by
    simp [powDivFactorial, map_div₀]
  rw [this]
  exact Subring.subset_closure (Or.inl ⟨_, rfl⟩)

theorem tr_up (R : Fin (m + 1) → ℝ) (hR : ∀ i, 0 < R i) {ι : Type} (S : Finset ι) (z : ι → G.CC)
    (u : ι → Fin B.h → ℤ_[p]) {K : ℝ}
    (hz : ∀ M, ‖expSumCoeff S z (fun i => separatedCoordinates B (u i)) M‖ * ∏ j, tr_rho R j ^ M j ≤ K)
    (I : Fin (m + 1) →₀ ℕ) :
    ‖MvPowerSeries.coeff I (∑ i ∈ S, MvPowerSeries.C (z i) * br B.β (u i))‖ * ∏ i, R i ^ I i ≤ K := by
  have hP : 0 < ∏ i, R i ^ I i := prod_pos fun i _ => pow_pos (hR i) _
  have hK : 0 ≤ K := (mul_nonneg (norm_nonneg _) (by simp)).trans (hz 0)
  rw [tr_coeff, ← le_div_iff₀ hP]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (div_nonneg hK hP.le) fun J hJ => ?_
  rw [norm_mul, norm_prod]
  simp only [norm_pow, tr_norm_θ, one_pow, prod_const_one, one_mul]
  rw [le_div_iff₀ hP, ← tr_rho_prod R I hJ]
  exact hz _

theorem tr_down (k0 : Fin g) (R : Fin (m + 1) → ℝ) (hR : ∀ i, 0 < R i) {ι : Type} (S : Finset ι) (z : ι → G.CC)
    (u : ι → Fin B.h → ℤ_[p]) (hzC : ∀ i ∈ S, z i ∈ tr_C1 G (coefficientThetaIndices B k0)) {K : ℝ}
    (hF : ∀ I : Fin (m + 1) →₀ ℕ,
      ‖MvPowerSeries.coeff I (∑ i ∈ S, MvPowerSeries.C (z i) * br B.β (u i))‖ * ∏ i, R i ^ I i ≤ K)
    (M : Fin g ⊕ Fin m → ℕ) :
    ‖expSumCoeff S z (fun i => separatedCoordinates B (u i)) M‖ * ∏ j, tr_rho R j ^ M j ≤ K := by
  classical
  have hK : 0 ≤ K := (mul_nonneg (norm_nonneg _) (by simp)).trans (hF 0)
  by_cases hbad : ∃ k, B.c k = 0 ∧ M (Sum.inl k) ≠ 0
  · rw [expSumCoeff_eq_zero B S z u M hbad, norm_zero, zero_mul]; exact hK
  push Not at hbad
  set J : Fin g → ℕ := fun k => M (Sum.inl k)
  set I' : Fin m → ℕ := fun i => M (Sum.inr i)
  have hM : M = Sum.elim J I' := by funext j; cases j <;> rfl
  set n := ∑ k, J k
  set I : Fin (m + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm (Fin.cons n I' : Fin (m + 1) → ℕ)
  have hI0 : I 0 = n := rfl
  have hIs : (fun i : Fin m => I i.succ) = I' := rfl
  have hJ : J ∈ piAntidiag univ (I 0) := mem_piAntidiag.2 ⟨rfl, by simp⟩
  set 𝒥 := (piAntidiag univ n).filter fun J' => ∀ k, B.c k = 0 → J' k = 0
  have hc := tr_coeff B S z u I
  rw [hI0, hIs, ← sum_filter_of_ne (s := piAntidiag univ n)
    (p := fun J' : Fin g → ℕ => ∀ k, B.c k = 0 → J' k = 0)] at hc
  swap
  · intro J' _ hne k hk
    by_contra h0
    exact hne (by rw [expSumCoeff_eq_zero B S z u _ ⟨k, hk, h0⟩, mul_zero])
  have hinj : ∀ J1 ∈ 𝒥, ∀ J2 ∈ 𝒥, (∀ k ∉ coefficientThetaIndices B k0, J1 k = J2 k) → J1 = J2 := by
    intro J1 h1 J2 h2 hk
    rw [mem_filter, mem_piAntidiag] at h1 h2
    have hoff : ∀ k, k ≠ k0 → J1 k = J2 k := fun k hk0 => by
      by_cases hc0 : B.c k = 0
      · rw [h1.2 k hc0, h2.2 k hc0]
      · exact hk k (by simp [coefficientThetaIndices, hk0, hc0])
    funext k
    by_cases hk0 : k = k0
    · subst hk0
      have e1 := add_sum_erase univ J1 (mem_univ k)
      have e2 := add_sum_erase univ J2 (mem_univ k)
      have e3 : ∑ x ∈ univ.erase k, J1 x = ∑ x ∈ univ.erase k, J2 x :=
        sum_congr rfl fun x hx => hoff x (ne_of_mem_erase hx)
      rw [h1.1.1] at e1; rw [h2.1.1] at e2
      omega
    · exact hoff k hk0
  have hJ𝒥 : J ∈ 𝒥 := mem_filter.2 ⟨hJ, hbad⟩
  have hg := tr_gen G (coefficientThetaIndices B k0) 𝒥 hinj
    (fun J' => expSumCoeff S z (fun i => separatedCoordinates B (u i)) (Sum.elim J' I'))
    (fun J' _ => expSumCoeff_mem B k0 S z u hzC _) hJ𝒥
  rw [← hc] at hg
  have hp := tr_rho_prod R I hJ
  rw [hIs] at hp
  rw [hM, hp]
  exact (mul_le_mul_of_nonneg_right hg (prod_nonneg fun i _ => pow_nonneg (hR i).le _)).trans (hF I)

theorem tr_core (k0 : Fin g) (R : Fin (m + 1) → ℝ) (hR : ∀ i, 0 < R i) {ι : Type} (S : Finset ι) (z : ι → G.CC)
    (u : ι → Fin B.h → ℤ_[p]) (hzC : ∀ i ∈ S, z i ∈ tr_C1 G (coefficientThetaIndices B k0))
    (hsm : ∀ i ∈ S, ∀ j, ‖separatedCoordinates B (u i) j‖ * tr_rho R j < expConvergenceRadius p) {D : Fin g ⊕ Fin m → G.CC}
    (hD : ∀ j, ‖D j‖ ≤ tr_rho R j) {K : ℝ}
    (hF : ∀ I : Fin (m + 1) →₀ ℕ,
      ‖MvPowerSeries.coeff I (∑ i ∈ S, MvPowerSeries.C (z i) * br B.β (u i))‖ * ∏ i, R i ^ I i ≤ K)
    (I : Fin (m + 1) →₀ ℕ) :
    ‖MvPowerSeries.coeff I (∑ i ∈ S, MvPowerSeries.C
      (z i * ∏ j, AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.normedFieldExpSeries (separatedCoordinates B (u i) j * D j)) * br B.β (u i))‖ * ∏ i, R i ^ I i ≤ K := by
  classical
  have hρ : ∀ j : Fin g ⊕ Fin m, 0 < tr_rho R j := fun j => by cases j <;> exact hR _
  refine tr_up B R hR S _ u (fun M => ?_) I
  have h1 := expSumGaussNorm_translate_le G.norm_p hρ (a := z) (lam := fun i => separatedCoordinates B (u i)) hsm hD univ
  have h2 : expSumGaussNorm (tr_rho R) S z (fun i => separatedCoordinates B (u i)) ≤ K :=
    ciSup_le (tr_down B k0 R hR S z u hzC hF)
  exact (le_ciSup (expSumGaussNorm_bdd G.norm_p hρ (lam := fun i => separatedCoordinates B (u i)) hsm) M).trans (h1.trans h2)

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.Tr
