import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DegreeThreeEquations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeDerivation

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.SenOperatorDepthTwo
  Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

section Blk

variable {H0 : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] [TopologicalSpace V] {g : ℕ}
  {gen : Fin g × Fin 2 → V} {ρ : H0 →* MulAut V} {μ : V → List (Fin (g * 2)) → ℤ_[p]}
  {A : padicInertiaSubgroup p → Matrix (nonemptyWordLe (g * 2) 2) (nonemptyWordLe (g * 2) 2) ℤ_[p]}
  {A3 : padicInertiaSubgroup p → Matrix (nonemptyWordLe (g * 2) 3) (nonemptyWordLe (g * 2) 3) ℤ_[p]}

theorem action_lengthThree_eq_on_letter (hμ : isMagnusSeries p gen μ) (hA : isMagnusCoordAction p ρ μ 2 A)
    (hA3 : isMagnusCoordAction p ρ μ 3 A3) (σ : H0) (w : nonemptyWordLe (g * 2) 2) (b : Fin (g * 2)) :
    A3 σ (wordLengthTwoToThree w) (letterWordLeThree b) = A σ w (wordOfLetter b) := by
  have h3 := hA3.1 σ (surfaceBasisTop gen b : V) (wordLengthTwoToThree w)
  have h2 := hA.1 σ (surfaceBasisTop gen b : V) w
  rw [hμ.2.2.2 b, sum_nonemptyWordLe_three] at h3
  rw [hμ.2.2.2 b, sum_nonemptyWordLe_two] at h2
  simp [wordSeriesOnePlusX, letterWordLeThree, pairWordLeThree, wordThreeLengthThree, wordOfLetter_val, wordOfPair_val] at h3 h2
  exact h3.symm.trans h2

theorem action_lengthThree_eq_on_pair (hμ : isMagnusSeries p gen μ) (hA : isMagnusCoordAction p ρ μ 2 A)
    (hA3 : isMagnusCoordAction p ρ μ 3 A3) (σ : H0) (w : nonemptyWordLe (g * 2) 2) (j k : Fin (g * 2)) :
    A3 σ (wordLengthTwoToThree w) (pairWordLeThree j k) = A σ w (wordOfPair j k) := by
  have z3 : ∀ a b c, A3 σ (wordLengthTwoToThree w) (wordThreeLengthThree a b c) = 0 := fun a b c =>
    hA3.2.1 σ _ _ (by show w.1.length < 3; have := w.2.2; omega)
  have h1 := fun b => action_lengthThree_eq_on_letter hμ hA hA3 σ w b
  have h3 := hA3.1 σ ((surfaceBasisTop gen j : V) * (surfaceBasisTop gen k : V)) (wordLengthTwoToThree w)
  have h2 := hA.1 σ ((surfaceBasisTop gen j : V) * (surfaceBasisTop gen k : V)) w
  rw [hμ.2.2.1, hμ.2.2.2 j, hμ.2.2.2 k, sum_nonemptyWordLe_three] at h3
  rw [hμ.2.2.1, hμ.2.2.2 j, hμ.2.2.2 k, sum_nonemptyWordLe_two] at h2
  simp only [z3, zero_mul, Finset.sum_const_zero, add_zero, h1] at h3
  simp [wordSeriesMul, Finset.sum_range_succ, wordSeriesOnePlusX, letterWordLeThree, pairWordLeThree,
    wordOfLetter_val, wordOfPair_val] at h3 h2
  exact add_left_cancel (h3.symm.trans h2)

end Blk

theorem wordLengthTwoToThree_inj {h : ℕ} (a b : nonemptyWordLe h 2) : wordLengthTwoToThree a = wordLengthTwoToThree b ↔ a = b := by
  simp [wordLengthTwoToThree, Subtype.ext_iff]

theorem vnorm_restrict_lengthTwo_le {h : ℕ} (x : nonemptyWordLe h 3 → ℂ_[p]) :
    vectorSupNorm p (fun w => x (wordLengthTwoToThree w)) ≤ vectorSupNorm p x := by
  rw [vnorm_eq, vnorm_eq]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun w => norm_le_pi_norm x (wordLengthTwoToThree w)

variable (p) in
theorem deriv_lengthThree_block_eq : derivLengthThreeBlockEq p := by
  intro H0 V _ _ _ _ _ _ g gen ρ e μ A Θ hg A3 hA3 Θ3 hΘ3 w w'
  obtain ⟨hp, hyp, hμ, hA, hΘ⟩ := hg
  have hrho : ∀ σ ∈ H0, ∀ v : nonemptyWordLe (g * 2) 3 → ℂ_[p],
      (fun w => semilinearMatrixAction p (repMatrixComplexPadic p A3) σ v (wordLengthTwoToThree w)) =
        semilinearMatrixAction p (repMatrixComplexPadic p A) σ (fun w => v (wordLengthTwoToThree w)) := by
    intro σ hσ v
    funext w
    have e1 : ∀ b, A3 σ (wordLengthTwoToThree w) (letterWordLeThree b) = A σ w (wordOfLetter b) :=
      action_lengthThree_eq_on_letter hμ hA hA3 ⟨σ, hσ⟩ w
    have e2 : ∀ j k, A3 σ (wordLengthTwoToThree w) (pairWordLeThree j k) = A σ w (wordOfPair j k) :=
      action_lengthThree_eq_on_pair hμ hA hA3 ⟨σ, hσ⟩ w
    have z3 : ∀ a b c, A3 σ (wordLengthTwoToThree w) (wordThreeLengthThree a b c) = 0 := fun a b c =>
      hA3.2.1 σ _ _ (by show w.1.length < 3; have := w.2.2; omega)
    simp only [semilinearMatrixAction, tsum_fintype, repMatrixComplexPadic]
    rw [sum_nonemptyWordLe_three, sum_nonemptyWordLe_two]
    simp only [e1, e2, z3, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
    rfl
  have hdiff : ∀ v wv, hasSenDerivAt p H0 (repMatrixComplexPadic p A3) v wv →
      hasSenDerivAt p H0 (repMatrixComplexPadic p A) (fun w => v (wordLengthTwoToThree w)) (fun w => wv (wordLengthTwoToThree w)) := by
    rintro v wv ⟨-, Hv, hvo, hvH, hvf, hvt⟩
    refine ⟨tendsto_cofinite_zero_of_finite p _, Hv, hvo, hvH, fun σ hσ h1 => ?_, ?_⟩
    · rw [← hrho σ (hvH hσ) v, hvf σ hσ h1]
    · refine squeeze_zero' (Eventually.of_forall fun _ => ?_) ?_ hvt
      · exact Real.iSup_nonneg fun _ => norm_nonneg _
      · filter_upwards [self_mem_nhdsWithin] with σ hσ
        rw [← hrho σ (hvH hσ.1) v]
        exact vnorm_restrict_lengthTwo_le (p := p) (fun i => (cyclotomicCharCp p σ - 1)⁻¹ *
          (semilinearMatrixAction p (repMatrixComplexPadic p A3) σ v i - v i) - wv i)
  let L : (nonemptyWordLe (g * 2) 3 → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] :=
    { toFun := fun v => (∑ x, Θ w x * v (wordLengthTwoToThree x)) - ∑ y, Θ3 (wordLengthTwoToThree w) y * v y
      map_add' := fun a b => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun c a => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring }
  have hL0 : ∀ u, (tendstoZeroCofinite p u ∧ ∃ wu, hasSenDerivAt p H0 (repMatrixComplexPadic p A3) u wu) → L u = 0 := by
    rintro u ⟨hu0, wu, hu⟩
    have h3 := hΘ3.1 u wu hu0 hu
    have h2 := hΘ.1 _ _ (tendsto_cofinite_zero_of_finite p _) (hdiff u wu hu)
    have h2w := congrFun h2 w
    have h3w := congrFun h3 (wordLengthTwoToThree w)
    simp only [infiniteMatrixMulVec_eq_sum] at h2w h3w
    show (∑ x, Θ w x * u (wordLengthTwoToThree x)) - ∑ y, Θ3 (wordLengthTwoToThree w) y * u y = 0
    rw [← h2w, ← h3w, sub_self]
  have hv := linearMap_eq_zero_of_dense_span p _ (fun v ε hε => hΘ3.2 v (tendsto_cofinite_zero_of_finite p v) ε hε) L hL0
    (Pi.single (wordLengthTwoToThree w') 1)
  simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, wordLengthTwoToThree_inj, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hv
  exact (sub_eq_zero.1 hv).symm

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top
