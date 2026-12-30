import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.SenExponential.ProductDerivative
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.WeightVectorSpan.CovectorKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.IdealsAndModules

namespace AbsoluteGrothendieck.DepthThreeToAllJets.SenExponential
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅ AbsoluteGrothendieck.SenOperatorDepthTwo.Top Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {I : Type} [Fintype I] [DecidableEq I]
open AbsoluteGrothendieck.IwasawaAlgebraModules (TT)

theorem sum_polyDerivativeMatrix_mul {L : ℕ} (a : ℕ) (f : Fin L → ℂ_[p]) : ∑ b : Fin L, polyDerivativeMatrix p a b * f b =
    if h : a + 1 < L then ((a + 1 : ℕ) : ℂ_[p]) * f ⟨a + 1, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨a + 1, h⟩ (fun b _ hb => by
      rw [polyDerivativeMatrix, if_neg (fun e => hb (Fin.ext e)), zero_mul]) (by simp)]
    simp [polyDerivativeMatrix]
  · refine Finset.sum_eq_zero fun b _ => ?_
    have := b.2
    rw [polyDerivativeMatrix, if_neg (by omega), zero_mul]

theorem senMatrixSubPolyDerivative_ker_iff (Θ : I → I → ℂ_[p]) (L : ℕ) (y : I × Fin L → ℂ_[p]) : infiniteMatrixMulVec p (senMatrixSubPolyDerivative p Θ L) y = 0 ↔
    ∀ (a : ℕ) (ha : a < L), TT p Θ (fun j => y (j, ⟨a, ha⟩)) =
      if h : a + 1 < L then ((a + 1 : ℕ) : ℂ_[p]) • fun j => y (j, ⟨a + 1, h⟩) else 0 := by
  have key : ∀ (i : I) (a : ℕ) (ha : a < L), infiniteMatrixMulVec p (senMatrixSubPolyDerivative p Θ L) y (i, ⟨a, ha⟩) =
      TT p Θ (fun j => y (j, ⟨a, ha⟩)) i -
        (if h : a + 1 < L then ((a + 1 : ℕ) : ℂ_[p]) • fun j => y (j, ⟨a + 1, h⟩) else 0 : I → ℂ_[p]) i := by
    intro i a ha
    rw [infiniteMatrixMulVec_senMatrixSubPolyDerivative, infiniteMatrixMulVec_eq_matrixFunLinearMap, sum_polyDerivativeMatrix_mul p a fun b => y (i, b)]
    split_ifs <;> rfl
  refine ⟨fun h a ha => funext fun i => sub_eq_zero.1 ?_, fun h => funext fun q => ?_⟩
  · rw [← key, h]; rfl
  · obtain ⟨i, a, ha⟩ := q
    rw [key, h, sub_self]; rfl

theorem mem_span_senExponentialVectors_weight_zero (hp : p ≠ 2) {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    {U : padicInertiaSubgroup p → Matrix I I ℤ_[p]} {Θ : I → I → ℂ_[p]} (hU : isContinuousPadicRep p H U)
    (hΘ : isSenDerivMatrix p H (repMatrixComplexPadic p U) Θ) (L : ℕ) :
    ∃ H' : Subgroup (padicInertiaSubgroup p), IsOpen (H' : Set (padicInertiaSubgroup p)) ∧ H' ≤ H ∧ ∀ x : I → ℂ_[p], (TT p Θ ^ L) x = 0 →
      x ∈ Submodule.span ℂ_[p] {y : I → ℂ_[p] | (TT p Θ ^ L) y = 0 ∧ ∀ σ ∈ H', semilinearMatrixAction p (repMatrixComplexPadic p U) σ y =
        ∑ i ∈ Finset.range L, (padicLogLimit p (cyclotomicCharCp p σ) ^ i / (i.factorial : ℂ_[p])) • (TT p Θ ^ i) y} := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ⟨H, hH, le_rfl, fun x hx => by rw [show x = 0 by simpa using hx]; exact Submodule.zero_mem _⟩
  have hH2 : senKernelLemma p := senKernelLemma_of_parts p (existsFramesAtEveryLevel_holds (p := p)) (derivCommutesWithAction_holds (p := p))
    (logStableImpPowStable_holds (p := p)) (stableSubspaceSpannedByFixed_holds (p := p)) (senKernelLemmaOfFrame_holds (p := p))
  obtain ⟨H2, l, ho, hle, hl, h1, h2⟩ := exists_subgroup_additive_log_cyclotomicChar p hp H hH
  have hd := isSenDerivMatrix_translationTensorRep p hp ho hle hΘ hl L
  obtain ⟨H', ho', hle', hK⟩ := hH2 _ H2 H2 _ _ hp ho le_rfl (isContinuousPadicRep_translationTensorRep p hle hU h1 h2 L) hd
  have hf : ∀ a : ℕ, (a.factorial : ℂ_[p]) ≠ 0 := fun a => Nat.cast_ne_zero.2 a.factorial_ne_zero
  have hs : ∀ a : ℕ, ((a + 1 : ℕ) : ℂ_[p]) ≠ 0 := fun a => Nat.cast_ne_zero.2 a.succ_ne_zero
  have hT : ∀ (a : ℕ) (x : I → ℂ_[p]), TT p Θ ((a.factorial : ℂ_[p])⁻¹ • (TT p Θ ^ a) x) =
      ((a + 1 : ℕ) : ℂ_[p]) • (((a + 1).factorial : ℂ_[p])⁻¹ • (TT p Θ ^ (a + 1)) x) := fun a x => by
    rw [map_smul, pow_succ', Module.End.mul_apply, smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_inv,
      mul_inv_cancel_left₀ (hs a)]
  refine ⟨H', ho', hle'.trans hle, fun x hx => ?_⟩
  obtain ⟨m, Y, t, hY, e⟩ := hK (fun q => ((((q.2 : ℕ).factorial : ℂ_[p]))⁻¹ • (TT p Θ ^ (q.2 : ℕ)) x) q.1)
    ((senMatrixSubPolyDerivative_ker_iff p Θ L _).2 fun a ha => by
      refine (hT a x).trans ?_
      split_ifs with h
      · rfl
      · rw [show a + 1 = L by omega, hx]; simp)
  have ex : x = ∑ c, t c • fun j => Y c (j, ⟨0, hL⟩) := by
    funext j
    simpa [Finset.sum_apply] using congrFun e (j, ⟨0, hL⟩)
  rw [ex]
  refine Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  have hk := (senMatrixSubPolyDerivative_ker_iff p Θ L _).1 (hd.1 _ _ (tendsto_zero_cofinite_of_finite_index p _) (fix_diff p ho' hle' (hY c))).symm
  have ha : ∀ (a : ℕ) (ha : a < L), (fun j => Y c (j, ⟨a, ha⟩)) =
      (a.factorial : ℂ_[p])⁻¹ • (TT p Θ ^ a) fun j => Y c (j, ⟨0, hL⟩) := by
    intro a
    induction a with
    | zero => intro _; simp
    | succ a ih =>
      intro h
      have h3 := hk a (by omega)
      rw [dif_pos h, ih, hT] at h3
      exact (smul_right_injective _ (hs a) h3).symm
  refine ⟨?_, fun σ hσ => ?_⟩
  · obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
    have h3 := hk n (by omega)
    rw [dif_neg (lt_irrefl _), ha, hT, smul_eq_zero, smul_eq_zero] at h3
    exact (h3.resolve_left (hs n)).resolve_left (inv_ne_zero (hf _))
  · funext i
    rw [semilinearMatrixAction_eq_sum_translationTensorRep p U l L σ (Y c) i ⟨0, hL⟩, hY c σ hσ, hl σ (hle' hσ), Finset.sum_apply, Finset.sum_range]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [show Y c (i, b) = _ from congrFun (ha b b.2) i]
    simp [polyTranslationMatrix, div_eq_mul_inv, mul_assoc]

end
end AbsoluteGrothendieck.DepthThreeToAllJets.SenExponential
