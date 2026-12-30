import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.SenExponential.ProductDerivative
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.SenExponential.TranslationProduct

namespace AbsoluteGrothendieck.DepthThreeToAllJets.SenExponential
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅ AbsoluteGrothendieck.SenOperatorDepthTwo.Top Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {I : Type} [Fintype I] [DecidableEq I]

theorem isSenDerivMatrix_translationTensorRep_atEveryPrime (hp : 2 ≤ p) {H H2 : Subgroup (padicInertiaSubgroup p)} (hH2 : IsOpen (H2 : Set (padicInertiaSubgroup p))) (hle : H2 ≤ H)
    {U : padicInertiaSubgroup p → Matrix I I ℤ_[p]} {Θ : I → I → ℂ_[p]} (hΘ : isSenDerivMatrix p H (repMatrixComplexPadic p U) Θ)
    {l : padicInertiaSubgroup p → ℤ_[p]} (hl : ∀ σ ∈ H2, padicIntToComplexPadic p (l σ) = padicLogLimit p (cyclotomicCharCp p σ)) (L : ℕ) :
    isSenDerivMatrix p H2 (repMatrixComplexPadic p (translationTensorRep p U l L)) (senMatrixSubPolyDerivative p Θ L) := by
  have h0 : ∀ ε : ℂ_[p], ε * padicLogLimit p 1 = 0 := fun ε => by rw [padicLogLimit_one_atEveryPrime hp, mul_zero]
  refine isSenDerivMatrix_of_span_hasSenDerivAt p (fun v w hd => ?_) fun v => ?_
  · funext q
    have h1 := hasSenDerivAt_sum_mul p (H' := H) (W := repMatrixComplexPadic p U) hH2 hle (A := Fin L) (v := fun _ => v) (w := fun _ => w)
      (fun _ => hd) (y := fun j => v (j, q.2)) (fun _ b x => polyTranslationMatrix (1 * padicLogLimit p x) q.2 b)
      (fun _ b => 1 * polyDerivativeMatrix p q.2 b) (fun i b => (i, b)) (fun _ b => hasDerivAt_polyTranslationMatrix_padicLogLimit_atEveryPrime p hp 1 _ _)
      (fun i => by rw [h0]; exact (sum_polyTranslationMatrix_zero_mul p q.2 fun b => v (i, b)).symm)
      (fun σ hσ i => by rw [one_mul, ← hl σ hσ]; exact semilinearMatrixAction_eq_sum_translationTensorRep p U l L σ v i q.2)
    have h2 := congrFun (hΘ.1 _ _ (tendsto_zero_cofinite_of_finite_index p _) h1) q.1
    rw [infiniteMatrixMulVec_senMatrixSubPolyDerivative, ← h2, Finset.sum_add_distrib, h0, sum_polyTranslationMatrix_zero_mul p q.2 fun b => w (q.1, b)]
    simp
  · have e : v = ∑ a : Fin L, fun q : I × Fin L => if q.2 = a then v (q.1, a) else 0 := by
      funext q; simp [Finset.sum_apply]
    rw [e]
    refine Submodule.sum_mem _ fun a _ => ?_
    refine Submodule.span_induction (p := fun u _ => (fun q : I × Fin L => if q.2 = a then u q.1 else 0) ∈
      Submodule.span ℂ_[p] {x | ∃ w, hasSenDerivAt p H2 (repMatrixComplexPadic p (translationTensorRep p U l L)) x w}) ?_ ?_ ?_ ?_
      (mem_span_hasSenDerivAt_of_isSenDerivMatrix p hΘ fun j => v (j, a))
    · rintro u ⟨w, hw⟩
      have hd : ∀ b : Fin L, hasSenDerivAt p H (repMatrixComplexPadic p U) (fun j => if b = a then u j else 0)
          fun j => if b = a then w j else 0 := fun b => by
        by_cases hb : b = a
        · simpa only [if_pos hb] using hw
        · simp only [if_neg hb]
          exact fix_diff p hH2 hle fun σ _ => by funext i; simp [semilinearMatrixAction, baseGaloisGroup_smul_zero₂ p]
      exact Submodule.subset_span ⟨_, hasSenDerivAt_sum_mul p hH2 le_rfl hd (fun q b x => polyTranslationMatrix (-1 * padicLogLimit p x) q.2 b)
        (fun q b => -1 * polyDerivativeMatrix p q.2 b) (fun q _ => q.1) (fun _ b => hasDerivAt_polyTranslationMatrix_padicLogLimit_atEveryPrime p hp (-1) _ _)
        (fun q => by rw [h0]; exact (sum_polyTranslationMatrix_zero_mul p q.2 fun b => if b = a then u q.1 else 0).symm)
        (fun σ hσ q => by rw [neg_one_mul, ← hl σ hσ]; exact semilinearMatrixAction_translationTensorRep p U l L σ _ q)⟩
    · convert Submodule.zero_mem _ using 1
      funext q; simp
    · intro x y _ _ hx hy
      convert Submodule.add_mem _ hx hy using 1
      funext q; by_cases hq : q.2 = a <;> simp [hq]
    · intro c x _ hx
      convert Submodule.smul_mem _ c hx using 1
      funext q; by_cases hq : q.2 = a <;> simp [hq]

end

end AbsoluteGrothendieck.DepthThreeToAllJets.SenExponential
