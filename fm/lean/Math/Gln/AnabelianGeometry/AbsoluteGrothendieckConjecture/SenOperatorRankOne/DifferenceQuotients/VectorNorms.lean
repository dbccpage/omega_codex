import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.DifferenceQuotients.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.ClosedDiscs.ActionContinuity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LogSubstitutionIsometryKey.BinomialBasis

namespace AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Two MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {R : ℕ}

theorem vectorGaussNorm_nonneg (r : ℝ) (v : cpSeriesVector p R) : 0 ≤ vectorGaussNorm r v :=
  Real.iSup_nonneg fun i => discGaussNorm_nonneg r (v i)

theorem polyradiusGaussNorm_le_vectorGaussNorm (r : ℝ) (v : cpSeriesVector p R) (i : Fin R) :
    polyradiusGaussNorm (fun _ : Fin 1 => r) (v i) ≤ vectorGaussNorm r v :=
  le_ciSup (f := fun i => polyradiusGaussNorm (fun _ : Fin 1 => r) (v i)) (Set.finite_range _).bddAbove i

theorem vectorGaussNorm_le_of_forall_le (r C : ℝ) (hC : 0 ≤ C) (v : cpSeriesVector p R)
    (h : ∀ i, polyradiusGaussNorm (fun _ : Fin 1 => r) (v i) ≤ C) : vectorGaussNorm r v ≤ C :=
  Real.iSup_le h hC

theorem vectorGaussNorm_add_le_max (r : ℝ) (hr : 0 ≤ r) (v w : cpSeriesVector p R)
    (hv : ∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] 1 r) (hw : ∀ i, w i ∈ tateAlgebraEqualRadius ℂ_[p] 1 r) :
    vectorGaussNorm r (v + w) ≤ max (vectorGaussNorm r v) (vectorGaussNorm r w) := by
  refine vectorGaussNorm_le_of_forall_le r _ ((vectorGaussNorm_nonneg r v).trans (le_max_left _ _)) _ fun i => ?_
  refine (discGaussNorm_add_le_max r hr (v i) (w i) (hv i) (hw i)).trans ?_
  exact max_le_max (polyradiusGaussNorm_le_vectorGaussNorm r v i) (polyradiusGaussNorm_le_vectorGaussNorm r w i)

theorem vectorGaussNorm_smul (r : ℝ) (c : ℂ_[p]) (v : cpSeriesVector p R) :
    vectorGaussNorm r (c • v) = ‖c‖ * vectorGaussNorm r v := by
  unfold vectorGaussNorm
  rw [Real.mul_iSup_of_nonneg (norm_nonneg c)]
  refine iSup_congr fun i => ?_
  exact AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.oneVarGaussNorm_smul r c (v i)

theorem vectorGaussNorm_neg (r : ℝ) (v : cpSeriesVector p R) : vectorGaussNorm r (-v) = vectorGaussNorm r v := by
  have := vectorGaussNorm_smul r (-1) v
  rwa [neg_one_smul, norm_neg, norm_one, one_mul] at this

theorem vectorGaussNorm_zero (r : ℝ) : vectorGaussNorm r (0 : cpSeriesVector p R) = 0 := by
  have := vectorGaussNorm_smul (p := p) (R := R) r 0 0
  rwa [zero_smul, norm_zero, zero_mul] at this

theorem hasOperatorNormLe_mono {r ε ε' : ℝ} {φ : Module.End ℂ_[p] (cpSeriesVector p R)}
    (h : hasOperatorNormLe p r ε φ) (hle : ε ≤ ε') : hasOperatorNormLe p r ε' φ := fun v hv =>
  ⟨(h v hv).1, (h v hv).2.trans (mul_le_mul_of_nonneg_right hle (vectorGaussNorm_nonneg r v))⟩

theorem hasOperatorNormLe_one (r : ℝ) : hasOperatorNormLe p (R := R) r 1 1 := fun v hv =>
  ⟨hv, by rw [one_mul]; exact le_rfl⟩

theorem hasOperatorNormLe_zero (r ε : ℝ) (hε : 0 ≤ ε) : hasOperatorNormLe p (R := R) r ε 0 := fun v _ =>
  ⟨fun i => Subring.zero_mem _, by
    rw [LinearMap.zero_apply, vectorGaussNorm_zero]; exact mul_nonneg hε (vectorGaussNorm_nonneg r v)⟩

theorem hasOperatorNormLe_add {r ε ε' : ℝ} (hr : 0 ≤ r) {φ ψ : Module.End ℂ_[p] (cpSeriesVector p R)}
    (h : hasOperatorNormLe p r ε φ) (h' : hasOperatorNormLe p r ε' ψ) : hasOperatorNormLe p r (max ε ε') (φ + ψ) :=
  fun v hv => by
    obtain ⟨h1, h2⟩ := h v hv
    obtain ⟨h1', h2'⟩ := h' v hv
    refine ⟨fun i => Subring.add_mem _ (h1 i) (h1' i), ?_⟩
    rw [LinearMap.add_apply]
    refine (vectorGaussNorm_add_le_max r hr _ _ h1 h1').trans ?_
    rw [max_mul_of_nonneg _ _ (vectorGaussNorm_nonneg r v)]
    exact max_le_max h2 h2'

theorem hasOperatorNormLe_smul {r ε : ℝ} (c : ℂ_[p]) {φ : Module.End ℂ_[p] (cpSeriesVector p R)}
    (h : hasOperatorNormLe p r ε φ) : hasOperatorNormLe p r (‖c‖ * ε) (c • φ) := fun v hv => by
  obtain ⟨h1, h2⟩ := h v hv
  refine ⟨fun i => ?_, ?_⟩
  · show c • φ v i ∈ _
    exact AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.smul_tate c (h1 i)
  · rw [LinearMap.smul_apply, vectorGaussNorm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (norm_nonneg c)

theorem hasOperatorNormLe_neg {r ε : ℝ} {φ : Module.End ℂ_[p] (cpSeriesVector p R)}
    (h : hasOperatorNormLe p r ε φ) : hasOperatorNormLe p r ε (-φ) := by
  have := hasOperatorNormLe_smul (-1) h
  rwa [neg_one_smul, norm_neg, norm_one, one_mul] at this

theorem hasOperatorNormLe_sub {r ε ε' : ℝ} (hr : 0 ≤ r) {φ ψ : Module.End ℂ_[p] (cpSeriesVector p R)}
    (h : hasOperatorNormLe p r ε φ) (h' : hasOperatorNormLe p r ε' ψ) : hasOperatorNormLe p r (max ε ε') (φ - ψ) := by
  rw [sub_eq_add_neg]
  exact hasOperatorNormLe_add hr h (hasOperatorNormLe_neg h')

theorem hasOperatorNormLe_mul {r ε ε' : ℝ} (hε : 0 ≤ ε) {φ ψ : Module.End ℂ_[p] (cpSeriesVector p R)}
    (h : hasOperatorNormLe p r ε φ) (h' : hasOperatorNormLe p r ε' ψ) : hasOperatorNormLe p r (ε * ε') (φ * ψ) :=
  fun v hv => by
    obtain ⟨h1', h2'⟩ := h' v hv
    obtain ⟨h1, h2⟩ := h (ψ v) h1'
    refine ⟨h1, ?_⟩
    rw [Module.End.mul_apply, mul_assoc]
    exact h2.trans (mul_le_mul_of_nonneg_left h2' hε)

theorem hasOperatorNormLe_pow {r ε : ℝ} (hε : 0 ≤ ε) {φ : Module.End ℂ_[p] (cpSeriesVector p R)}
    (h : hasOperatorNormLe p r ε φ) : ∀ k : ℕ, hasOperatorNormLe p r (ε ^ k) (φ ^ k)
  | 0 => by rw [pow_zero, pow_zero]; exact hasOperatorNormLe_one r
  | k + 1 => by
      rw [pow_succ, pow_succ]
      exact hasOperatorNormLe_mul (pow_nonneg hε k) (hasOperatorNormLe_pow hε h k) h

theorem hasOperatorNormLe_sum {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 ≤ ε) {ι : Type*} (s : Finset ι)
    (f : ι → Module.End ℂ_[p] (cpSeriesVector p R)) (h : ∀ j ∈ s, hasOperatorNormLe p r ε (f j)) :
    hasOperatorNormLe p r ε (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact hasOperatorNormLe_zero r ε hε
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have := hasOperatorNormLe_add hr (h a (Finset.mem_insert_self a s))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
      rwa [max_self] at this

end

end AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients
