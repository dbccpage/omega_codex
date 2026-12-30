import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.CuspEigenvectors.LinearCoefficients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.EigenRelation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.IntegralEigenvectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.LeibnizRule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.RingDerivative
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeExists
namespace AbsoluteGrothendieck.MagnusFoxCusps.CuspTorsionRelations
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator
  AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.SenOperatorDepthTwo.D AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps MvPowerSeries Matrix AbsoluteGrothendieck.FreeProPHodgeTateWeights.D
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def handleIndicator (g m : ℕ) : Fin (g * 2 + m) → ℤ_[p] := Fin.append (fun _ : Fin (g * 2) => 1) fun _ : Fin m => 0

theorem handleIndicator_handle {g m : ℕ} (i : Fin (g * 2)) : handleIndicator p g m (ab m i) = 1 := by
  simp [handleIndicator]

theorem eigenvectorRelation_d_cusp_index {g m : ℕ} (c : Fin m) : handleIndicator p g m (cu g c) = 0 := by
  simp [handleIndicator]

theorem sum_diagonal_mul_padicIntToComplexPadic {n : ℕ} (d : Fin n → ℤ_[p]) (V : Fin n → Fin n → ℂ_[p]) (j i : Fin n) :
    ∑ i', padicIntToComplexPadic p (Matrix.diagonal d j i') * V i' i = padicIntToComplexPadic p (d j) * V j i := by
  rw [Finset.sum_eq_single j]
  · simp [Matrix.diagonal_apply]
  · intro b _ hb
    simp [Matrix.diagonal_apply, Ne.symm hb]
  · simp

theorem sum_mul_diagonal_padicIntToComplexPadic {n : ℕ} (d : Fin n → ℤ_[p]) (V : Fin n → Fin n → ℂ_[p]) (j i : Fin n) :
    ∑ j', V j j' * padicIntToComplexPadic p (Matrix.diagonal d j' i) = V j i * padicIntToComplexPadic p (d i) := by
  rw [Finset.sum_eq_single i]
  · simp [Matrix.diagonal_apply]
  · intro b _ hb
    simp [Matrix.diagonal_apply, hb]
  · simp

theorem evalPadicIntSeries_zero_eq_coeff_zero {h : ℕ} (f : padicIntMvPowerSeries p h) : evalPadicIntSeries p 0 f = (rankOneBaseCp p).ι (coeff 0 f) := by
  show evalCpPowerSeries p 0 (seriesToPadicComplex p f) = _
  rw [ev0_eq]
  rfl

theorem exists_transpose_derivative_eigenvector_relation (hNAT : SenDerivativeProperty p) (hp2 : p ≠ 2) {g m : ℕ} {H : Subgroup (padicInertiaSubgroup p)}
    {a : padicInertiaSubgroup p → Matrix (Fin (g * 2 + m)) (Fin (g * 2 + m)) ℤ_[p]}
    {U : padicInertiaSubgroup p → Matrix (Fin (g * 2 + m)) (Fin (g * 2 + m)) (padicIntMvPowerSeries p (g * 2 + m))}
    (hM : ModN p H a U) (k : ℕ)
    (Th : Fin (g * 2 + m) × (Fin (g * 2 + m) →₀ ℕ) → Fin (g * 2 + m) × (Fin (g * 2 + m) →₀ ℕ) → ℂ_[p])
    (hIsMat : isNullColMatrix Th) (hDer : isSenDerivMatrix p H (rescaledActionMatrix p hp2 a U k) Th) :
    ∃ P' : Matrix (Fin (g * 2 + m)) (Fin (g * 2 + m)) ℂ_[p],
      (∀ i j, senMatrixConstTerm p Th (ab m i) (ab m j) = P' (ab m i) (ab m j)) ∧
      (∀ i c, senMatrixConstTerm p Th (ab m i) (cu g c) = 0) ∧
      (∀ c j, P' (cu g c) (ab m j) = 0) ∧
      ∀ v : Fin (g * 2 + m) → padicIntMvPowerSeries p (g * 2 + m),
        (∀ σ ∈ H, U σ *ᵥ (fun j => galoisSubst p a σ (v j)) = fun i => inertiaCyclotomicCharVal p σ • v i) →
        oneSubSenMatrix p (sharpRootEpsilonSubOne p hp2 k) Th *ᵥ (fun i => seriesToPadicComplex p (v i)) =
          fun i => logDerivation p P' (seriesToPadicComplex p (v i)) := by
  have hp3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  obtain ⟨hMod, hH, -⟩ := hM
  have hMod1 := isSemilinearModuleData_rank_one p hMod
  obtain ⟨-, C, hC⟩ := existsBoundedActionDerivative_holds p hp3 H a _ hMod1
  obtain ⟨Θ, hΘm, -, hΘd⟩ := hC k
  obtain ⟨ha1, hac⟩ := mod_cong p hMod k
  set Hz := torsionPointFixingSubgroup p H a k ha1 hMod.2.1 with hHzdef
  have hHzH : Hz ≤ H := torsionPointFixingSubgroup_le p H a k ha1 hMod.2.1
  have hHzo : IsOpen (Hz : Set (padicInertiaSubgroup p)) := torsionPointFixingSubgroup_open p hMod.1 k ha1 hMod.2.1 hac
  have hHzF : ∀ σ ∈ Hz, isTrivialModPow p a k σ := torsionPointFixingSubgroup_fixes p H a k ha1 hMod.2.1
  have hT0 : isLevelTorsionPoint p k (0 : Fin (g * 2 + m) → ℂ_[p]) := fun _ => by simp
  have hDz := (senMatrix_at_torsion_point p hp3 H Hz a U k 0 Th hMod hT0 hHzo hHzH hHzF hIsMat hDer).1
  rw [senMatrixAt_zero] at hDz
  have hRep : isContinuousPadicRep p Hz (fun σ => (a σ)ᵀ) := by
    refine ⟨fun σ hσ τ hτ => ?_, fun n => ?_⟩
    · show (a (σ * τ))ᵀ = (a σ)ᵀ * (a τ)ᵀ
      rw [hMod.2.1 σ (hHzH hσ) τ (hHzH hτ), Matrix.transpose_mul]
    · refine (hMod.2.2.1 n).mono fun σ h hσ i j => ?_
      have := h (hHzH hσ) j i
      show (p : ℤ_[p]) ^ n ∣ (a σ)ᵀ i j - (1 : Matrix (Fin (g * 2 + m)) (Fin (g * 2 + m)) ℤ_[p]) i j
      rw [Matrix.transpose_apply, Matrix.one_apply]
      rw [Matrix.one_apply] at this
      by_cases hij : i = j
      · subst hij; simpa using this
      · simpa [hij, Ne.symm hij] using this
  obtain ⟨P', hP'⟩ := continuousRep_has_derivative p (Fin (g * 2 + m)) Hz (fun σ => (a σ)ᵀ) hp2 hHzo hRep
  have hW : ∀ σ ∈ Hz, ∀ i j, repMatrixComplexPadic p (fun σ => (a σ)ᵀ) σ i j = (rankOneBaseCp p).ι (a σ j i) :=
    fun _ _ _ _ => rfl
  have hE := ringDerivativeEqLogDerivation_of_leibniz p (senOperator_leibniz p) hp2 H a hMod1 k Θ hΘm hΘd Hz
    (repMatrixComplexPadic p fun σ => (a σ)ᵀ) P' hHzo hHzH hW hP'
  have hInt : ∀ σ ∈ Hz, ∀ j i, ∑ i', padicIntToComplexPadic p (Matrix.diagonal (handleIndicator p g m) j i') *
      fibreMatrix p U 0 σ i' i =
      ∑ j', repMatrixComplexPadic p (fun σ => (a σ)ᵀ) σ j j' * padicIntToComplexPadic p (Matrix.diagonal (handleIndicator p g m) j' i) := by
    intro σ hσ j i
    obtain ⟨h1, h2, h3, -⟩ := hH σ (hHzH hσ)
    rw [sum_diagonal_mul_padicIntToComplexPadic, sum_mul_diagonal_padicIntToComplexPadic]
    simp only [repMatrixComplexPadic, fibreMatrix, evalPadicIntSeries_zero_eq_coeff_zero, Matrix.transpose_apply]
    refine Fin.addCases (fun j' => ?_) (fun c => ?_) j <;>
      refine Fin.addCases (fun i' => ?_) (fun c' => ?_) i
    · rw [show (Fin.castAdd m j' : Fin (g * 2 + m)) = ab m j' from rfl,
        show (Fin.castAdd m i' : Fin (g * 2 + m)) = ab m i' from rfl, handleIndicator_handle, handleIndicator_handle, h2]
      simp
    · rw [show (Fin.castAdd m j' : Fin (g * 2 + m)) = ab m j' from rfl,
        show (Fin.natAdd (g * 2) c' : Fin (g * 2 + m)) = cu g c' from rfl, handleIndicator_handle, eigenvectorRelation_d_cusp_index, h3]
      simp
    · rw [show (Fin.natAdd (g * 2) c : Fin (g * 2 + m)) = cu g c from rfl,
        show (Fin.castAdd m i' : Fin (g * 2 + m)) = ab m i' from rfl, handleIndicator_handle, eigenvectorRelation_d_cusp_index, h1]
      simp
    · rw [show (Fin.natAdd (g * 2) c : Fin (g * 2 + m)) = cu g c from rfl,
        show (Fin.natAdd (g * 2) c' : Fin (g * 2 + m)) = cu g c' from rfl]
      simp [eigenvectorRelation_d_cusp_index]
  have hN := hNAT (Fin (g * 2 + m)) (Fin (g * 2 + m)) Hz Hz Hz (fibreMatrix p U 0)
    (repMatrixComplexPadic p fun σ => (a σ)ᵀ) (senMatrixConstTerm p Th) P' (Matrix.diagonal (handleIndicator p g m)) hHzo le_rfl le_rfl
    hInt hDz hP'
  have hN' : ∀ j i, padicIntToComplexPadic p (handleIndicator p g m j) * senMatrixConstTerm p Th j i =
      P' j i * padicIntToComplexPadic p (handleIndicator p g m i) := fun j i => by
    rw [← sum_diagonal_mul_padicIntToComplexPadic p (handleIndicator p g m) (fun a b => senMatrixConstTerm p Th a b),
      ← sum_mul_diagonal_padicIntToComplexPadic p (handleIndicator p g m) (fun a b => P' a b)]
    exact hN j i
  refine ⟨P', fun i j => ?_, fun i c => ?_, fun c j => ?_, fun v hv => ?_⟩
  · have := hN' (ab m i) (ab m j)
    simp only [handleIndicator_handle, padicIntToComplexPadic, map_one, one_mul, mul_one] at this
    exact this
  · have := hN' (ab m i) (cu g c)
    simp only [handleIndicator_handle, eigenvectorRelation_d_cusp_index, padicIntToComplexPadic, map_one, map_zero, one_mul, mul_zero] at this
    exact this
  · have := hN' (cu g c) (ab m j)
    simp only [handleIndicator_handle, eigenvectorRelation_d_cusp_index, padicIntToComplexPadic, map_one, map_zero, zero_mul, mul_one] at this
    exact this.symm
  · exact one_sub_senMatrix_eigenvector_of_leibniz p hp2 H a U hMod k Th hIsMat hDer P' (fun f u w hf hu hw hfuw => by
      rw [senOperator_leibniz p hp2 H a U hMod k Θ hΘm hΘd Th hIsMat hDer f u w hf hu hw hfuw, hE f hf]) v hv

end
end AbsoluteGrothendieck.MagnusFoxCusps.CuspTorsionRelations
