import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.HodgeTateJets.EigenvalueEquation

namespace AbsoluteGrothendieck.SenDataFromTilt.J

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt MvPowerSeries Filter Topology
  Matrix

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem equivariantQuotientSenRelation_holds : equivariantQuotientSenRelation p := by
  intro hp3 R N _ _ r C H Hz U T π W Th g k hD0 hHz hadd hsmul hbd hact hTh hsurj hg hHT hPin
  have hd : IsUnit g.det := (Matrix.isUnit_iff_isUnit_det g).1 hg
  set M : Matrix N N ℂ_[p] := g * Matrix.diagonal (fun i => (k i : ℂ_[p])) * g⁻¹ with hM
  set Δ : Matrix N N ℂ_[p] := Th - M with hΔ
  have hkill : ∀ v w, hasSenDerivative₂ p hp3 r H U v w → Δ *ᵥ π v = 0 := by
    intro v w hD
    have hv := hD.1
    have heig := eigenvalue_equation_of_hodgeTate hp3 hD0 hHz hadd hsmul hbd hact hg hHT hD
    have hw : w = fun i => (multFormalGroupFunctions p hp3).sF * (multFormalGroupFunctions p hp3).ds (v i) + (T *ᵥ v) i :=
      hPin.1 v w hD
    have h1 : Th *ᵥ π v = π w := by rw [hw, hTh v hv]
    have h2 : M *ᵥ π v = π w := by
      have e : Matrix.diagonal (fun i => (k i : ℂ_[p])) *ᵥ (g⁻¹ *ᵥ π v) = g⁻¹ *ᵥ π w := by
        funext i
        rw [Matrix.mulVec_diagonal, heig i]
      rw [hM, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hd, Matrix.one_mulVec]
    rw [hΔ, Matrix.sub_mulVec, h1, h2, sub_self]
  have hall : ∀ c : N → ℂ_[p], Δ *ᵥ c = 0 := by
    intro c
    obtain ⟨v0, hv0, rfl⟩ := hsurj c
    funext i
    rw [Pi.zero_apply, ← norm_le_zero_iff]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    set K := ∑ j, ‖Δ i j‖ with hK
    have hK0 : 0 ≤ K := Finset.sum_nonneg fun j _ => norm_nonneg _
    set C' := max C 0 with hC'
    have hC0 : 0 ≤ C' := le_max_right _ _
    set δ := ε / ((K + 1) * (C' + 1)) with hδ
    have hδ0 : 0 < δ := div_pos hε (by positivity)
    obtain ⟨m, a, u, hu, hclose⟩ := hPin.2 v0 hv0 δ hδ0
    choose w hw using hu
    have hum : ∀ l i, u l i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r := fun l => (hw l).1
    have hS : ∀ i, (∑ l, MvPowerSeries.C (a l) * u l i) ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r :=
      fun i => Subring.sum_mem _ fun l _ => Subring.mul_mem _ (MvPowerSeries.isRestricted_C _ _)
        (hum l i)
    have hdiff : ∀ i, v0 i - ∑ l, MvPowerSeries.C (a l) * u l i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r :=
      fun i => sub_mem (hv0 i) (hS i)
    have hπ : π (fun i => v0 i - ∑ l, MvPowerSeries.C (a l) * u l i) =
        π v0 - ∑ l, a l • π (u l) := by
      have e1 : (fun i => v0 i - ∑ l, MvPowerSeries.C (a l) * u l i) =
          v0 - fun i => ∑ l, MvPowerSeries.C (a l) * u l i := rfl
      rw [e1, tateAlgebra_quotientMap_sub π hadd _ _ hv0 hS, tateAlgebra_quotientMap_sum_C_mul π hadd hsmul Finset.univ a u hum]
    have hkey : Δ *ᵥ π v0 = Δ *ᵥ π (fun i => v0 i - ∑ l, MvPowerSeries.C (a l) * u l i) := by
      rw [hπ, Matrix.mulVec_sub, Matrix.mulVec_sum]
      have : ∑ l, Δ *ᵥ (a l • π (u l)) = 0 := by
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [Matrix.mulVec_smul, hkill _ _ (hw l), smul_zero]
      rw [this, sub_zero]
    rw [hkey]
    have hb : ∀ j, ‖π (fun i => v0 i - ∑ l, MvPowerSeries.C (a l) * u l i) j‖ ≤ C' * δ := by
      intro j
      refine (hbd _ hdiff j).trans ?_
      have hvn : 0 ≤ vectorGaussNorm r (fun i => v0 i - ∑ l, MvPowerSeries.C (a l) * u l i) :=
        Real.iSup_nonneg fun _ => MvPowerSeries.gaussNorm_nonneg _ _ _ fun a => norm_nonneg a
      calc C * vectorGaussNorm r (fun i => v0 i - ∑ l, MvPowerSeries.C (a l) * u l i)
          ≤ C' * vectorGaussNorm r (fun i => v0 i - ∑ l, MvPowerSeries.C (a l) * u l i) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hvn
        _ ≤ C' * δ := mul_le_mul_of_nonneg_left hclose.le hC0
    refine (norm_mulVec_le_sum_norm_mul₂ Δ _ _ hb i).trans ?_
    rw [← hK]
    calc K * (C' * δ) ≤ (K + 1) * (C' + 1) * δ := by
          have h1 : K * C' ≤ (K + 1) * (C' + 1) := by nlinarith
          nlinarith
      _ = ε := by rw [hδ]; field_simp
  have hΔ0 : Δ = 0 := by
    ext i j
    have := congrFun (hall (Pi.single j 1)) i
    rwa [Matrix.mulVec_single_one] at this
  have hTh : Th = M := by rw [← sub_eq_zero]; exact hΔ0
  rw [hTh, hM, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.mul_one]

end

end AbsoluteGrothendieck.SenDataFromTilt.J
