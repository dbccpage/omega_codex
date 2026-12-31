import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.GenusZeroDeterminant.OrderZeroJets

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.GenusZeroDeterminant

open AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd
  AbsoluteGrothendieck.PolydiscTaylorSeries.Gd AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights MvPowerSeries Filter Topology Matrix

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem trace_eq_sum_weights_of_eigenbasis {R : ℕ} {κ : Type} [Fintype κ] (A : Matrix (Fin R) (Fin R) ℂ_[p]) (V : κ → Fin R → ℂ_[p])
    (wt : κ → ℕ) (hli : LinearIndependent ℂ_[p] V) (hsp : ∀ y : Fin R → ℂ_[p], ∃ a : κ → ℂ_[p], y = ∑ t, a t • V t)
    (hA : ∀ t, A *ᵥ V t = (wt t : ℂ_[p]) • V t) :
    ∃ (eqv : κ ≃ Fin R), (Matrix.of fun r i => V (eqv.symm i) r).det ≠ 0 ∧ A.trace = ∑ t, (wt t : ℂ_[p]) := by
  classical
  have htop : ⊤ ≤ Submodule.span ℂ_[p] (Set.range V) := by
    intro y _
    obtain ⟨a, rfl⟩ := hsp y
    exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  let b := Module.Basis.mk hli htop
  have hcard : Fintype.card κ = R := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_fin_fun] at h1
    exact h1.symm
  let eqv : κ ≃ Fin R := Fintype.equivFinOfCardEq hcard
  set Q : Matrix (Fin R) (Fin R) ℂ_[p] := Matrix.of fun r i => V (eqv.symm i) r with hQ
  have hQu : IsUnit Q := by
    have h1 : LinearIndependent ℂ_[p] (fun i => Qᵀ i) := by
      have : (fun i => Qᵀ i) = V ∘ eqv.symm := by
        funext i r
        rfl
      rw [this]
      exact hli.comp _ eqv.symm.injective
    have h2 : IsUnit Qᵀ := (Matrix.linearIndependent_rows_iff_isUnit).1 h1
    exact (Matrix.isUnit_transpose Q).1 h2
  have hdet : Q.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det Q).1 hQu).ne_zero
  refine ⟨eqv, hdet, ?_⟩
  set D : Matrix (Fin R) (Fin R) ℂ_[p] := Matrix.diagonal fun i => (wt (eqv.symm i) : ℂ_[p]) with hD
  have hAQ : A * Q = Q * D := by
    ext r i
    rw [hD, Matrix.mul_diagonal]
    have h := congrFun (hA (eqv.symm i)) r
    rw [Matrix.mulVec, dotProduct] at h
    simp only [Pi.smul_apply, smul_eq_mul] at h
    rw [Matrix.mul_apply]
    simp only [hQ, Matrix.of_apply]
    rw [h, mul_comm]
  have hQi : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q ((Matrix.isUnit_iff_isUnit_det Q).1 hQu)
  have hQi' : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q ((Matrix.isUnit_iff_isUnit_det Q).1 hQu)
  have htr : A.trace = D.trace := by
    calc A.trace = (A * Q * Q⁻¹).trace := by rw [Matrix.mul_assoc, hQi, Matrix.mul_one]
      _ = (Q⁻¹ * (A * Q)).trace := Matrix.trace_mul_comm _ _
      _ = D.trace := by rw [hAQ, ← Matrix.mul_assoc, hQi', Matrix.one_mul]
  rw [htr, hD, Matrix.trace_diagonal]
  exact Equiv.sum_comp eqv.symm (fun t => (wt t : ℂ_[p]))

theorem senTraceEqDetWeight_holds : SenTraceEqDetWeight p := by
  intro hp3 d e R act c up U T hB ξ hξ
  obtain ⟨hHT, H0, H1, n1, c', hGal, hSen⟩ := hB
  obtain ⟨n, hn⟩ := hξ
  obtain ⟨th, u, hL⟩ := hSen.2.2.2.2.1
  set z : Fin (d + 1 + e) → ℂ_[p] := fun i => ξ i - 1 with hzdef
  have hz : ∀ i, (1 + z i) ^ (p ^ n) = 1 := fun i => by simp [hzdef, hn i]
  have hzm : ∀ i, ‖z i‖ ≤ torsionPointRadius p n := fun i => AbsoluteGrothendieck.FreeProPHodgeTateWeights.B.torsion_norm_le_levelRadius_of_one_add_pow_eq_one p n (z i) (hz i)
  have hrad : torsionPointRadius p n ∈ admissibleNormRadii ℂ_[p] p := rho_mem_admissibleNormRadii₂ n
  obtain ⟨hr0, hr1⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii hrad
  have hT0 : ∀ i j, T i j ∈ tateAlgebraEqualRadius ℂ_[p] (d + 1 + e) (torsionPointRadius p n) := hSen.2.2.1 _ hrad
  obtain ⟨Hz, κ, hκ, ev, wt, hHzo, -, hli, hThe, hForAllGaloisExtensions, -, hspe⟩ :=
    exists_jet_eigenvectors_at_torsion_point hp3 act c up hHT R H0 H1 U T n1 c' hGal hSen th u hL n z hz n hzm 0
  set V : κ → Fin R → ℂ_[p] := fun t r => ev t (r, default) with hV
  let Lj : (Fin R → ℂ_[p]) →ₗ[ℂ_[p]] (Fin R × multiIndexDegLe (d + 1 + e) 0 → ℂ_[p]) :=
    { toFun := fun v rK => v rK.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hLV : ∀ t, Lj (V t) = ev t := fun t => by
    funext rK
    show ev t (rK.1, default) = ev t rK
    rw [Subsingleton.elim (default : multiIndexDegLe (d + 1 + e) 0) rK.2]
  have hliV : LinearIndependent ℂ_[p] V := by
    refine LinearIndependent.of_comp Lj ?_
    have : (⇑Lj ∘ V) = ev := funext hLV
    rwa [this]
  have hspV : ∀ y : Fin R → ℂ_[p], ∃ a : κ → ℂ_[p], y = ∑ t, a t • V t := by
    intro y
    obtain ⟨a, ha⟩ := hspe (fun r => C (y r)) (fun r => MvPowerSeries.isRestricted_C _ _)
    refine ⟨a, ?_⟩
    funext r
    have h := congrFun ha (r, default)
    have h0 : (default : multiIndexDegLe (d + 1 + e) 0).1 = 0 := rfl
    simp only [jetCoeffsAt, h0, taylorCoeffAt_C_zero₄] at h
    rw [h]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hV]
  set A : Matrix (Fin R) (Fin R) ℂ_[p] := fun r s => taylorCoeffAt z (T r s) 0 with hA
  have hAV : ∀ t, A *ᵥ V t = (wt t : ℂ_[p]) • V t := by
    intro t
    funext r
    have h := congrFun (hThe t) (r, default)
    rw [senOperator_jetMap_order_zero c th hr0 z hzm T hT0] at h
    exact h
  obtain ⟨eqv, hdet, htr⟩ := trace_eq_sum_weights_of_eigenbasis A V wt hliV hspV hAV
  set Q : Matrix (Fin R) (Fin R) ℂ_[p] := Matrix.of fun r i => V (eqv.symm i) r with hQ
  set evH := valueAtPointRingHom (torsionPointRadius p n) hr0 hr1 z hzm with hevH
  have hevE : ∀ F, AbsoluteGrothendieck.DeterminantFactorization.ev p ξ F = evH F := fun F => ev_eq_taylorCoeffAt_zero ξ F
  have hGalM : ∀ σ ∈ Hz, (U σ).map evH * Q.map (fun x => σ • x) =
      Q * Matrix.diagonal (fun i => (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ wt (eqv.symm i)) := by
    intro σ hσ
    ext r i
    have h := congrFun (hForAllGaloisExtensions σ hσ (eqv.symm i)) (r, default)
    rw [twistedActionJetMap_order_zero₂] at h
    simp only [Pi.smul_apply, smul_eq_mul, cocycleOverPadicComplex, Matrix.map_apply] at h
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simp only [Matrix.map_apply, hQ, Matrix.of_apply]
    exact h.trans (mul_comm _ _)
  set N : ℕ := ∑ t, wt t with hN
  have hchi : ∀ σ : padicInertiaSubgroup p, ∏ i, (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ wt (eqv.symm i) = cyclotomicCharPow p σ (N : ℤ) := by
    intro σ
    rw [Equiv.prod_comp eqv.symm (fun t => (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ wt t), Finset.prod_pow_eq_pow_sum,
      cyclotomicCharPow, zpow_natCast, Units.val_pow_eq_pow_val, map_pow]
  have hdetE : ∀ σ ∈ Hz, AbsoluteGrothendieck.DeterminantFactorization.ev p ξ (U σ).det * σ • Q.det = Q.det * cyclotomicCharPow p σ (N : ℤ) := by
    intro σ hσ
    have h := congrArg Matrix.det (hGalM σ hσ)
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, hchi] at h
    rw [hevE, RingHom.map_det, RingHom.mapMatrix_apply]
    have hs : σ • Q.det = (Q.map fun x => σ • x).det := by
      have := (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ).map_det Q
      rw [RingHom.mapMatrix_apply] at this
      exact this
    rw [hs]
    exact h
  refine ⟨(N : ℤ), Hz, (Q.det)⁻¹, ?_, hHzo, inv_ne_zero hdet, fun σ hσ => ?_⟩
  · rw [constantCoeff_shift_eq_taylorCoeffAt]
    show taylorCoeffAt z (∑ r, T r r) 0 = _
    rw [taylorCoeffAt_finset_sum₂ hr0 hzm _ _ (fun r => hT0 r r)]
    have h1 : ∑ r, taylorCoeffAt z (T r r) 0 = A.trace := rfl
    rw [h1, htr, hN]
    push_cast
    rfl
  · have hne : σ • Q.det ≠ 0 := fun h0 => hdet ((smul_eq_zero_iff_eq σ).1 h0)
    have h := hdetE σ hσ
    have hs : σ • Q.det⁻¹ = (σ • Q.det)⁻¹ :=
      map_inv₀ (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) Q.det
    rw [hs]
    field_simp
    linear_combination h

end

end AbsoluteGrothendieck.PointsSpecialisationsForms.GenusZeroDeterminant


