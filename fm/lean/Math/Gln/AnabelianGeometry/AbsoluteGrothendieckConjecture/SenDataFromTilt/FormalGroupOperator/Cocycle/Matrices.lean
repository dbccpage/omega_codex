import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Cocycle.Identity

namespace AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.SenDataFromTilt.Arch AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ MvPowerSeries Filter Topology Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {R : ℕ}

theorem cocycleActionMatrix_mul {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [MulSemiringAction (baseGaloisGroup p) K] (ι : ℤ_[p] →+* K)
    (hfix : ∀ (σ : baseGaloisGroup p) (x : ℤ_[p]), σ • ι x = ι x)
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) (H0 : Subgroup (padicInertiaSubgroup p))
    (hc : ∀ σ ∈ H0, ∀ τ ∈ H0, U (σ * τ) = U σ * (U τ).map (binomialSubstPadicInt p (inertiaCyclotomicCharVal p σ)))
    (v : K) (hv : v ≠ 0) {σ τ : baseGaloisGroup p} (hσ : σ ∈ H0) (hτ : τ ∈ H0) :
    cocycleActionMatrix ι U v (σ * τ) =
      tsumMatrixMul (cocycleActionMatrix ι U v σ) (fun a b => σ • cocycleActionMatrix ι U v τ a b) := by
  funext a b
  unfold tsumMatrixMul
  have hsv : ∀ g : baseGaloisGroup p, g • v ≠ 0 := fun g h =>
    hv (by simpa using congrArg (g⁻¹ • ·) h)
  rw [tsum_eq_sum (s := (univ : Finset (Fin R)) ×ˢ range (a.2 + 1))]
  · rw [Finset.sum_product, cocycleActionMatrix_apply, cocycleMatrixPadicCoeff_mul U H0 hc hσ hτ, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    beta_reduce
    rw [cocycleActionMatrix_apply, cocycleActionMatrix_apply]
    dsimp only
    rw [smul_mul', smul_mul', smul_pow', smul_inv'', smul_pow', hfix, mul_smul, map_mul]
    have h1 := hsv σ
    have h2 := hsv (σ * τ)
    rw [mul_smul] at h2
    field_simp
  · intro c hc'
    have hq : a.2 < c.2 := by
      simp only [mem_product, mem_univ, true_and, mem_range, not_lt] at hc'
      omega
    rw [cocycleActionMatrix_apply, cocycleMatrixPadicCoeff_lt U σ a.1 c.1 hq, map_zero, mul_zero, zero_mul]

theorem smul_padicIntReduction (Cb : Type) [Field Cb] [CharP Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]
    (σ : baseGaloisGroup p) (x : ℤ_[p]) : σ • padicIntReduction p Cb x = padicIntReduction p Cb x := by
  rw [padicIntReduction_eq_toZMod_val]
  exact map_natCast (MulSemiringAction.toRingHom (baseGaloisGroup p) Cb σ) _

theorem tiltCocycle_mul {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb]
    [CharP Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) (H0 : Subgroup (padicInertiaSubgroup p))
    (hc : ∀ σ ∈ H0, ∀ τ ∈ H0, U (σ * τ) = U σ * (U τ).map (binomialSubstPadicInt p (inertiaCyclotomicCharVal p σ)))
    (vb : Cb) (hv : vb ≠ 0) : ∀ σ ∈ H0, ∀ τ ∈ H0,
      tiltCocycle p U vb (σ * τ) = tsumMatrixMul (tiltCocycle p U vb σ) (fun a b => σ • tiltCocycle p U vb τ a b) :=
  fun _ hσ _ hτ => cocycleActionMatrix_mul (padicIntReduction p Cb) (smul_padicIntReduction Cb) U H0 hc vb hv hσ hτ

theorem untiltCocycle_mul {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb]
    [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]
    (TD : CyclotomicTiltData p Cb) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p))
    (H0 : Subgroup (padicInertiaSubgroup p))
    (hc : ∀ σ ∈ H0, ∀ τ ∈ H0, U (σ * τ) = U σ * (U τ).map (binomialSubstPadicInt p (inertiaCyclotomicCharVal p σ)))
    (vb : Cb) (h0 : 0 < ‖vb‖) (h1 : ‖vb‖ < 1) (n : ℕ) : ∀ σ ∈ H0, ∀ τ ∈ H0,
      untiltCocycle p TD U vb n (σ * τ) =
        tsumMatrixMul (untiltCocycle p TD U vb n σ) (fun a b => σ • untiltCocycle p TD U vb n τ a b) := by
  intro σ hσ τ hτ
  obtain ⟨hc0, -⟩ := sharpRadiusElement_norm_pos_and_lt_one TD vb n h0 h1
  exact cocycleActionMatrix_mul (rankOneBaseCp p).ι (fun σ x => AbsoluteGrothendieck.LeafBundles.LeafBundleExample.ι_fix (rankOneBaseCp p) σ x) U H0 hc
    _ (norm_pos_iff.1 hc0) hσ hτ

end

end AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator
