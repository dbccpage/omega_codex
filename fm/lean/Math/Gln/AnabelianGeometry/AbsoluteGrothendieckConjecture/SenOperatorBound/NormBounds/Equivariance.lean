import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.NormBounds.MatrixEntries
namespace AbsoluteGrothendieck.SenOperatorTraceBound.Ba
open AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedLogarithm₂ AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem tsum_dif_div_pow_mul_eq_apply {F : Type} [Group F] [TopologicalSpace F] {R0 : ℕ} (b0 : Fin R0 → (⊤ : Subgroup F))
    (μ0 : F → List (Fin R0) → ℤ_[p]) (f : F → ℤ_[p]) (cc : ℂ_[p]) (hcc : cc ≠ 0) (y : F)
    (hs : HasSum (fun w => μ0 y w * dif (bw b0 w) f) (f y)) :
    ∑' w : List (Fin R0), padicIntToComplexPadic p (dif (bw b0 w) f) / cc ^ w.length *
      (padicIntToComplexPadic p (μ0 y w) * cc ^ w.length) = padicIntToComplexPadic p (f y) := by
  have h2 := hs.map (rankOneBaseCp p).ι (rankOneBaseCp p).ι_cont
  refine HasSum.tsum_eq ?_
  convert h2 using 1
  funext w
  have hc : cc ^ w.length ≠ 0 := pow_ne_zero _ hcc
  simp only [Function.comp_apply, map_mul]
  field_simp

theorem tsum_dif_div_pow_mul_UU_eq {H0 : Subgroup (padicInertiaSubgroup p)} {F J : Type} [Fintype J] [Group F] [TopologicalSpace F]
    (ρ : H0 →* MulAut F) {R0 : ℕ} (b0 : Fin R0 → (⊤ : Subgroup F)) (μ0 : F → List (Fin R0) → ℤ_[p])
    (ν : F → J → ℤ_[p]) (H : Subgroup (padicInertiaSubgroup p)) (hHle : H ≤ H0) (B : padicInertiaSubgroup p → Matrix J J ℤ_[p])
    (cc : ℂ_[p]) (hcc : cc ≠ 0)
    (hequi : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ y i, ν (ρ σ y) i = ∑ i', B (σ : padicInertiaSubgroup p) i i' * ν y i')
    (hM2 : ∀ (i : J) (l : List F), HasSum (fun w => dif l (fun y => μ0 y w) * dif (bw b0 w) (fun y => ν y i))
      (dif l (fun y => ν y i)))
    (σ : padicInertiaSubgroup p) (hσ : σ ∈ H) (i : J) (w : List (Fin R0)) :
    ∑' w' : List (Fin R0), padicIntToComplexPadic p (dif (bw b0 w') (fun y => ν y i)) / cc ^ w'.length *
      ScaledWordBasisMatrix p (rankOneBaseCp p).ι cc ρ b0 μ0 σ w' w =
      ∑ i', repMatrixComplexPadic p B σ i i' * σ • (padicIntToComplexPadic p (dif (bw b0 w) (fun y => ν y i')) / cc ^ w.length) := by
  have hσ0 : σ ∈ H0 := hHle hσ
  have hsc : σ • cc ≠ 0 := by
    intro h
    apply hcc
    have h1 := (rankOneBaseCp p).isom σ cc
    have h2 : ‖σ • cc‖ = 0 := by rw [h, norm_zero]
    exact norm_eq_zero.mp (h1.symm.trans h2)
  have hK : (σ • cc) ^ w.length ≠ 0 := pow_ne_zero _ hsc
  have hs := ((hM2 i ((bw b0 w).map (ρ ⟨σ, hσ0⟩))).map (rankOneBaseCp p).ι (rankOneBaseCp p).ι_cont).div_const
    ((σ • cc) ^ w.length)
  have key : ∑' w' : List (Fin R0), padicIntToComplexPadic p (dif (bw b0 w') (fun y => ν y i)) / cc ^ w'.length *
      ScaledWordBasisMatrix p (rankOneBaseCp p).ι cc ρ b0 μ0 σ w' w =
      (rankOneBaseCp p).ι (dif ((bw b0 w).map (ρ ⟨σ, hσ0⟩)) (fun y => ν y i)) / (σ • cc) ^ w.length := by
    refine HasSum.tsum_eq ?_
    convert hs using 1
    funext w'
    have hc : cc ^ w'.length ≠ 0 := pow_ne_zero _ hcc
    simp only [Function.comp_apply, ScaledWordBasisMatrix, dif_pos hσ0, AA, map_mul]
    field_simp
    exact mul_div_cancel_right₀ _ hK
  rw [key, iteratedDifference_map_mulAut]
  have e : (fun y => ν (ρ ⟨σ, hσ0⟩ y) i) = fun y => ∑ i' ∈ Finset.univ, B σ i i' * ν y i' :=
    funext fun y => hequi ⟨σ, hσ0⟩ hσ y i
  rw [e, iteratedDifference_sum_mul, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i' _ => ?_
  have h1 : σ • (padicIntToComplexPadic p (dif (bw b0 w) (fun y => ν y i')) / cc ^ w.length) =
      padicIntToComplexPadic p (dif (bw b0 w) (fun y => ν y i')) / (σ • cc) ^ w.length := by
    have h := map_div₀ (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ)
      (padicIntToComplexPadic p (dif (bw b0 w) (fun y => ν y i'))) (cc ^ w.length)
    simp only [map_pow, MulSemiringAction.toRingHom_apply] at h
    exact h.trans (congrArg (· / (σ • cc) ^ w.length) (inertia_smul_padicIntToComplexPadic p σ _))
  rw [h1, map_mul]
  exact mul_div_assoc _ _ _

end
end AbsoluteGrothendieck.SenOperatorTraceBound.Ba
