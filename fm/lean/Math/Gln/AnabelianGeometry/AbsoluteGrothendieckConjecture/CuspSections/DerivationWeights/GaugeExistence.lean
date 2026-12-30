import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.DerivationWeights.GlobalWeightZero
namespace AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedAlgebraDerivation
open AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra Polynomial Matrix
noncomputable section
variable {K : Type} [Field K] [CharZero K] {R : ℕ}
variable {T : (W0 R 3 → K) →ₗ[K] (W0 R 3 → K)}

theorem aeval_weightProjectorPoly_zero (l : W0 R 3 → K) :
    aeval T (twiceWeightProjectorPoly K 0) l = T (T l) - (3 : K) • T l + (2 : K) • l := by
  have e : twiceWeightProjectorPoly K 0 = (X - C 1) * (X - C 2) := by
    rw [show (C (2 : K) : K[X]) = 2 from map_ofNat C 2]; simp [twiceWeightProjectorPoly]
  rw [e, aeval_mul_apply_series, aeval_X_sub_C_apply, aeval_X_sub_C_apply, map_sub, map_smul]
  module

theorem exists_unit_twisted_kernel_of_primitive (hT : IsAugmentedDerivation T) {l g r : W0 R 3 → K} (hl : l ∈ lengthFiltration K R 1)
    (hg : g ∈ lengthFiltration K R 1) (hTg : T g = l - r) (hr : r ∈ lengthFiltration K R 3) (hgl : g - l ∈ lengthFiltration K R 2) :
    ∃ u : W0 R 3 → K, u emptyWord = 1 ∧ T u + truncMul l u ∈ lengthFiltration K R 3 := by
  refine ⟨truncOne - g + (1 / 2 : K) • truncMul g g, ?_, ?_⟩
  · simp [truncOne, truncMul_emptyWord, mem_J1.1 hg]
  · have e : T (truncOne - g + (1 / 2 : K) • truncMul g g) + truncMul l (truncOne - g + (1 / 2 : K) • truncMul g g) =
        r - (1 / 2 : K) • (truncMul r g + truncMul g r) + (1 / 2 : K) • (truncMul (g - l) l - truncMul l (g - l))
          + (1 / 2 : K) • truncMul l (truncMul g g) := by
      simp only [map_add, map_sub, map_smul, hT.der, seriesMatrixToLin_one hT, hTg, truncMul_add, truncMul_sub, sub_truncMul,
        truncMul_smul, truncMul_truncOne]
      module
    rw [e]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ hr ?_) ?_) ?_
    · refine Submodule.smul_mem _ _ (Submodule.add_mem _ ?_ ?_)
      · exact lengthFiltration_mono₃ (by norm_num) (lengthFiltration_mul hr hg)
      · exact lengthFiltration_mono₃ (by norm_num) (lengthFiltration_mul hg hr)
    · refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
      · exact lengthFiltration_mul (a := 2) (b := 1) hgl hl
      · exact lengthFiltration_mul (a := 1) (b := 2) hl hgl
    · exact Submodule.smul_mem _ _ (lengthFiltration_mul (a := 1) (b := 2) hl (lengthFiltration_mul (a := 1) (b := 1) hg hg))

theorem exists_unit_twisted_kernel_of_weight_zero_mem (hT : IsAugmentedDerivation T) {l : W0 R 3 → K} (hl : l ∈ lengthFiltration K R 1)
    (h1 : l - T l ∈ lengthFiltration K R 2) (h3 : aeval T (twiceWeightProjectorPoly K 0) l ∈ lengthFiltration K R 3) :
    ∃ u : W0 R 3 → K, u emptyWord = 1 ∧ T u + truncMul l u ∈ lengthFiltration K R 3 := by
  refine exists_unit_twisted_kernel_of_primitive hT (g := (1 / 2 : K) • ((3 : K) • l - T l))
    (r := (1 / 2 : K) • aeval T (twiceWeightProjectorPoly K 0) l) hl ?_ ?_ (Submodule.smul_mem _ _ h3) ?_
  · exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ hl) (seriesMatrixToLin_J1 hT l))
  · rw [aeval_weightProjectorPoly_zero, map_smul, map_sub, map_smul]; module
  · have e : (1 / 2 : K) • ((3 : K) • l - T l) - l = (1 / 2 : K) • (l - T l) := by module
    rw [e]; exact Submodule.smul_mem _ _ h1

theorem exists_gauge_mem_lengthFiltration_three {m : ℕ} (hT : IsAugmentedDerivation T) (hPP : derivationLinearPart T * derivationLinearPart T = derivationLinearPart T) (hSS : IsDiagonalisableModLengthThree T)
    {ξ l : Fin (m + 1) → W0 R 3 → K} (hl : ∀ c, l c ∈ lengthFiltration K R 1) (hx : ∀ c, ξ c ∈ lengthFiltration K R 1)
    (heq : ∀ c, T (ξ c) + truncMul (l c) (ξ c) - truncMul (ξ c) (l c) = ξ c) (hlast : l (Fin.last m) = 0)
    (hind : LinearIndependent K (fun (c : Fin m) (i : Fin R) => ξ c.castSucc (wordOneLetter i)))
    (hsum : ∀ i, ∑ c, ξ c (wordOneLetter i) = 0) (c : Fin (m + 1)) :
    ∃ u : W0 R 3 → K, u emptyWord = 1 ∧ T u + truncMul (l c) u ∈ lengthFiltration K R 3 :=
  exists_unit_twisted_kernel_of_weight_zero_mem hT (hl c) (sub_deriv_mem_lengthFiltration_two hT hPP (aeval_cubicWeightPoly_mem_of_diagonalisable hT hPP hSS) hl hx heq hlast hind c)
    (weightProjector_zero_mem_lengthFiltration_three hT hPP (aeval_cubicWeightPoly_mem_of_diagonalisable hT hPP hSS) hl hx heq hlast hind hsum c)

end
end AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedAlgebraDerivation
