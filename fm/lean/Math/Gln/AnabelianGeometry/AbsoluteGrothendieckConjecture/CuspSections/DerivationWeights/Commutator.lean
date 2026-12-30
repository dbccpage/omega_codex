import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.DerivationWeights.WeightProjectors
namespace AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedAlgebraDerivation
open AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra Polynomial
noncomputable section
variable {K : Type} [Field K] [CharZero K] {R : ℕ}
variable {T : (W0 R 3 → K) →ₗ[K] (W0 R 3 → K)}

def seriesCommutator (y z : W0 R 3 → K) : W0 R 3 → K := truncMul y z - truncMul z y

theorem seriesCommutator_J {a b : ℕ} {y z : W0 R 3 → K} (hy : y ∈ lengthFiltration K R a) (hz : z ∈ lengthFiltration K R b) :
    seriesCommutator y z ∈ lengthFiltration K R (a + b) :=
  Submodule.sub_mem _ (lengthFiltration_mul hy hz) (by rw [add_comm]; exact lengthFiltration_mul hz hy)

theorem seriesCommutator_wt (hT : IsAugmentedDerivation T) {y z : W0 R 3 → K} {κ κ' : K} {d : ℕ}
    (hy : y ∈ lengthFiltration K R 1) (hz : z ∈ lengthFiltration K R 1) (h1 : T y - κ • y ∈ lengthFiltration K R d)
    (h2 : T z - κ' • z ∈ lengthFiltration K R d) :
    T (seriesCommutator y z) - (κ + κ') • seriesCommutator y z ∈ lengthFiltration K R (d + 1) := by
  have a1 := truncMul_weight_add_mem_lengthFiltration hT hy hz h1 h2
  have a2 := truncMul_weight_add_mem_lengthFiltration hT hz hy h2 h1
  have e : T (seriesCommutator y z) - (κ + κ') • seriesCommutator y z =
      (T (truncMul y z) - (κ + κ') • truncMul y z) - (T (truncMul z y) - (κ' + κ) • truncMul z y) := by
    rw [seriesCommutator, map_sub]; module
  rw [e]; exact Submodule.sub_mem _ a1 a2

theorem aeval_X_sub_C_apply (c : K) (x : W0 R 3 → K) : aeval T (X - C c) x = T x - c • x := by
  simp [map_sub, aeval_X, aeval_C, LinearMap.sub_apply]

section loc
variable (hT : IsAugmentedDerivation T) (hPP : derivationLinearPart T * derivationLinearPart T = derivationLinearPart T)
  (hC : ∀ x, aeval T (cubicWeightPoly K) x ∈ lengthFiltration K R 3) {l x : W0 R 3 → K}
  (hl : l ∈ lengthFiltration K R 1) (hx : x ∈ lengthFiltration K R 1) (heq : T x + truncMul l x - truncMul x l = x)
include hT hPP hC hl hx heq

theorem sub_deriv_eq_seriesCommutator : x - T x = seriesCommutator l x := by
  rw [seriesCommutator]; linear_combination (norm := abel) -heq

theorem sub_derivation_mem_lengthFiltration_two : x - T x ∈ lengthFiltration K R 2 := by
  rw [sub_deriv_eq_seriesCommutator hT hPP hC hl hx heq]; exact seriesCommutator_J hl hx

theorem seriesCommutator_sub_mem_lengthFiltration_three : seriesCommutator l x - (seriesCommutator (l - T l) (T x) + seriesCommutator (T l) (T x)) ∈ lengthFiltration K R 3 := by
  have h0 := sub_deriv_eq_seriesCommutator hT hPP hC hl hx heq
  have e : seriesCommutator l x - (seriesCommutator (l - T l) (T x) + seriesCommutator (T l) (T x)) = seriesCommutator l (x - T x) := by
    simp only [seriesCommutator, sub_truncMul, truncMul_sub]; abel
  rw [e]
  exact seriesCommutator_J (a := 1) (b := 2) hl (sub_derivation_mem_lengthFiltration_two hT hPP hC hl hx heq)

theorem commutator_weight_one_mod_length_three : T (seriesCommutator (l - T l) (T x)) - (1 : K) • seriesCommutator (l - T l) (T x) ∈ lengthFiltration K R 3 := by
  have := seriesCommutator_wt hT (Submodule.sub_mem _ hl (seriesMatrixToLin_J1 hT l)) (seriesMatrixToLin_J1 hT x)
    (sub_derivation_weight_zero_mod_length_two hT hPP hl) (derivation_weight_one_mod_length_two hT hPP hx)
  rwa [zero_add] at this

theorem commutator_weight_two_mod_length_three : T (seriesCommutator (T l) (T x)) - (2 : K) • seriesCommutator (T l) (T x) ∈ lengthFiltration K R 3 := by
  have := seriesCommutator_wt hT (seriesMatrixToLin_J1 hT l) (seriesMatrixToLin_J1 hT x) (derivation_weight_one_mod_length_two hT hPP hl) (derivation_weight_one_mod_length_two hT hPP hx)
  rwa [one_add_one_eq_two] at this

theorem commutator_sub_deriv_mem_length_three : seriesCommutator (l - T l) (T x) ∈ lengthFiltration K R 3 := by
  have hinv : ∀ x ∈ lengthFiltration K R 3, T x ∈ lengthFiltration K R 3 := fun _ h => seriesMatrixToLin_J hT 3 h
  set h := seriesCommutator (l - T l) (T x) with hh
  set h2 := seriesCommutator (T l) (T x) with hh2
  have m1 : aeval T (X * (X - 2) : K[X]) (seriesCommutator l x) ∈ lengthFiltration K R 3 := by
    have e : cubicWeightPoly K = (X * (X - 2)) * (X - C 1) := by rw [cubicWeightPoly, map_one]; ring
    have := hC x
    rw [e, aeval_mul_apply_series, aeval_X_sub_C_apply, one_smul, ← neg_sub x (T x), sub_deriv_eq_seriesCommutator hT hPP hC hl hx heq, map_neg] at this
    simpa using Submodule.neg_mem _ this
  have m2 := aeval_sub_eval_smul_mem_of_invariant _ hinv (commutator_weight_one_mod_length_three hT hPP hC hl hx heq) (X * (X - 2) : K[X])
  have m3 := aeval_sub_eval_smul_mem_of_invariant _ hinv (commutator_weight_two_mod_length_three hT hPP hC hl hx heq) (X * (X - 2) : K[X])
  have m4 := aeval_apply_mem_of_invariant_series _ hinv (seriesCommutator_sub_mem_lengthFiltration_three hT hPP hC hl hx heq) (X * (X - 2) : K[X])
  rw [← hh] at m2
  rw [← hh2] at m3
  rw [← hh, ← hh2] at m4
  have v1 : (X * (X - 2) : K[X]).eval 1 = -1 := by simp; norm_num
  have v2 : (X * (X - 2) : K[X]).eval 2 = 0 := by simp
  rw [v1] at m2
  rw [v2] at m3
  have e : h = (aeval T (X * (X - 2) : K[X]) h - (-1 : K) • h) - aeval T (X * (X - 2) : K[X]) (seriesCommutator l x)
      + (aeval T (X * (X - 2) : K[X]) h2 - (0 : K) • h2)
      + aeval T (X * (X - 2) : K[X]) (seriesCommutator l x - (h + h2)) := by
    simp only [map_sub, map_add]; module
  rw [e]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ m2 m1) m3) m4

theorem aeval_weightProjectorPoly_zero_mem_lengthFiltration : aeval T (twiceWeightProjectorPoly K 0) x ∈ lengthFiltration K R 3 := by
  have hinv : ∀ x ∈ lengthFiltration K R 3, T x ∈ lengthFiltration K R 3 := fun _ h => seriesMatrixToLin_J hT 3 h
  have e : twiceWeightProjectorPoly K 0 = (X - 2) * (X - C 1) := by simp [twiceWeightProjectorPoly]; ring
  rw [e, aeval_mul_apply_series, aeval_X_sub_C_apply, one_smul, ← neg_sub x (T x), sub_deriv_eq_seriesCommutator hT hPP hC hl hx heq, map_neg]
  apply Submodule.neg_mem
  have m2 := aeval_apply_mem_of_invariant_series _ hinv (commutator_sub_deriv_mem_length_three hT hPP hC hl hx heq) (X - 2 : K[X])
  have m3 := aeval_sub_eval_smul_mem_of_invariant _ hinv (commutator_weight_two_mod_length_three hT hPP hC hl hx heq) (X - 2 : K[X])
  have m4 := aeval_apply_mem_of_invariant_series _ hinv (seriesCommutator_sub_mem_lengthFiltration_three hT hPP hC hl hx heq) (X - 2 : K[X])
  have v2 : (X - 2 : K[X]).eval 2 = 0 := by simp
  rw [v2] at m3
  have e : aeval T (X - 2 : K[X]) (seriesCommutator l x) = aeval T (X - 2 : K[X]) (seriesCommutator (l - T l) (T x))
      + (aeval T (X - 2 : K[X]) (seriesCommutator (T l) (T x)) - (0 : K) • seriesCommutator (T l) (T x))
      + aeval T (X - 2 : K[X]) (seriesCommutator l x - (seriesCommutator (l - T l) (T x) + seriesCommutator (T l) (T x))) := by
    simp only [map_sub, map_add]; module
  rw [e]
  exact Submodule.add_mem _ (Submodule.add_mem _ m2 m3) m4

end loc

section loc2
variable (hT : IsAugmentedDerivation T) (hPP : derivationLinearPart T * derivationLinearPart T = derivationLinearPart T)
  (hC : ∀ x, aeval T (cubicWeightPoly K) x ∈ lengthFiltration K R 3) {l x : W0 R 3 → K}
  (hl : l ∈ lengthFiltration K R 1) (hx : x ∈ lengthFiltration K R 1) (heq : T x + truncMul l x - truncMul x l = x)
include hT hPP hC hl hx heq

theorem sub_deriv_mem_length_two_of_ne_zero {j0 : Fin R} (hj : x (wordOneLetter j0) ≠ 0) : l - T l ∈ lengthFiltration K R 2 := by
  have hb : ∀ i, T x (wordOneLetter i) = x (wordOneLetter i) := fun i => by
    have := (mem_J2.1 (sub_derivation_mem_lengthFiltration_two hT hPP hC hl hx heq)).2 i
    rw [Pi.sub_apply, sub_eq_zero] at this
    exact this.symm
  have ha0 : (l - T l) emptyWord = 0 := mem_J1.1 (Submodule.sub_mem _ hl (seriesMatrixToLin_J1 hT l))
  have hh : ∀ i j, (l - T l) (wordOneLetter i) * x (wordOneLetter j) = x (wordOneLetter i) * (l - T l) (wordOneLetter j) := by
    intro i j
    have := (mem_J3.1 (commutator_sub_deriv_mem_length_three hT hPP hC hl hx heq)).2.2 i j
    rw [seriesCommutator, Pi.sub_apply, truncMul_apply_two_letters, truncMul_apply_two_letters, ha0, seriesMatrixToLin_nil hT] at this
    change _ + (l - T l) (wordOneLetter i) * T x (wordOneLetter j) + _ -
      (_ + T x (wordOneLetter i) * (l - T l) (wordOneLetter j) + _) = 0 at this
    rw [hb, hb] at this
    linear_combination this
  set t : K := (l - T l) (wordOneLetter j0) / x (wordOneLetter j0) with ht
  have h1 : (l - T l) - t • T x ∈ lengthFiltration K R 2 := by
    rw [mem_J2]
    refine ⟨by simp [ha0, seriesMatrixToLin_nil hT], fun i => ?_⟩
    rw [Pi.sub_apply, Pi.smul_apply, hb, smul_eq_mul, ht]
    have := hh i j0
    field_simp
    linear_combination this
  have h2 := seriesMatrixToLin_J hT 2 h1
  have h3 := sub_derivation_weight_zero_mod_length_two hT hPP hl
  have h4 := derivation_sq_sub_mem_lengthFiltration_two hT hPP hx
  have e : l - T l = ((l - T l) - t • T x) - T ((l - T l) - t • T x)
      + (T (l - T l) - (0 : K) • (l - T l)) - t • (T (T x) - T x) := by
    simp only [map_sub, map_smul]; module
  rw [e]
  exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ h1 h2) h3)
    (Submodule.smul_mem _ _ h4)

end loc2

theorem weightProjector_zero_mem_lengthFiltration_two (hT : IsAugmentedDerivation T) {l : W0 R 3 → K} (h : l - T l ∈ lengthFiltration K R 2) :
    aeval T (twiceWeightProjectorPoly K 0) l ∈ lengthFiltration K R 2 := by
  have e : twiceWeightProjectorPoly K 0 = (X - 2) * (X - C 1) := by simp [twiceWeightProjectorPoly]; ring
  rw [e, aeval_mul_apply_series, aeval_X_sub_C_apply, one_smul, ← neg_sub l (T l), map_neg]
  exact Submodule.neg_mem _ (aeval_apply_mem_of_invariant_series _ (fun _ h => seriesMatrixToLin_J hT 2 h) h _)

end
end AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedAlgebraDerivation
