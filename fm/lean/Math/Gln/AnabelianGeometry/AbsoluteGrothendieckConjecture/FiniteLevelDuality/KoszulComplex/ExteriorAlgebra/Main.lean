import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.KoszulComplex.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.KoszulComplex.ExteriorAlgebra.AnticommutingOperators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.KoszulComplex.ExteriorAlgebra.SquareZeroProducts
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.KoszulComplex.ExteriorAlgebra.CharacterSeparation

namespace AbsoluteGrothendieck.DualityKoszulLatticeNorm
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section A
variable (K : Type) [Field K] (t : ℕ)

def koszulOpCombination : (Fin t → K) →ₗ[K] Module.End K (Finset (Fin t) → K) where
  toFun w := ∑ j, w j • koszulOpLinear K t j
  map_add' w w' := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c w := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

theorem koszulOpCombination_apply (w : Fin t → K) : koszulOpCombination K t w = ∑ j, w j • koszulOpLinear K t j := rfl

theorem koszulOpCombination_mul_self (w : Fin t → K) : koszulOpCombination K t w * koszulOpCombination K t w = 0 := by
  rw [koszulOpCombination_apply]; exact comb_sq _ koszulOpLinear_anti koszulOpLinear_sq w Finset.univ

theorem van_rows (M : Matrix (Fin t) (Fin t) K) (σ : ℕ) (hM : M.rank ≤ σ)
    (c : Fin t → K) (l : List (Fin t)) (hl : l.length = σ) :
    koszulOpCombination K t (∑ i, c i • M.row i) * (l.map (fun i => koszulOpCombination K t (M.row i))).prod = 0 := by
  have hL : ∀ v ∈ (∑ i, c i • M.row i) :: l.map M.row, v ∈ Submodule.span K (Set.range M.row) := by
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (c i) (Submodule.subset_span ⟨i, rfl⟩)
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hv
      exact Submodule.subset_span ⟨i, rfl⟩
  have hlen : Module.finrank K (Submodule.span K (Set.range M.row)) <
      ((∑ i, c i • M.row i) :: l.map M.row).length := by
    rw [← Matrix.rank_eq_finrank_span_row, List.length_cons, List.length_map, hl]; omega
  have hv := prod_map_eq_zero_of_finrank_lt_length (koszulOpCombination K t) (koszulOpCombination_mul_self K t) _ _ hL hlen
  rw [List.map_cons, List.prod_cons, List.map_map] at hv
  exact hv

end A

section R
variable {t k : ℕ}

def matrixRowKoszulOp (C : Matrix (Fin t) (Fin t) (KoszulGroupRing p t k)) (i : Fin t) :
    Module.End (KoszulGroupRing p t k) (Finset (Fin t) → KoszulGroupRing p t k) :=
  ∑ j, C i j • koszulOpLinear (KoszulGroupRing p t k) t j

variable (t k) in
def emptySetIndicator : Finset (Fin t) → KoszulGroupRing p t k := fun B => if B = ∅ then 1 else 0

def rowKoszulOpProduct (C : Matrix (Fin t) (Fin t) (KoszulGroupRing p t k)) (A : Finset (Fin t)) :
    Finset (Fin t) → KoszulGroupRing p t k :=
  sortedSubsetProd (matrixRowKoszulOp p C) A (emptySetIndicator p t k)

def scaledRowKoszulOpProduct (C : Matrix (Fin t) (Fin t) (KoszulGroupRing p t k)) (γ : 𝓞_ℂ_[p]) (g : KoszulGroupRing p t k) (σ : ℕ)
    (A : Finset (Fin t)) : Finset (Fin t) → KoszulGroupRing p t k :=
  fun B => g * (γ • g) ^ (σ - A.card) * rowKoszulOpProduct p C A B

theorem matrixRowKoszulOp_anticomm (C : Matrix (Fin t) (Fin t) (KoszulGroupRing p t k)) (i j : Fin t) :
    matrixRowKoszulOp p C i * matrixRowKoszulOp p C j = -(matrixRowKoszulOp p C j * matrixRowKoszulOp p C i) := by
  unfold matrixRowKoszulOp; exact comb_anti _ koszulOpLinear_anti Finset.univ (C i) (C j)

theorem b_sq (C : Matrix (Fin t) (Fin t) (KoszulGroupRing p t k)) (i : Fin t) :
    matrixRowKoszulOp p C i * matrixRowKoszulOp p C i = 0 := by
  unfold matrixRowKoszulOp; exact comb_sq _ koszulOpLinear_anti koszulOpLinear_sq (C i) Finset.univ

theorem matrixRowKoszulOp_rowKoszulOpProduct (C : Matrix (Fin t) (Fin t) (KoszulGroupRing p t k)) (i : Fin t) (A : Finset (Fin t)) :
    matrixRowKoszulOp p C i (rowKoszulOpProduct p C A) =
      if i ∈ A then 0 else koszulSign₂ t (insert i A) i • rowKoszulOpProduct p C (insert i A) := by
  have h := congrArg (fun f => f (emptySetIndicator p t k))
    (mul_orderedProd_eq_smul_insert (matrixRowKoszulOp p C) (matrixRowKoszulOp_anticomm p C) (b_sq p C) A i)
  simp only [Module.End.mul_apply] at h
  unfold rowKoszulOpProduct; rw [h]; split_ifs <;> simp

theorem hasCard_P (C : Matrix (Fin t) (Fin t) (KoszulGroupRing p t k)) (A : Finset (Fin t)) :
    supportedOnCard A.card (rowKoszulOpProduct p C A) := by
  have he0 : supportedOnCard 0 (emptySetIndicator p t k) := by
    intro B hB
    simp only [emptySetIndicator]
    rw [if_neg (fun h => hB (by simp [h]))]
  have := hasCard_prod (matrixRowKoszulOp p C) (fun i n u hu => hasCard_comb hu (C i))
    (A.sort (· ≤ ·)) 0 (emptySetIndicator p t k) he0
  rwa [zero_add, Finset.length_sort] at this

theorem KdK_mul (c : KoszulGroupRing p t k) (u : Finset (Fin t) → KoszulGroupRing p t k) (B : Finset (Fin t)) :
    KdK p t k (fun B => c * u B) B = c * KdK p t k u B := by
  simp only [KdK, koszulWedgeOperator, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

theorem mul_exteriorDifferential_eq_sum_matrixRowKoszulOp (C : Matrix (Fin t) (Fin t) (KoszulGroupRing p t k)) (γ : 𝓞_ℂ_[p]) (g : KoszulGroupRing p t k)
    (hC : ∀ j, ∑ i, KoszulGenerator p t k i * C i j = γ • g * KoszulGenerator p t k j)
    (u : Finset (Fin t) → KoszulGroupRing p t k) (B : Finset (Fin t)) :
    (γ • g) * KdK p t k u B = ((∑ i, KoszulGenerator p t k i • matrixRowKoszulOp p C i) u) B := by
  simp only [KdK, matrixRowKoszulOp, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply,
    Pi.smul_apply, smul_eq_mul, koszulOpLinear_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, ← hC j, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem map_matrixRowKoszulOp (ψ : KoszulGroupRing p t k →ₐ[𝓞_ℂ_[p]] ℂ_[p]) (C : Matrix (Fin t) (Fin t) (KoszulGroupRing p t k))
    (i : Fin t) (u : Finset (Fin t) → KoszulGroupRing p t k) (B : Finset (Fin t)) :
    ψ (matrixRowKoszulOp p C i u B) = koszulOpCombination ℂ_[p] t ((C.map ψ).row i) (fun D => ψ (u D)) B := by
  simp only [matrixRowKoszulOp, koszulOpCombination_apply, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply,
    Pi.smul_apply, smul_eq_mul, koszulOpLinear_apply, map_sum, map_mul, Matrix.row_apply,
    Matrix.map_apply, map_koszulOp_apply]

theorem map_sum_smul_matrixRowKoszulOp (ψ : KoszulGroupRing p t k →ₐ[𝓞_ℂ_[p]] ℂ_[p]) (C : Matrix (Fin t) (Fin t) (KoszulGroupRing p t k))
    (u : Finset (Fin t) → KoszulGroupRing p t k) (B : Finset (Fin t)) :
    ψ (((∑ i, KoszulGenerator p t k i • matrixRowKoszulOp p C i) u) B) =
      koszulOpCombination ℂ_[p] t (∑ i, ψ (KoszulGenerator p t k i) • (C.map ψ).row i) (fun D => ψ (u D)) B := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply,
    Pi.smul_apply, smul_eq_mul, map_mul, map_matrixRowKoszulOp]

theorem map_rowKoszulOpProduct (ψ : KoszulGroupRing p t k →ₐ[𝓞_ℂ_[p]] ℂ_[p]) (C : Matrix (Fin t) (Fin t) (KoszulGroupRing p t k))
    (A : Finset (Fin t)) :
    (fun B => ψ (rowKoszulOpProduct p C A B)) =
      ((A.sort (· ≤ ·)).map (fun i => koszulOpCombination ℂ_[p] t ((C.map ψ).row i))).prod
        (fun B => ψ (emptySetIndicator p t k B)) :=
  map_list_prod_end_apply (fun u B => ψ (u B)) (matrixRowKoszulOp p C) (fun i => koszulOpCombination ℂ_[p] t ((C.map ψ).row i))
    (fun i u => funext fun B => map_matrixRowKoszulOp p ψ C i u B) _ _

theorem top_van (ψ : KoszulGroupRing p t k →ₐ[𝓞_ℂ_[p]] ℂ_[p]) (C : Matrix (Fin t) (Fin t) (KoszulGroupRing p t k))
    {σ : ℕ} (hr : (C.map ψ).rank ≤ σ) (A : Finset (Fin t)) (hA : A.card = σ)
    (B : Finset (Fin t)) : ψ (((∑ i, KoszulGenerator p t k i • matrixRowKoszulOp p C i) (rowKoszulOpProduct p C A)) B) = 0 := by
  have hv := van_rows ℂ_[p] t (C.map ψ) σ hr (fun i => ψ (KoszulGenerator p t k i)) (A.sort (· ≤ ·))
    (by rw [Finset.length_sort, hA])
  rw [map_sum_smul_matrixRowKoszulOp, map_rowKoszulOpProduct]
  exact congrFun (LinearMap.congr_fun hv _) B

theorem scaledRowKoszulOpProduct_eq (C : Matrix (Fin t) (Fin t) (KoszulGroupRing p t k)) (γ : 𝓞_ℂ_[p]) (g : KoszulGroupRing p t k) (σ : ℕ)
    (A : Finset (Fin t)) :
    scaledRowKoszulOpProduct p C γ g σ A = fun B => g * (γ • g) ^ (σ - A.card) * rowKoszulOpProduct p C A B := rfl

theorem exteriorDifferential_scaledRowProduct_eq_sum (C : Matrix (Fin t) (Fin t) (KoszulGroupRing p t k)) (γ : 𝓞_ℂ_[p]) (g : KoszulGroupRing p t k)
    (hC : ∀ j, ∑ i, KoszulGenerator p t k i * C i j = γ • g * KoszulGenerator p t k j) (σ : ℕ) (A : Finset (Fin t))
    (hA : A.card < σ) :
    KdK p t k (scaledRowKoszulOpProduct p C γ g σ A) = fun B => ∑ i ∈ Finset.univ \ A,
        (koszulSign₂ t (insert i A) i : KoszulGroupRing p t k) * KoszulGenerator p t k i * scaledRowKoszulOpProduct p C γ g σ (insert i A) B := by
  funext B
  have hc : g * (γ • g) ^ (σ - A.card) = g * (γ • g) ^ (σ - A.card - 1) * (γ • g) := by
    rw [mul_assoc, ← pow_succ]; congr 2; omega
  rw [scaledRowKoszulOpProduct_eq]
  simp only [scaledRowKoszulOpProduct]
  rw [KdK_mul, hc, mul_assoc (g * (γ • g) ^ (σ - A.card - 1)) (γ • g), mul_exteriorDifferential_eq_sum_matrixRowKoszulOp p C γ g hC]
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_sdiff (Finset.subset_univ A), Finset.sum_eq_zero (s := A) ?_, add_zero]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hiA : i ∉ A := (Finset.mem_sdiff.1 hi).2
    rw [matrixRowKoszulOp_rowKoszulOpProduct p C i A, if_neg hiA, Finset.card_insert_of_notMem hiA, Pi.smul_apply,
      zsmul_eq_mul, show σ - (A.card + 1) = σ - A.card - 1 by omega]
    ring
  · intro i hi
    rw [matrixRowKoszulOp_rowKoszulOpProduct p C i A, if_pos hi]; simp

theorem exteriorDifferential_scaledRowProduct_eq_zero (C : Matrix (Fin t) (Fin t) (KoszulGroupRing p t k)) (γ : 𝓞_ℂ_[p]) (g : KoszulGroupRing p t k)
    (hγ : γ ≠ 0) (hC : ∀ j, ∑ i, KoszulGenerator p t k i * C i j = γ • g * KoszulGenerator p t k j) (σ : ℕ)
    (hr : ∀ ψ : KoszulGroupRing p t k →ₐ[𝓞_ℂ_[p]] ℂ_[p], (C.map ψ).rank ≤ σ) (A : Finset (Fin t))
    (hA : A.card = σ) : KdK p t k (scaledRowKoszulOpProduct p C γ g σ A) = 0 := by
  funext B
  have hsA : σ - A.card = 0 := by omega
  rw [scaledRowKoszulOpProduct_eq]
  simp only [hsA, pow_zero, mul_one]
  rw [KdK_mul, Pi.zero_apply]
  apply koszulGroupRing_eq_zero_of_forall_algHom p
  intro ψ
  have h1 : ψ ((γ • g) * KdK p t k (rowKoszulOpProduct p C A) B) = 0 := by
    rw [mul_exteriorDifferential_eq_sum_matrixRowKoszulOp p C γ g hC]; exact top_van p ψ C (hr ψ) A hA B
  rw [smul_mul_assoc, map_smul, Algebra.smul_def, mul_eq_zero] at h1
  refine h1.resolve_left ?_
  rw [← map_zero (algebraMap 𝓞_ℂ_[p] ℂ_[p])]
  exact (IsFractionRing.injective 𝓞_ℂ_[p] ℂ_[p]).ne hγ

end R

theorem koszulDivisibility_of_descent : KoszulDescent p → KoszulDivisibility p := by
  intro hD t k σ C γ g hγ hσ hC hr
  have h := hD t k σ (scaledRowKoszulOpProduct p C γ g σ) hσ
    (fun A B hB => by simp only [scaledRowKoszulOpProduct]; rw [hasCard_P p C A B hB, mul_zero])
    (fun A hA => exteriorDifferential_scaledRowProduct_eq_sum p C γ g hC σ A hA) (fun A hA => exteriorDifferential_scaledRowProduct_eq_zero p C γ g hγ hC σ hr A hA)
  have hval : KoszulAugmentation p t k (scaledRowKoszulOpProduct p C γ g σ ∅ ∅) = KoszulAugmentation p t k g * (γ * KoszulAugmentation p t k g) ^ σ := by
    simp [scaledRowKoszulOpProduct, rowKoszulOpProduct, orderedProd_empty, emptySetIndicator, map_mul, map_pow]
  rw [hval] at h
  convert h using 1
  ring

end
end AbsoluteGrothendieck.DualityKoszulLatticeNorm
