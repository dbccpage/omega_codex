import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.BoundedMatrices.Descent

namespace AbsoluteGrothendieck.SenDataFromTilt.CharP

open AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices Filter Topology

noncomputable section

section Block

variable {K : Type} [NormedCommRing K] [IsUltrametricDist K] [CompleteSpace K]
variable {I : Type} {n : ℕ}

theorem tendsto_snd_fin_prod_cofinite :
    Tendsto (Prod.snd : Fin (n + 1) × I → I) cofinite cofinite := by
  refine Filter.Tendsto.cofinite_of_finite_preimage_singleton fun b => ?_
  have : (Prod.snd : Fin (n + 1) × I → I) ⁻¹' {b} = Set.range fun a : Fin (n + 1) => (a, b) := by
    ext ⟨a, c⟩; simp [eq_comm]
  rw [this]; exact Set.finite_range _ |>.to_subtype

theorem tsum_fin_prod_eq_tsum_sum (f : Fin (n + 1) × I → K) (hf : Tendsto f cofinite (𝓝 0)) :
    ∑' r, f r = ∑' j, ∑ i, f (i, j) := by
  have hs : Summable f := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero hf
  have hs' : Summable (f ∘ (Equiv.prodComm I (Fin (n + 1)))) :=
    (Equiv.summable_iff (Equiv.prodComm I (Fin (n + 1)))).mpr hs
  rw [← Equiv.tsum_eq (Equiv.prodComm I (Fin (n + 1))) f]
  have h2 := hs'.tsum_prod' (fun b => (hasSum_fintype _).summable)
  rw [show (∑' c, f ((Equiv.prodComm I (Fin (n + 1))) c)) =
    ∑' c, (f ∘ (Equiv.prodComm I (Fin (n + 1)))) c from rfl, h2]
  exact tsum_congr fun j => by rw [tsum_fintype]; rfl

theorem tsum_fin_prod_eq_tsum_row (a : Fin (n + 1)) (f : Fin (n + 1) × I → K)
    (hf : ∀ r, r.1 ≠ a → f r = 0) : ∑' r, f r = ∑' k, f (a, k) := by
  refine (Function.Injective.tsum_eq (g := fun k : I => (a, k)) (fun x y h => ?_) ?_).symm
  · simpa using h
  · intro r hr
    by_cases h : r.1 = a
    · exact ⟨r.2, by ext <;> simp [h]⟩
    · exact absurd (hf r h) hr

def blockDiagonalOf (M : I → I → K) : Fin (n + 1) × I → Fin (n + 1) × I → K :=
  fun r c => if r.1 = c.1 then M r.2 c.2 else 0

theorem blockDiagonalOf_isMat {M : I → I → K} (hM : isNullColMatrix M) :
    isNullColMatrix (blockDiagonalOf (n := n) M) := by
  obtain ⟨C, hC0, hC⟩ := isNullColMatrix_exists_bound hM
  refine isMat_mk C (fun r c => ?_) fun c => ?_
  · unfold blockDiagonalOf; split_ifs
    · exact hC _ _
    · simpa using hC0
  · have h1 : Tendsto (fun r : Fin (n + 1) × I => M r.2 c.2) cofinite (𝓝 0) :=
      (isNullColMatrix_tendsto_column hM c.2).comp tendsto_snd_fin_prod_cofinite
    refine squeeze_zero_norm (fun r => ?_) (tendsto_zero_iff_norm_tendsto_zero.1 h1)
    unfold blockDiagonalOf; split_ifs <;> simp

theorem blockDiagonalOf_mul (M : I → I → K) (Z : Fin (n + 1) × I → Fin (n + 1) × I → K)
    (a : Fin (n + 1)) (k : I) (c : Fin (n + 1) × I) :
    tsumMatrixMul (blockDiagonalOf M) Z (a, k) c = ∑' k', M k k' * Z (a, k') c := by
  unfold tsumMatrixMul
  rw [tsum_fin_prod_eq_tsum_row a]
  · simp [blockDiagonalOf]
  · intro r hr; simp [blockDiagonalOf, Ne.symm hr]

theorem blockDiagonalOf_mulD {M N : I → I → K} :
    tsumMatrixMul (blockDiagonalOf (n := n) M) (blockDiagonalOf N) = blockDiagonalOf (tsumMatrixMul M N) := by
  funext r c
  obtain ⟨a, k⟩ := r
  rw [blockDiagonalOf_mul]
  simp only [blockDiagonalOf, tsumMatrixMul]
  split_ifs <;> simp

theorem blockDiagonalOf_one : blockDiagonalOf (n := n) (infiniteIdentityMatrix : I → I → K) = infiniteIdentityMatrix := by
  classical
  funext r c
  simp only [blockDiagonalOf, infiniteIdentityMatrix]
  obtain ⟨a, k⟩ := r; obtain ⟨b, l⟩ := c
  by_cases h : a = b <;> by_cases h' : k = l <;> simp [h, h']

theorem blockDiagonalOf_sub (M N : I → I → K) :
    blockDiagonalOf (n := n) (M - N) = blockDiagonalOf M - blockDiagonalOf N := by
  funext r c; simp only [blockDiagonalOf, Pi.sub_apply]; split_ifs <;> simp

theorem blockDiagonalOf_norm (M : I → I → K) (hM : isNullColMatrix M) :
    matrixSupNorm (blockDiagonalOf (n := n) M) ≤ matrixSupNorm M :=
  matrixSupNorm_le_of_forall_le (matrixSupNorm_nonneg _) fun r c => by
    unfold blockDiagonalOf; split_ifs
    · exact norm_entry_le_matrixSupNorm hM _ _
    · simpa using matrixSupNorm_nonneg M

end Block

end

end AbsoluteGrothendieck.SenDataFromTilt.CharP
