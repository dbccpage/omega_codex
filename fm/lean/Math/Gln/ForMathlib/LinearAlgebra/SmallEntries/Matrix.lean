import Gln.ForMathlib.LinearAlgebra.SmallEntries.EntryBound
import Gln.ForMathlib.LinearAlgebra.Determinant.MaximalMinors
import Gln.ForMathlib.LinearAlgebra.Integral.IntegerMatrix
import Gln.ForMathlib.LinearAlgebra.Rank.Basic
import Gln.ForMathlib.LinearAlgebra.Determinant.Bounds
import Gln.ForMathlib.Elimination.DegreeHeightBounds

theorem Int.natAbs_le_iff_abs_cast_le {a : ℤ} {b : ℕ} : a.natAbs ≤ b ↔ |(a : ℝ)| ≤ b := by
  rw [← Nat.cast_le (α := ℝ), Nat.cast_natAbs, Int.cast_abs]

namespace Matrix

variable {ι : Type*} [Fintype ι] {σ : GrowthScale} {s : ℕ}

theorem exists_finset_natAbs_le (ι : Type*) [Fintype ι] (b : ℕ) :
    ∃ T : Finset (Matrix ι ι ℤ), T.card = (2 * b + 1) ^ Fintype.card ι ^ 2 ∧
      ∀ A : Matrix ι ι ℤ, (∀ i j, (A i j).natAbs ≤ b) → A ∈ T := by
  classical
  let I : Finset ℤ := Finset.Icc (-b) b
  have card_entries : I.card = 2 * b + 1 := by grind [Int.card_Icc]
  refine ⟨(Fintype.piFinset fun _ ↦ Fintype.piFinset fun _ ↦ I).map of.toEmbedding,
    by simp [card_entries, sq, pow_mul], fun A small ↦ Finset.mem_map_equiv.2 ?_⟩
  simp only [Fintype.mem_piFinset, I, Finset.mem_Icc, of_symm_apply, ← abs_le]
  exact fun i j ↦ by simpa using Int.ofNat_le.2 (small i j)

theorem exists_finset_card_le_forall_mem_of_abs_le (card : Fintype.card ι ≤ σ.dim s) :
    ∃ T : Finset (Matrix ι ι ℤ), T.card ≤ σ (s + 4) ∧
      ∀ A : Matrix ι ι ℤ, (∀ i j, (|A i j| : ℝ) ≤ σ s) → A ∈ T := by
  obtain ⟨T, card_eq, mem⟩ := exists_finset_natAbs_le ι (σ s)
  refine ⟨T, ?_, by simpa only [Int.natAbs_le_iff_abs_cast_le] using mem⟩
  calc T.card = ((2 * σ s + 1) ^ Fintype.card ι) ^ Fintype.card ι := by rw [card_eq, sq, pow_mul]
    _ ≤ σ (s + 4) := by small

variable [DecidableEq ι]

theorem _root_.GrowthScale.abs_det_le {A : Matrix ι ι ℝ} (card_le : Fintype.card ι ≤ σ.dim s)
    (hA : ∀ i j, |A i j| ≤ σ s) : |A.det| ≤ σ (s + 2) :=
  calc |A.det| ≤ ((Fintype.card ι).factorial * σ s ^ Fintype.card ι : ℕ) := by
        simpa using det_le (abv := AbsoluteValue.abs) hA
    _ ≤ σ (s + 2) := σ.cast_le (by small)

theorem _root_.GrowthScale.natAbs_det_le {A : Matrix ι ι ℤ} (card : Fintype.card ι ≤ σ.dim s)
    (small : ∀ i j, (|A i j| : ℝ) ≤ σ s) : A.det.natAbs ≤ σ (s + 2) := by
  rw [Int.natAbs_le_iff_abs_cast_le, Int.cast_det]
  exact σ.abs_det_le card small

theorem _root_.GrowthScale.abs_adjugate_le {A : Matrix ι ι ℝ} (card_le : Fintype.card ι ≤ σ.dim s)
    (hA : ∀ i j, |A i j| ≤ σ s) (i j : ι) : |A.adjugate i j| ≤ σ (s + 2) := by
  rw [adjugate_apply]
  refine σ.abs_det_le card_le fun k l => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs <;> simp [hA, σ.one_le]

theorem abs_inv_apply_le_growthScale {A : Matrix ι ι ℝ} (card_le : Fintype.card ι ≤ σ.dim s)
    (hA : ∀ i j, |A i j| ≤ σ s) (one_le_det : 1 ≤ |A.det|) (i j : ι) :
    |A⁻¹ i j| ≤ σ (s + 2) :=
  calc |A⁻¹ i j| = |A.adjugate i j| / |A.det| := by simp [inv_def, abs_mul, div_eq_inv_mul]
    _ ≤ |A.adjugate i j| := div_le_self (abs_nonneg _) one_le_det
    _ ≤ σ (s + 2) := σ.abs_adjugate_le card_le hA i j

omit [DecidableEq ι]

open Submodule

theorem _root_.LinearMap.BilinForm.exists_mem_span_apply_eq_zero {M : Type*} [AddCommGroup M]
    [Module.Finite ℤ M] (β : LinearMap.BilinForm ℤ M) {Y : Set M}
    (rank_le : Module.finrank ℤ M ≤ σ.dim s) (small : ∀ a ∈ Y, ∀ b ∈ Y, (β a b).natAbs ≤ σ s)
    (regular : ∀ z ∈ span ℤ Y, (∀ a ∈ Y, β a z = 0) → z = 0) :
    ∃ N ∈ Set.Icc 1 (σ (s + 2)), ∀ x, ∃ u ∈ span ℤ Y, ∀ a ∈ Y, β a (N • x - u) = 0 := by
  classical
  obtain ⟨I, independent, maximal⟩ := exists_maximal_linearIndepOn ℤ ((↑) : Y → M)
  have := independent.finite
  have := Fintype.ofFinite I
  have all {z} (zero : ∀ k : I, β k z = 0) (a) (ha : a ∈ Y) : β a z = 0 := by
    have le : span ℤ ((↑) '' I) ≤ (β.flip z).ker :=
      span_le.2 (Set.forall_mem_image.2 fun b hb ↦ zero ⟨b, hb⟩)
    by_cases mem : ⟨a, ha⟩ ∈ I
    · exact zero ⟨_, mem⟩
    · obtain ⟨c, ne, multiple⟩ := maximal _ mem
      simpa [ne] using le multiple
  let G := of fun k l : I ↦ β k l
  have mem (c : I → ℤ) : ∑ l, c l • (l : M) ∈ span ℤ Y :=
    sum_mem fun l _ ↦ smul_mem _ _ (subset_span l.1.2)
  have value (c) (k : I) : β k (∑ l : I, c l • l) = (G *ᵥ c) k := by
    simp [G, mulVec, dotProduct, mul_comm]
  have det_ne : G.det ≠ 0 := mt exists_mulVec_eq_zero_iff.2 fun ⟨c, ne, eq⟩ ↦ by
    have sum_eq := regular _ (mem c) (all fun k ↦ (value c k).trans (congrFun eq k))
    exact ne (funext (Fintype.linearIndependent_iff.1 independent c sum_eq))
  have det_le : G.det.natAbs ≤ σ (s + 2) :=
    σ.natAbs_det_le (independent.fintype_card_le_finrank.trans rank_le) fun k l ↦
      Int.natAbs_le_iff_abs_cast_le.1 (small _ k.1.2 _ l.1.2)
  refine ⟨_, ⟨Int.natAbs_pos.2 det_ne, det_le⟩, fun x ↦
    ⟨_, mem (G.det.sign • G.adjugate *ᵥ (β · x)), all fun k ↦ ?_⟩⟩
  rw [map_sub, value, mulVec_smul, mulVec_mulVec, mul_adjugate]
  simp [← mul_assoc]

end Matrix
