import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Tilt.SumsAndProducts
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.GramBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.BoundedMatrices.MatrixAlgebra
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TateDecomposition.UnitDescent

namespace AbsoluteGrothendieck.SenDataFromTilt.Claim

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

section Tilt

variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]

omit [IsUltrametricDist Cb] [CompleteSpace Cb] in
theorem froot_smul (N : ℕ) (σ : baseGaloisGroup p) (x : Cb) :
    (iterateFrobeniusEquiv Cb p N).symm (σ • x) = σ • (iterateFrobeniusEquiv Cb p N).symm x := by
  apply (iterateFrobeniusEquiv Cb p N).injective
  rw [RingEquiv.apply_symm_apply, iterateFrobeniusEquiv_def, ← smul_pow', ← iterateFrobeniusEquiv_def,
    RingEquiv.apply_symm_apply]

theorem sharpRoot_smul (TD : CyclotomicTiltData p Cb) (N : ℕ) (σ : baseGaloisGroup p) (x : Cb) :
    sharpRoot p TD N (σ • x) = σ • sharpRoot p TD N x := by
  unfold sharpRoot
  rw [froot_smul]
  exact TD.sharp_equiv σ _

theorem sharpRoot_one (TD : CyclotomicTiltData p Cb) (N : ℕ) : sharpRoot p TD N 1 = 1 := by
  simp [sharpRoot]

theorem sharp_one_add (TD : CyclotomicTiltData p Cb) {s : Cb} (hs : ‖s‖ ≤ 1) :
    ‖TD.sharp (1 + s) - 1‖ ≤ max (p : ℝ)⁻¹ ‖s‖ := by
  have key := TD.sharp_add 1 s (by simp) hs
  rw [map_one] at key
  have e : TD.sharp (1 + s) - 1 = (TD.sharp (1 + s) - 1 - TD.sharp s) + TD.sharp s := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max key ?_)
  rw [TD.sharp_norm]

end Tilt

section Mat

variable {S : Type} [NormedCommRing S] [IsUltrametricDist S] [NormOneClass S] {I : Type}

theorem isMat_sub_one {A : I → I → S} (hA : isNullColMatrix A) : isNullColMatrix (A - infiniteIdentityMatrix) := by
  rw [sub_eq_add_neg]; exact isMat_add hA (isMat_neg isMat_one)

theorem entry_sub_le {A : I → I → S} (hA : isNullColMatrix A) (i j : I) :
    ‖A i j - infiniteIdentityMatrix i j‖ ≤ matrixSupNorm (A - infiniteIdentityMatrix) :=
  norm_entry_le_matrixSupNorm (isMat_sub_one hA) i j

theorem norm_entry_le_one_of_matrixSupNorm_sub_one_le {A : I → I → S} (hA : isNullColMatrix A) (h : matrixSupNorm (A - infiniteIdentityMatrix) ≤ 1)
    (i j : I) : ‖A i j‖ ≤ 1 := by
  have h1 := (entry_sub_le hA i j).trans h
  have h2 : ‖(infiniteIdentityMatrix : I → I → S) i j‖ ≤ 1 := by
    unfold infiniteIdentityMatrix; split_ifs <;> simp
  have e : A i j = (A i j - infiniteIdentityMatrix i j) + infiniteIdentityMatrix i j := by ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)

end Mat

section Tilt2

variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]

theorem sharpRoot_matrix_integral_near_one (TD : CyclotomicTiltData p Cb) (N : ℕ) {I : Type} [Nonempty I] {B : I → I → Cb}
    (hB : isNullColMatrix B) (hB1 : matrixSupNorm (B - infiniteIdentityMatrix) < 1) :
    isNullColMatrix (fun i j => sharpRoot p TD N (B i j)) ∧
      (∀ i j, ‖sharpRoot p TD N (B i j)‖ ≤ 1) ∧
      matrixSupNorm ((fun i j => sharpRoot p TD N (B i j)) - infiniteIdentityMatrix) < 1 := by
  have hp0 := cast_prime_pos_real p
  have hp1 := p_one_lt p
  have hBle : ∀ i j, ‖B i j‖ ≤ 1 := norm_entry_le_one_of_matrixSupNorm_sub_one_le hB hB1.le
  have hle : ∀ i j, ‖sharpRoot p TD N (B i j)‖ ≤ 1 := fun i j => sharpRoot_norm_le_one TD N (hBle i j)
  refine ⟨isMat_mk 1 hle (fun j => sharpRoot_tendsto TD N (hB.2 j)), hle, ?_⟩
  set δ0 := matrixSupNorm (B - infiniteIdentityMatrix) with hδ0
  have hδ0n : 0 ≤ δ0 := matrixSupNorm_nonneg _
  set e : ℝ := ((p : ℝ) ^ N)⁻¹ with he
  have he0 : 0 < e := by positivity
  set M := max (p : ℝ)⁻¹ (δ0 ^ e) with hM
  have hM1 : M < 1 := max_lt (inv_lt_one_of_one_lt₀ hp1) (Real.rpow_lt_one hδ0n hB1 he0)
  refine lt_of_le_of_lt (matrixSupNorm_le_of_forall_le (le_max_of_le_left (by positivity)) (fun i j => ?_)) hM1
  simp only [Pi.sub_apply]
  have hij := entry_sub_le hB i j
  by_cases h : i = j
  · subst h
    have h1 : (infiniteIdentityMatrix : I → I → ℂ_[p]) i i = 1 := if_pos rfl
    have h1' : (infiniteIdentityMatrix : I → I → Cb) i i = 1 := if_pos rfl
    rw [h1]
    rw [h1'] at hij
    set s := (iterateFrobeniusEquiv Cb p N).symm (B i i - 1) with hs
    have hsn : ‖s‖ ≤ δ0 ^ e := by
      rw [hs, norm_iterateFrobeniusEquiv_symm]; exact Real.rpow_le_rpow (norm_nonneg _) hij he0.le
    have hs1 : ‖s‖ ≤ 1 := hsn.trans (Real.rpow_le_one hδ0n hB1.le he0.le)
    have e1 : sharpRoot p TD N (B i i) = TD.sharp (1 + s) := by
      unfold sharpRoot; congr 1; rw [hs, map_sub, map_one]; ring
    rw [e1]
    exact (sharp_one_add TD hs1).trans (max_le_max le_rfl hsn)
  · have h0 : (infiniteIdentityMatrix : I → I → ℂ_[p]) i j = 0 := if_neg h
    have h0' : (infiniteIdentityMatrix : I → I → Cb) i j = 0 := if_neg h
    rw [h0, sub_zero]
    rw [h0', sub_zero] at hij
    rw [norm_sharpRoot_eq_rpow TD N (B i j)]
    exact le_max_of_le_right (Real.rpow_le_rpow (norm_nonneg _) hij he0.le)

end Tilt2

theorem exists_integral_inv_of_matrixSupNorm_sub_one_lt {I : Type} [Nonempty I] {A : I → I → ℂ_[p]} (hA : isNullColMatrix A)
    (h : matrixSupNorm (A - infiniteIdentityMatrix) < 1) :
    ∃ A' : I → I → ℂ_[p], isNullColMatrix A' ∧ tsumMatrixMul A A' = infiniteIdentityMatrix ∧ tsumMatrixMul A' A = infiniteIdentityMatrix ∧
      matrixSupNorm (A' - infiniteIdentityMatrix) < 1 ∧ ∀ i j, ‖A' i j‖ ≤ 1 := by
  let a : nullColMatrix ℂ_[p] I := ⟨A, hA⟩
  have hna : ‖a - 1‖ < 1 := by rw [nullColMatrix_norm_eq]; exact h
  have hn : ‖1 - a‖ < 1 := by rw [norm_sub_rev]; exact hna
  let u : (nullColMatrix ℂ_[p] I)ˣ := Units.oneSub (1 - a) hn
  have hu : (u : nullColMatrix ℂ_[p] I) = a := by
    simp only [u, Units.val_oneSub, sub_sub_cancel]
  have hu' : (u : nullColMatrix ℂ_[p] I) = 1 + (a - 1) := by rw [hu]; abel
  have hinv := AbsoluteGrothendieck.norm_unit_inv_le_one_of_eq_one_add u hu' hna
  set b := ((u⁻¹ : (nullColMatrix ℂ_[p] I)ˣ) : nullColMatrix ℂ_[p] I) with hb
  have hab : a * b = 1 := by rw [← hu, hb, Units.mul_inv]
  have hba : b * a = 1 := by rw [← hu, hb, Units.inv_mul]
  have hb1 : ‖b - 1‖ < 1 := by
    have e : b - 1 = b * (1 - a) := by rw [mul_sub, hba, mul_one]
    rw [e]
    calc ‖b * (1 - a)‖ ≤ ‖b‖ * ‖1 - a‖ := norm_mul_le _ _
      _ ≤ 1 * ‖1 - a‖ := by gcongr
      _ < 1 := by rw [one_mul]; exact hn
  refine ⟨b.1, b.2, ?_, ?_, ?_, fun i j => (nullColMatrix_norm_entry_le b i j).trans hinv⟩
  · have := congrArg Subtype.val hab; simpa using this
  · have := congrArg Subtype.val hba; simpa using this
  · rw [nullColMatrix_norm_eq] at hb1; simpa using hb1

end

end AbsoluteGrothendieck.SenDataFromTilt.Claim
