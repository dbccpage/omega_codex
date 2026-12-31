import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.ArithmeticForms.DerivationMaps

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.ArithmeticForms₂

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] {K : Type} [NontriviallyNormedField K]
  [IsUltrametricDist K] {iK : K →+* ℂ_[p]} {d : ℕ}

variable (B : ho_Dat p CC K iK d) [CharZero K]
  (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH]
  (D : Fin (ho_S B HH).g → CC → CC) (hD : isLogDerivations (ho_S B HH) D) (k : Fin (d + 1))

theorem ho_δ1_one : ho_δ1 B HH D hD k 1 = 0 := by
  have h := ho_δ1_mul B HH D hD k 1 1
  simp only [mul_one, map_one, one_mul] at h
  linear_combination -h

theorem ho_δ2_one : ho_δ2 B k 1 = 0 := by
  have h := ho_δ2_mul B k 1 1
  simp only [mul_one, map_one, one_mul] at h
  linear_combination -h

def ho_T : Subfield (GaussCompletion K d) where
  carrier := {f | ho_δ1 B HH D hD k f = ho_δ2 B k f}
  mul_mem' {f g} hf hg := by
    simp only [Set.mem_setOf_eq] at hf hg ⊢
    rw [ho_δ1_mul, ho_δ2_mul, hf, hg]
  one_mem' := by
    simp only [Set.mem_setOf_eq]
    rw [ho_δ1_one, ho_δ2_one]
  add_mem' {f g} hf hg := by
    simp only [Set.mem_setOf_eq] at hf hg ⊢
    rw [map_add, map_add, hf, hg]
  zero_mem' := by
    simp only [Set.mem_setOf_eq, map_zero]
  neg_mem' {f} hf := by
    simp only [Set.mem_setOf_eq] at hf ⊢
    rw [map_neg, map_neg, hf]
  inv_mem' f hf := by
    simp only [Set.mem_setOf_eq] at hf ⊢
    by_cases hf0 : f = 0
    · rw [hf0, inv_zero, map_zero, map_zero]
    have hι0 : B.ι f ≠ 0 := (_root_.map_ne_zero _).2 hf0
    have h1 := ho_δ1_mul B HH D hD k f f⁻¹
    have h2 := ho_δ2_mul B k f f⁻¹
    rw [mul_inv_cancel₀ hf0, ho_δ1_one, hf] at h1
    rw [mul_inv_cancel₀ hf0, ho_δ2_one] at h2
    have h3 : B.ι f * (ho_δ1 B HH D hD k f⁻¹ - ho_δ2 B k f⁻¹) = 0 := by
      linear_combination h2 - h1
    have h4 := (mul_eq_zero.1 h3).resolve_left hι0
    linear_combination h4

theorem ho_T_all (f : GaussCompletion K d) : f ∈ ho_T B HH D hD k := by
  have hcl : IsClosed (ho_T B HH D hD k : Set (GaussCompletion K d)) :=
    isClosed_eq (ho_δ1_cont B HH D hD k) (ho_δ2_cont B k)
  have hle : Subfield.closure (Set.range (gaussCompletionConst K d) ∪ Set.range (gaussCompletionVar K d)) ≤
      ho_T B HH D hD k := by
    rw [Subfield.closure_le]
    rintro z (⟨c, rfl⟩ | ⟨i, rfl⟩)
    · show D _ (B.ι (gaussCompletionConst K d c)) = B.S0.y _ * B.ι (completedPartialDerivation k _)
      rw [completedPartialDerivation_apply, gaussCompletionPderiv_κ, map_zero, mul_zero, B.ι_κ]
      exact (hD _).2.2.2.1 _ ((B.gaussEmbeddingRange _).2 ⟨_, rfl⟩)
    · show D (extensionSettingIndex B HH k) (B.ι (gaussCompletionVar K d i)) = B.S0.y _ * B.ι (completedPartialDerivation k _)
      rw [completedPartialDerivation_apply, gaussCompletionPderiv_th, B.ι_θ]
      show D (extensionSettingIndex B HH k) ((ho_S B HH).y (extensionSettingIndex B HH i)) = _
      rw [(hD _).2.2.2.2.1]
      by_cases hik : i = k
      · subst hik
        rw [if_pos rfl, if_pos rfl, map_one, mul_one]
        rfl
      · have hne : extensionSettingIndex B HH k ≠ extensionSettingIndex B HH i := by
          intro h
          apply hik
          apply Fin.ext
          exact (congrArg Fin.val h).symm
        rw [if_neg hne, if_neg hik, map_zero, mul_zero]
  have h := closure_minimal hle hcl
  rw [ho_gen_dense] at h
  exact h (Set.mem_univ f)

include hD in
theorem ho_G2 (f : GaussCompletion K d) :
    D (extensionSettingIndex B HH k) (B.ι f) =
      B.S0.y (Fin.cast B.hg.symm k) * B.ι (gaussCompletionPderiv K d k f) :=
  ho_T_all B HH D hD k f

end AbsoluteGrothendieck.GaussFieldAbelConverse.ArithmeticForms₂

end
