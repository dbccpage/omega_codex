import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoBlockCocycles.CocycleRelation
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.UpperLowerBlockAlgebra
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det Matrix Finset

variable {n : ℕ} {C : Cut n} {k Γ : Type} [Field k] [Group Γ] (X : Γ →* MatrixVectorAlgebra n k)

theorem a'_mul (g h : Γ) : a' C X (g * h) = a' C X g + Up (X g) * a' C X h * Up (X g⁻¹) := by
  simp only [a', _root_.mul_inv_rev, map_mul, Up_mul, upperOffBlockPart_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_mul,
    mul_assoc, smul_add]
  simp only [← mul_assoc, Up_mul_inv X, one_mul]
  abel
theorem b'_mul (g h : Γ) : b' C X (g * h) = b' C X g + Lo (X g) * b' C X h * Lo (X g⁻¹) := by
  simp only [b', _root_.mul_inv_rev, map_mul, Lo_mul, lowerOffBlockPart_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
    mul_assoc, smul_add]
  simp only [← mul_assoc, Lo_mul_inv X, one_mul]

variable (C) in
def UpperCocycleSpan : Submodule k (Mat n k) := Submodule.span k (Set.range (a' C X))
variable (C) in
def SecondCocycleSpan : Submodule k (Mat n k) := Submodule.span k (Set.range (b' C X))

theorem WP_stable (g : Γ) {Y : Mat n k} (hY : Y ∈ UpperCocycleSpan C X) : Up (X g) * Y * Up (X g⁻¹) ∈ UpperCocycleSpan C X := by
  let L : Mat n k →ₗ[k] Mat n k := LinearMap.mulLeft k (Up (X g)) ∘ₗ LinearMap.mulRight k (Up (X g⁻¹))
  have hle : UpperCocycleSpan C X ≤ (UpperCocycleSpan C X).comap L := Submodule.span_le.2 (by
    rintro _ ⟨h, rfl⟩
    show L (a' C X h) ∈ UpperCocycleSpan C X
    have e : L (a' C X h) = a' C X (g * h) - a' C X g := by
      rw [a'_mul]; simp [L, mul_assoc]
    rw [e]
    exact sub_mem (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩))
  have := hle hY
  simpa [L, mul_assoc] using this
theorem conj_mem_WM (g : Γ) {Y : Mat n k} (hY : Y ∈ SecondCocycleSpan C X) : Lo (X g) * Y * Lo (X g⁻¹) ∈ SecondCocycleSpan C X := by
  let L : Mat n k →ₗ[k] Mat n k := LinearMap.mulLeft k (Lo (X g)) ∘ₗ LinearMap.mulRight k (Lo (X g⁻¹))
  have hle : SecondCocycleSpan C X ≤ (SecondCocycleSpan C X).comap L := Submodule.span_le.2 (by
    rintro _ ⟨h, rfl⟩
    show L (b' C X h) ∈ SecondCocycleSpan C X
    have e : L (b' C X h) = b' C X (g * h) - b' C X g := by
      rw [b'_mul]; simp [L, mul_assoc]
    rw [e]
    exact sub_mem (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩))
  have := hle hY
  simpa [L, mul_assoc] using this

variable (γ : Γ) (hγ : ∀ i l, i ≠ l → (X γ).y i l = 0)
  (hind : ∀ a b : Fin (n + 1) → ℕ, a ≠ b → ∏ i, (X γ).y i i ^ a i ≠ ∏ i, (X γ).y i i ^ b i)
include hγ hind

theorem conj_γ_Up (Y : Mat n k) : Up (X γ⁻¹) * Y * Up (X γ⁻¹⁻¹) =
    of fun i l => (X γ).y l l / (X γ).y i i * Y i l := by
  have h1 := Up_γm_inv X γ hγ hind 1
  have h2 := Up_γm X γ hγ 1
  simp only [pow_one] at h1 h2
  rw [inv_inv, h1, h2]
  ext i l; rw [diag_conj_apply, of_apply]; ring
theorem conj_γ_Lo (Y : Mat n k) : Lo (X γ⁻¹) * Y * Lo (X γ⁻¹⁻¹) =
    of fun i l => (X γ).y l l / (X γ).y i i * Y i l := by
  have h1 := Lo_γm_inv X γ hγ hind 1
  have h2 := Lo_γm X γ hγ 1
  simp only [pow_one] at h1 h2
  rw [inv_inv, h1, h2]
  ext i l; rw [diag_conj_apply, of_apply]; ring

omit hγ in
theorem ratio_inj {p q : Fin (n + 1) × Fin (n + 1)} (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2)
    (h : (X γ).y p.2 p.2 / (X γ).y p.1 p.1 = (X γ).y q.2 q.2 / (X γ).y q.1 q.1) : p = q := by
  classical
  have hd := d_ne_zero X γ hind
  have h' : (X γ).y p.2 p.2 * (X γ).y q.1 q.1 = (X γ).y q.2 q.2 * (X γ).y p.1 p.1 := by
    rw [div_eq_div_iff (hd _) (hd _)] at h; exact h
  let a : Fin (n + 1) → ℕ := Pi.single p.2 1 + Pi.single q.1 1
  let b : Fin (n + 1) → ℕ := Pi.single q.2 1 + Pi.single p.1 1
  have hab : a = b := by
    by_contra hne
    apply hind a b hne
    simp only [a, b, Pi.add_apply, pow_add, Finset.prod_mul_distrib, prod_single, pow_one]
    exact h'
  have e1 := congrFun hab p.2
  have e2 := congrFun hab q.1
  simp only [a, b, Pi.add_apply, Pi.single_apply] at e1 e2
  have hp2 : p.2 = q.2 := by
    by_contra hne
    have h0 : (if p.2 = p.1 then 1 else 0 : ℕ) = 0 := if_neg (Ne.symm hp)
    rw [if_true, if_neg hne, h0] at e1
    split_ifs at e1 <;> omega
  have hq1 : q.1 = p.1 := by
    by_contra hne
    have h0 : (if q.1 = q.2 then 1 else 0 : ℕ) = 0 := if_neg hq
    rw [if_true, if_neg hne, h0] at e2
    split_ifs at e2 <;> omega
  exact Prod.ext hq1.symm hp2

end ArtinAllFieldsProofs.UpperLowerBlockAlgebra
