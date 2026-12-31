import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Matrix
namespace ArtinAllFieldsProofs.AdelicMatrixGridSums
variable {K : Type} [Field K] {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

theorem val_prod_le_one {ι : Type} (s : Finset ι) (a : ι → K) (ha : ∀ i, v (a i) ≤ 1) : v (∏ i ∈ s, a i) ≤ 1 := by
  rw [map_prod]; exact Finset.prod_le_one' fun i _ => ha i

theorem val_prod_sub_le {ι : Type} [DecidableEq ι] (s : Finset ι) (a b : ι → K) {ε : Γ} (hε : ε ≤ 1) (ha : ∀ i, v (a i) ≤ 1)
    (hab : ∀ i, v (b i - a i) ≤ ε) : v (∏ i ∈ s, b i - ∏ i ∈ s, a i) ≤ ε := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.prod_insert hk]
    have e : b k * ∏ i ∈ s, b i - a k * ∏ i ∈ s, a i = b k * (∏ i ∈ s, b i - ∏ i ∈ s, a i) + (b k - a k) * ∏ i ∈ s, a i := by ring
    rw [e]
    have hb : v (b k) ≤ 1 := by
      have : b k = a k + (b k - a k) := by ring
      rw [this]; exact (v.map_add _ _).trans (max_le (ha k) ((hab k).trans hε))
    refine (v.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul]; exact (mul_le_mul' hb ih).trans_eq (one_mul ε)
    · rw [map_mul]; exact (mul_le_mul' (hab k) (val_prod_le_one v s a ha)).trans_eq (mul_one ε)

theorem val_sign_smul {n : Type} [Fintype n] [DecidableEq n] (σ : Equiv.Perm n) (x : K) : v ((Equiv.Perm.sign σ) • x) = v x := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
  · rw [one_smul]
  · rw [Units.neg_smul, one_smul, Valuation.map_neg]

variable {n : Type} [Fintype n] [DecidableEq n]

theorem val_det_le_one (M : Matrix n n K) (hM : ∀ a b, v (M a b) ≤ 1) : v M.det ≤ 1 := by
  rw [det_apply]
  refine (v.map_sum_le fun σ _ => ?_)
  rw [val_sign_smul]
  exact val_prod_le_one v _ _ fun i => hM _ _

theorem val_det_sub_le (M Δ : Matrix n n K) {ε : Γ} (hε : ε ≤ 1) (hM : ∀ a b, v (M a b) ≤ 1) (hΔ : ∀ a b, v (Δ a b) ≤ ε) :
    v ((M + Δ).det - M.det) ≤ ε := by
  rw [det_apply, det_apply, ← Finset.sum_sub_distrib]
  refine (v.map_sum_le fun σ _ => ?_)
  rw [← smul_sub, val_sign_smul]
  exact val_prod_sub_le v _ _ _ hε (fun i => hM _ _) fun i => by simp [hΔ]

theorem val_adjugate_le_one (M : Matrix n n K) (hM : ∀ a b, v (M a b) ≤ 1) (a b : n) : v (M.adjugate a b) ≤ 1 := by
  rw [adjugate_apply]
  refine val_det_le_one v _ fun r s => ?_
  rw [updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs <;> simp
  · exact hM r s

theorem val_smul_entry (r : K) (M : Matrix n n K) (a b : n) : v ((r • M) a b) = v r * v (M a b) := by
  rw [Matrix.smul_apply, smul_eq_mul, map_mul]

theorem val_matrix_mul_le (A B : Matrix n n K) {x y : Γ} (hA : ∀ a b, v (A a b) ≤ x) (hB : ∀ a b, v (B a b) ≤ y) (a b : n) :
    v ((A * B) a b) ≤ x * y := by
  rw [Matrix.mul_apply]
  exact v.map_sum_le fun k _ => by rw [map_mul]; exact mul_le_mul' (hA _ _) (hB _ _)

theorem local_bounds (c : K) (hc0 : c ≠ 0) (hc1 : v c < 1) (ξ : Matrix n n K) (hdet : ξ.det ≠ 0) (e₀ E : ℕ)
    (hX : ∀ a b, v (ξ⁻¹ a b) * v c ^ e₀ ≤ 1) (hD : v c ^ E ≤ v ξ⁻¹.det) :
    (∀ a b, v (ξ a b) * v c ^ (e₀ * Fintype.card n + E) ≤ 1) ∧
    (v c ^ (e₀ * Fintype.card n) ≤ v ξ.det) ∧
    ∀ (δ : Matrix n n K) (m : ℕ), (∀ a b, v (δ a b) ≤ v c ^ m) →
      (e₀ * Fintype.card n + E) * Fintype.card n + e₀ * Fintype.card n + 1 ≤ m →
      v ((ξ + δ).det - ξ.det) ≤ v c * v ξ.det ∧ (ξ + δ).det ≠ 0 ∧
      ∀ a b, v (((ξ + δ)⁻¹ - ξ⁻¹) a b) * v c ^ ((e₀ * Fintype.card n + E) * Fintype.card n + e₀ * Fintype.card n + e₀) ≤ v c ^ m := by
  set N := Fintype.card n
  set B := e₀ * N + E
  set π := v c
  have hπ0 : π ≠ 0 := (map_ne_zero v).2 hc0
  have hπ1 : π ≤ 1 := hc1.le
  have hu : IsUnit ξ.det := isUnit_iff_ne_zero.2 hdet
  have hinv : ξ * ξ⁻¹ = 1 := mul_nonsing_inv ξ hu
  have hdd : ξ.det * ξ⁻¹.det = 1 := by rw [← det_mul, hinv, det_one]
  have hvdd : v ξ.det * v ξ⁻¹.det = 1 := by rw [← map_mul, hdd, map_one]
  set Z := c ^ e₀ • ξ⁻¹ with hZ
  have hZle : ∀ a b, v (Z a b) ≤ 1 := fun a b => by
    rw [hZ, val_smul_entry, map_pow, mul_comm]; exact hX a b
  have hdetZ : Z.det = c ^ (e₀ * N) * ξ⁻¹.det := by rw [hZ, det_smul, ← pow_mul, mul_comm e₀]
  have hvdetZ : v Z.det = π ^ (e₀ * N) * v ξ⁻¹.det := by rw [hdetZ, map_mul, map_pow]
  have hZ1 : v Z.det ≤ 1 := val_det_le_one v Z hZle
  have hZB : π ^ B ≤ v Z.det := by rw [hvdetZ, pow_add]; exact mul_le_mul' le_rfl hD
  have hZ0 : Z.det ≠ 0 := fun h => by
    have := hZB; rw [h, map_zero] at this
    exact pow_ne_zero B hπ0 (le_antisymm this zero_le')
  have hdetξ : π ^ (e₀ * N) ≤ v ξ.det := by
    have h1 : π ^ (e₀ * N) * v ξ⁻¹.det ≤ 1 := hvdetZ ▸ hZ1
    have h2 : v ξ⁻¹.det ≠ 0 := fun h => by rw [h, mul_zero] at hvdd; exact zero_ne_one hvdd
    calc π ^ (e₀ * N) = π ^ (e₀ * N) * v ξ⁻¹.det * v ξ.det := by rw [mul_assoc, mul_comm (v ξ⁻¹.det), hvdd, mul_one]
      _ ≤ 1 * v ξ.det := mul_le_mul' h1 le_rfl
      _ = v ξ.det := one_mul _
  have hξ : ξ = (c ^ e₀ * (Z.det)⁻¹) • Z.adjugate := by
    have h1 : ξ * Z = c ^ e₀ • (1 : Matrix n n K) := by rw [hZ, Matrix.mul_smul, hinv]
    calc ξ = ξ * ((Z.det)⁻¹ • (Z * Z.adjugate)) := by rw [mul_adjugate, smul_smul, inv_mul_cancel₀ hZ0, one_smul, mul_one]
      _ = (Z.det)⁻¹ • ((ξ * Z) * Z.adjugate) := by rw [Matrix.mul_smul, Matrix.mul_assoc]
      _ = (c ^ e₀ * (Z.det)⁻¹) • Z.adjugate := by rw [h1, Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_comm]
  have o1 : ∀ a b, v (ξ a b) * π ^ B ≤ 1 := fun a b => by
    rw [hξ, val_smul_entry, map_mul, map_inv₀, map_pow]
    have hadj := val_adjugate_le_one v Z hZle a b
    have hvZ0 : v Z.det ≠ 0 := (map_ne_zero v).2 hZ0
    calc π ^ e₀ * (v Z.det)⁻¹ * v (Z.adjugate a b) * π ^ B ≤ π ^ e₀ * (v Z.det)⁻¹ * 1 * v Z.det :=
          mul_le_mul' (mul_le_mul' le_rfl hadj) hZB
      _ = π ^ e₀ := by rw [mul_one, mul_assoc, inv_mul_cancel₀ hvZ0, mul_one]
      _ ≤ 1 := pow_le_one' hπ1 _
  refine ⟨o1, hdetξ, fun δ m hδ hm => ?_⟩
  have hΞ : ∀ a b, v ((c ^ B • ξ) a b) ≤ 1 := fun a b => by rw [val_smul_entry, map_pow, mul_comm]; exact o1 a b
  have hΔ : ∀ a b, v ((c ^ B • δ) a b) ≤ π ^ (B + m) := fun a b => by
    rw [val_smul_entry, map_pow, show π ^ (B + m) = π ^ B * π ^ m from pow_add _ _ _]; exact mul_le_mul' le_rfl (hδ a b)
  have hε : π ^ (B + m) ≤ 1 := pow_le_one' hπ1 _
  have hsub := val_det_sub_le v _ _ hε hΞ hΔ
  rw [← smul_add, det_smul, det_smul, ← mul_sub, map_mul, map_pow, map_pow, ← pow_mul] at hsub
  have o2 : v ((ξ + δ).det - ξ.det) ≤ π * v ξ.det := by
    have h1 : π ^ (B * N) * v ((ξ + δ).det - ξ.det) ≤ π ^ (B * N) * (π * π ^ (e₀ * N)) := by
      refine hsub.trans ?_
      rw [← pow_succ', ← pow_add]
      exact pow_le_pow_right_of_le_one' hπ1 (by omega)
    have h2 : v ((ξ + δ).det - ξ.det) ≤ π * π ^ (e₀ * N) :=
      (mul_le_mul_iff_right₀ (zero_lt_iff.2 (pow_ne_zero _ hπ0))).1 h1
    exact h2.trans (mul_le_mul' le_rfl hdetξ)
  have hvξ0 : v ξ.det ≠ 0 := (map_ne_zero v).2 hdet
  have hlt : v ((ξ + δ).det - ξ.det) < v ξ.det := o2.trans_lt (by
    calc π * v ξ.det < 1 * v ξ.det := mul_lt_mul_of_pos_right hc1 (zero_lt_iff.2 hvξ0)
      _ = v ξ.det := one_mul _)
  have hveq : v (ξ + δ).det = v ξ.det := Valuation.map_eq_of_sub_lt v hlt
  have hdet' : (ξ + δ).det ≠ 0 := fun h => hvξ0 (by rw [← hveq, h, map_zero])
  refine ⟨o2, hdet', fun a b => ?_⟩
  set ξ' := ξ + δ
  set Ξ' := c ^ B • ξ' with hΞ'
  have hΞ'le : ∀ a b, v (Ξ' a b) ≤ 1 := fun a b => by
    rw [hΞ', smul_add, Matrix.add_apply]
    exact (v.map_add _ _).trans (max_le (hΞ a b) ((hΔ a b).trans hε))
  have hdetΞ' : v Ξ'.det = π ^ (B * N) * v ξ.det := by rw [hΞ', det_smul, map_mul, map_pow, map_pow, ← pow_mul, hveq]
  have hΞ'0 : Ξ'.det ≠ 0 := by rw [hΞ', det_smul]; exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hc0)) hdet'
  have hinv' : ξ'⁻¹ = (c ^ B * (Ξ'.det)⁻¹) • Ξ'.adjugate := by
    refine inv_eq_right_inv ?_
    rw [Matrix.mul_smul]
    have : ξ' * Ξ'.adjugate = (c ^ B)⁻¹ • (Ξ' * Ξ'.adjugate) := by
      rw [hΞ', Matrix.smul_mul, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hc0), one_smul]
    rw [this, mul_adjugate, smul_smul, smul_smul]
    rw [show c ^ B * (Ξ'.det)⁻¹ * (c ^ B)⁻¹ * Ξ'.det = 1 by field_simp, one_smul]
  have hinvle : ∀ a b, v (ξ'⁻¹ a b) * π ^ (B * N + e₀ * N) ≤ 1 := fun a b => by
    rw [hinv', val_smul_entry, map_mul, map_inv₀, map_pow]
    have hadj := val_adjugate_le_one v Ξ' hΞ'le a b
    have hvΞ0 : v Ξ'.det ≠ 0 := (map_ne_zero v).2 hΞ'0
    have hlow : π ^ (B * N + e₀ * N) ≤ v Ξ'.det := by rw [hdetΞ', pow_add]; exact mul_le_mul' le_rfl hdetξ
    calc π ^ B * (v Ξ'.det)⁻¹ * v (Ξ'.adjugate a b) * π ^ (B * N + e₀ * N) ≤ π ^ B * (v Ξ'.det)⁻¹ * 1 * v Ξ'.det :=
          mul_le_mul' (mul_le_mul' le_rfl hadj) hlow
      _ = π ^ B := by rw [mul_one, mul_assoc, inv_mul_cancel₀ hvΞ0, mul_one]
      _ ≤ 1 := pow_le_one' hπ1 _
  have hinv'' : ξ' * ξ'⁻¹ = 1 := mul_nonsing_inv ξ' (isUnit_iff_ne_zero.2 hdet')
  have hinv''' : ξ'⁻¹ * ξ' = 1 := nonsing_inv_mul ξ' (isUnit_iff_ne_zero.2 hdet')
  have hdiff : ξ'⁻¹ - ξ⁻¹ = -(ξ'⁻¹ * δ * ξ⁻¹) := by
    have : ξ'⁻¹ - ξ⁻¹ = ξ'⁻¹ * (ξ * ξ⁻¹) - (ξ'⁻¹ * ξ') * ξ⁻¹ := by rw [hinv, hinv''', Matrix.mul_one, Matrix.one_mul]
    rw [this, show ξ' = ξ + δ from rfl, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  rw [hdiff, Matrix.neg_apply, Valuation.map_neg]
  have hT0 : π ^ ((e₀ * N + E) * N + e₀ * N + e₀) ≠ 0 := pow_ne_zero _ hπ0
  have key : ∀ k l, v (ξ'⁻¹ a l * δ l k * ξ⁻¹ k b) ≤ π ^ m * (π ^ ((e₀ * N + E) * N + e₀ * N + e₀))⁻¹ := fun k l => by
    rw [le_mul_inv_iff₀ (zero_lt_iff.2 hT0), map_mul, map_mul]
    calc v (ξ'⁻¹ a l) * v (δ l k) * v (ξ⁻¹ k b) * π ^ (B * N + e₀ * N + e₀)
        = (v (ξ'⁻¹ a l) * π ^ (B * N + e₀ * N)) * v (δ l k) * (v (ξ⁻¹ k b) * π ^ e₀) := by rw [pow_add]; ac_rfl
      _ ≤ 1 * π ^ m * 1 := mul_le_mul' (mul_le_mul' (hinvle a l) (hδ l k)) (hX k b)
      _ = π ^ m := by rw [one_mul, mul_one]
  have hs : v ((ξ'⁻¹ * δ * ξ⁻¹) a b) ≤ π ^ m * (π ^ ((e₀ * N + E) * N + e₀ * N + e₀))⁻¹ := by
    rw [Matrix.mul_apply]
    refine v.map_sum_le fun k _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    exact v.map_sum_le fun l _ => key k l
  calc v ((ξ'⁻¹ * δ * ξ⁻¹) a b) * π ^ ((e₀ * N + E) * N + e₀ * N + e₀)
      ≤ π ^ m * (π ^ ((e₀ * N + E) * N + e₀ * N + e₀))⁻¹ * π ^ ((e₀ * N + E) * N + e₀ * N + e₀) := mul_le_mul' hs le_rfl
    _ = π ^ m := by rw [mul_assoc, inv_mul_cancel₀ hT0, mul_one]

end ArtinAllFieldsProofs.AdelicMatrixGridSums
