import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoBlockCocycles.GroupAction
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoBlockCocycles.LinearAlgebra
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.UpperLowerBlockAlgebra
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det Matrix Finset

variable {n : ℕ} {C : Cut n} {k Γ E : Type} [Field k] [Group Γ] [AddCommGroup E] [Module k E] (X : Γ →* MatrixVectorAlgebra n k)

section cocycle
variable (y : Γ → MatrixVectorAlgebra n k × k →ₗ[k] E) (hy : ∀ g h, ∀ a ∈ hMod' C k, y (g * h) a = y g a + y h (act X g a))
include hy

theorem y_one {a : MatrixVectorAlgebra n k × k} (ha : a ∈ hMod' C k) : y 1 a = 0 := by
  have := hy 1 1 a ha
  rw [mul_one, act_one] at this
  simpa using this

theorem y_inv (g : Γ) {a : MatrixVectorAlgebra n k × k} (ha : a ∈ hMod' C k) : y g⁻¹ (act X g a) = - y g a := by
  have := hy g g⁻¹ a ha
  rw [mul_inv_cancel, y_one X y hy ha] at this
  rw [eq_neg_iff_add_eq_zero, add_comm, ← this]

theorem y_pow (γ : Γ) (hyγ : ∀ a ∈ hMod' C k, y γ a = 0) (h : Γ) (m : ℕ) {a : MatrixVectorAlgebra n k × k} (ha : a ∈ hMod' C k) :
    y (h * γ ^ m) a = y h a := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ← mul_assoc, hy _ _ a ha, ih, hyγ _ (act_mem X _ ha), add_zero]

theorem y_pow_left (γ : Γ) (hyγ : ∀ a ∈ hMod' C k, y γ a = 0) (h : Γ) (m : ℕ) {a : MatrixVectorAlgebra n k × k} (ha : a ∈ hMod' C k) :
    y (γ ^ m * h) a = y h (act X (γ ^ m) a) := by
  have hγm : ∀ m : ℕ, ∀ a ∈ hMod' C k, y (γ ^ m) a = 0 := fun m a ha => by
    rw [← one_mul (γ ^ m), y_pow X y hy γ hyγ 1 m ha, y_one X y hy ha]
  rw [hy _ _ a ha, hγm m a ha, zero_add]

end cocycle

section regular
variable (γ : Γ) (hγ : ∀ i l, i ≠ l → (X γ).y i l = 0)
  (hind : ∀ a b : Fin (n + 1) → ℕ, a ≠ b → ∏ i, (X γ).y i i ^ a i ≠ ∏ i, (X γ).y i i ^ b i)

theorem prod_single (d : Fin (n + 1) → k) (i : Fin (n + 1)) (r : ℕ) : ∏ l, d l ^ (Pi.single i r : Fin (n + 1) → ℕ) l = d i ^ r := by
  rw [Finset.prod_eq_single i (fun l _ hl => by rw [Pi.single_eq_of_ne hl, pow_zero]) (by simp), Pi.single_eq_same]

include hind in
theorem d_ne_zero (i : Fin (n + 1)) : (X γ).y i i ≠ 0 := fun h0 => by
  have := hind (Pi.single i 2) (Pi.single i 1) (fun h => by simpa using congrFun h i)
  rw [prod_single, prod_single, h0] at this
  simp at this

include hind in
theorem d_pow_ne {i j : Fin (n + 1)} (hij : i ≠ j) (r : ℕ) (hr : 0 < r) : (X γ).y i i ^ r ≠ (X γ).y j j ^ r := by
  have := hind (Pi.single i r) (Pi.single j r) (fun h => by
    have := congrFun h i; rw [Pi.single_eq_same, Pi.single_eq_of_ne hij] at this; omega)
  rwa [prod_single, prod_single] at this

include hγ in
theorem Up_γ : Up (X γ) = diagonal fun i => (X γ).y i i := by
  ext i l; rw [Up_apply, diagonal_apply]
  by_cases h : i = l
  · subst h; simp
  · rw [hγ i l h]; simp [h]

include hγ in
theorem Up_hγ (h : Γ) (m : ℕ) : Up (X (h * γ ^ m)) = Up (X h) * diagonal fun i => (X γ).y i i ^ m := by
  rw [map_mul, Up_mul, map_pow]
  congr 1
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, Up_mul, ih, Up_γ X γ hγ, diagonal_mul_diagonal]; simp [pow_succ]

include hγ hind in
theorem regular (h : Γ) : ∃ m0 : ℕ, ∀ m, m0 ≤ m → (toMat 0 (X (h * γ ^ m)).y).charpoly.Separable := by
  classical
  have hM : ∀ p : Fin (n + 1) × Fin (n + 1), ∃ M : ℕ, ∀ m, M ≤ m → p.1 ≠ p.2 →
      (X h).y p.1 p.1 * (X γ).y p.1 p.1 ^ m ≠ (X h).y p.2 p.2 * (X γ).y p.2 p.2 ^ m := by
    intro p
    by_cases hp : p.1 = p.2
    · exact ⟨0, fun _ _ h' => absurd hp h'⟩
    · obtain ⟨M, hM⟩ := eventually_ne ((X h).y p.1 p.1) ((X h).y p.2 p.2) ((X γ).y p.1 p.1) ((X γ).y p.2 p.2)
        (diag_ne_zero X h _) (d_ne_zero X γ hind _) (fun r hr => d_pow_ne X γ hind hp r hr)
      exact ⟨M, fun m hm _ => hM m hm⟩
  choose M hM using hM
  refine ⟨Finset.univ.sup M, fun m hm => ?_⟩
  have hup : (toMat 0 (X (h * γ ^ m)).y) = Up (X (h * γ ^ m)) := rfl
  have htri : (Up (X (h * γ ^ m))).IsUpperTriangular := fun i l hil => by
    rw [Up_apply, if_neg (not_le.2 (show l < i from hil))]
  rw [hup, charpoly_of_isUpperTriangular _ htri, Polynomial.separable_prod_X_sub_C_iff']
  intro i _ l _ heq
  by_contra hne
  rw [Up_hγ X γ hγ, mul_diagonal, mul_diagonal, Up_diag, Up_diag] at heq
  exact hM (i, l) m (le_trans (Finset.le_sup (Finset.mem_univ _)) hm) hne heq

end regular

end ArtinAllFieldsProofs.UpperLowerBlockAlgebra
