import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.Operators.FourierRiemannSums.ChangeOfVariables
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
noncomputable section
open Matrix
namespace ArtinAllFieldsProofs.AdelicMatrixGridSums
variable {D : Type} [Fintype D] [DecidableEq D] {𝕜 : Type} [Field 𝕜]

variable (D) in
def ChV (j : ℕ) (𝕜 : Type) [Field 𝕜] (B : Matrix D D ℚ) : Prop :=
  ∀ (f : (D → ℚ) → 𝕜) (m₀ : ℕ), Good j f m₀ → ∃ m₁, Good j (fun q => f (B *ᵥ q)) m₁ ∧
    ∀ m, m₁ ≤ m → gridSum j (fun q => f (B *ᵥ q)) m = (j : 𝕜) ^ padicValRat j B.det * gridSum j f m

theorem changeOfVar_one (j : ℕ) : ChV D j 𝕜 1 := fun f m₀ hf =>
  ⟨m₀, by simpa using hf, fun m _ => by simp⟩

theorem changeOfVar_mul {j : ℕ} (hj : j.Prime) (hj𝕜 : (j : 𝕜) ≠ 0) {B₁ B₂ : Matrix D D ℚ} (h₁ : ChV D j 𝕜 B₁) (h₂ : ChV D j 𝕜 B₂)
    (d₁ : B₁.det ≠ 0) (d₂ : B₂.det ≠ 0) : ChV D j 𝕜 (B₁ * B₂) := fun f m₀ hf => by
  haveI : Fact j.Prime := ⟨hj⟩
  obtain ⟨m₁, hg, e₁⟩ := h₁ f m₀ hf
  obtain ⟨m₂, hh, e₂⟩ := h₂ _ m₁ hg
  have hfun : (fun q => f ((B₁ * B₂) *ᵥ q)) = fun q => (fun q => f (B₁ *ᵥ q)) (B₂ *ᵥ q) :=
    funext fun q => by simp [mulVec_mulVec]
  refine ⟨max m₁ m₂, ?_, fun m hm => ?_⟩
  · rw [hfun]; exact hh.mono (le_max_right _ _)
  · rw [hfun, e₂ m (le_of_max_le_right hm), e₁ m (le_of_max_le_left hm), det_mul, padicValRat.mul d₁ d₂, zpow_add₀ hj𝕜]
    ring

theorem changeOfVar_of_inv {j : ℕ} (hj : j.Prime) (hj𝕜 : (j : 𝕜) ≠ 0) {B B' : Matrix D D ℚ} (hB : ChV D j 𝕜 B) (h₁ : B * B' = 1)
    (h₂ : B' * B = 1) : ChV D j 𝕜 B' := fun f m₀ hf => by
  haveI : Fact j.Prime := ⟨hj⟩
  obtain ⟨t₁, ht₁⟩ := exists_bnd_matrix hj B
  obtain ⟨t₂, ht₂⟩ := exists_bnd_matrix hj B'
  have hg := good_comp hj hf B' B h₁ (ht₂.mono (le_max_right t₁ t₂)) (ht₁.mono (le_max_left t₁ t₂))
  obtain ⟨m₁, -, e⟩ := hB _ _ hg
  refine ⟨max m₁ (m₀ + max t₁ t₂), hg.mono (le_max_right _ _), fun m hm => ?_⟩
  have e' := e m (le_of_max_le_left hm)
  have hfun : (fun q => (fun q => f (B' *ᵥ q)) (B *ᵥ q)) = f := funext fun q => by simp [mulVec_mulVec, h₂]
  rw [hfun] at e'
  have hdd : B.det * B'.det = 1 := by rw [← det_mul, h₁, det_one]
  have hd : B.det ≠ 0 := left_ne_zero_of_mul_eq_one hdd
  have hd' : B'.det ≠ 0 := right_ne_zero_of_mul_eq_one hdd
  have hv : padicValRat j B'.det = - padicValRat j B.det := by
    have := padicValRat.mul (p := j) hd hd'
    rw [hdd, padicValRat.one] at this
    omega
  rw [e', hv, ← mul_assoc, ← zpow_add₀ hj𝕜, neg_add_cancel, zpow_zero, one_mul]

theorem gridSum_comp_equiv {j m₀ m : ℕ} {f : (D → ℚ) → 𝕜} (hf : Good j f m₀) (hm : m₀ ≤ m) (B : Matrix D D ℚ)
    (Φ : (D → Fin (j ^ (2 * m))) ≃ (D → Fin (j ^ (2 * m))))
    (hΦ : ∀ c a, JInt j m ((B *ᵥ gridPt j m fun d => (c d : ℕ)) a - gridPt j m (fun d => (Φ c d : ℕ)) a)) :
    gridSum j (fun q => f (B *ᵥ q)) m = gridSum j f m := by
  unfold gridSum
  rw [← Equiv.sum_comp Φ (fun c => (j : 𝕜) ^ (-((m : ℤ) * Fintype.card D)) * f (gridPt j m fun d => (c d : ℕ)))]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  exact hf.2 m hm _ _ (hΦ c)

theorem JInt.div_pow {j m : ℕ} (hj : j.Prime) {x : ℚ} (h : JInt j (2 * m) x) : JInt j m (x / (j : ℚ) ^ m) := by
  obtain ⟨a, b, hb, e⟩ := h
  refine ⟨a, b, hb, ?_⟩
  have hj0 : (j : ℚ) ^ m ≠ 0 := pow_ne_zero _ (by exact_mod_cast hj.ne_zero)
  rw [div_mul_eq_mul_div, e, div_eq_iff hj0, two_mul, pow_add]; ring

theorem jInt_mod {j : ℕ} (hj : j.Prime) (m A : ℕ) :
    JInt j m ((A : ℚ) / (j : ℚ) ^ m - ((A % j ^ (2 * m) : ℕ) : ℚ) / (j : ℚ) ^ m) := by
  have h := Nat.div_add_mod A (j ^ (2 * m))
  generalize A / j ^ (2 * m) = Q at h
  generalize hR : A % j ^ (2 * m) = R at h ⊢
  have hA : (A : ℚ) = (j : ℚ) ^ (2 * m) * Q + R := by exact_mod_cast h.symm
  rw [← sub_div, hA, add_sub_cancel_right]
  have := (jInt_pow_mul_int j (2 * m) hj (Q : ℤ)).div_pow hj
  simpa using this

end ArtinAllFieldsProofs.AdelicMatrixGridSums
