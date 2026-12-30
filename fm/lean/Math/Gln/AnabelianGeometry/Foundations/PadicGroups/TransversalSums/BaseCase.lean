import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicGroups.TransversalSums.Transversal

noncomputable section

open Classical

namespace PadicSections.G.TransversalSumsBaseCase

open PadicSections.G.PeriodicSumBox PadicSections.G.PadicShearMap PadicSections.G.TransversalBoxEmbedding

variable {l : ℕ} [Fact l.Prime] {r : ℕ}

theorem base (hr : 3 ≤ r) (Y Z : ℕ → Type) [∀ m, AddCommGroup (Y m)] [∀ m, Module ℤ_[l] (Y m)]
    [∀ m, AddCommGroup (Z m)] [∀ m, Module ℤ_[l] (Z m)] [∀ m, Module.Free ℤ_[l] (Z m)]
    (α : ∀ m, Multiplicative (Fin r → ℤ_[l]) →* Module.End ℤ_[l] (Y m))
    (β : ∀ m, Multiplicative (Fin r → ℤ_[l]) →* Module.End ℤ_[l] (Z m))
    (ν : ∀ m, Y m →ₗ[ℤ_[l]] Z m) (py : ∀ m M, Y M →ₗ[ℤ_[l]] Y m) (pz : ∀ m M, Z M →ₗ[ℤ_[l]] Z m)
    (uz : ∀ m M, Z m →ₗ[ℤ_[l]] Z M) (e : ∀ m, Z m →ₗ[ℤ_[l]] Z m →ₗ[ℤ_[l]] ℤ_[l])
    (W' : ∀ m, Submodule ℤ_[l] (Y m)) (W : ∀ m, Submodule ℤ_[l] (Z m))
    (hβ1 : ∀ m γ, (∃ γ₀ : Multiplicative (Fin r → ℤ_[l]), γ = γ₀ ^ l ^ m) → β m γ = 1)
    (hν : ∀ m γ, (ν m).comp (α m γ) = (β m γ).comp (ν m))
    (hνp : ∀ m M, m ≤ M → (ν m).comp (py m M) = (pz m M).comp (ν M))
    (htr : ∀ m M, m ≤ M → ∀ ℋ : Finset (Multiplicative (Fin r → ℤ_[l])),
      (∀ h ∈ ℋ, ∃ γ₀ : Multiplicative (Fin r → ℤ_[l]), h = γ₀ ^ l ^ m) →
      (∀ γ, (∃ γ₀ : Multiplicative (Fin r → ℤ_[l]), γ = γ₀ ^ l ^ m) →
        ∃! h, h ∈ ℋ ∧ ∃ γ₁ : Multiplicative (Fin r → ℤ_[l]), h⁻¹ * γ = γ₁ ^ l ^ M) →
      ∀ z, uz m M (pz m M z) = ∑ h ∈ ℋ, β M h z)
    (hnd : ∀ m z, (∀ w, e m z w = 0) → z = 0)
    (hinv : ∀ m γ z w, e m (β m γ z) (β m γ w) = e m z w)
    (hW' : ∀ m γ y, α m γ y - y ∈ W' m) (hW : ∀ m γ z, β m γ z - z ∈ W m)
    (hpy0 : ∀ m (y : Y 0), (l : ℤ_[l]) ^ m • y ∈ LinearMap.range (py 0 m))
    (huz : ∀ (m a : ℕ) (z : Z 0), (∃ w : Z m, uz 0 m z = (l : ℤ_[l]) ^ a • w) →
      ∃ w : Z 0, (l : ℤ_[l]) ^ m • z = (l : ℤ_[l]) ^ a • w)
    (hQ0 : ∀ m, ∀ w' ∈ W' m, ∀ w ∈ W m, e m (ν m w') w = 0) : ν 0 = 0 := by
  have hfix : ∀ m γ y, β m γ (ν m y) = ν m y := by
    intro m γ y
    obtain ⟨b, hbd⟩ : ∃ b, b = β m γ (ν m y) - ν m y := ⟨_, rfl⟩
    have hb : β m γ b = b := by
      have hz : ∀ z, e m (β m γ b - b) z = 0 := by
        intro z
        have h1 := hQ0 m _ (hW' m γ y) _ (hW m γ⁻¹ z)
        have hb' : ν m (α m γ y - y) = b := by
          rw [map_sub, hbd]
          congr 1
          exact LinearMap.congr_fun (hν m γ) y
        rw [hb', map_sub] at h1
        have h2 : e m b (β m γ⁻¹ z) = e m (β m γ b) z := by
          rw [← hinv m γ b (β m γ⁻¹ z)]
          congr 1
          rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
        rw [map_sub, LinearMap.sub_apply, ← h2]
        exact h1
      exact sub_eq_zero.mp (hnd m _ hz)
    have hx : β m γ (ν m y) = ν m y + b := by rw [hbd]; abel
    have hpow : ∀ n : ℕ, (β m γ ^ n) (ν m y) = ν m y + n • b := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Module.End.mul_apply, ih, map_add, map_nsmul, hb, hx, succ_nsmul]
        abel
    have h3 : (β m γ ^ (l ^ m)) (ν m y) = ν m y := by
      rw [← map_pow, hβ1 m _ ⟨γ, rfl⟩, Module.End.one_apply]
    rw [hpow, add_eq_left, ← Nat.cast_smul_eq_nsmul ℤ_[l], Nat.cast_pow] at h3
    have h4 : b = 0 := smul_cancel m (by rw [h3, smul_zero])
    rw [hx, h4, add_zero]
  refine LinearMap.ext fun y => ?_
  rw [LinearMap.zero_apply]
  refine mod_eq_zero (l := l) _ fun k => ?_
  obtain ⟨y₁, hy₁⟩ := LinearMap.mem_range.mp (hpy0 k y)
  have hu₀ : (Pi.single (⟨0, by omega⟩ : Fin r) (1 : ℤ_[l]) : Fin r → ℤ_[l]) ⟨0, by omega⟩ * 1 = 1 := by
    simp
  have hsum := htr 0 k (Nat.zero_le k) (tr 0 k (Pi.single ⟨0, by omega⟩ 1) ⟨0, by omega⟩)
    (tr_pow _ _) (tr_prop _ _ 1 hu₀ (Nat.zero_le k)) (ν k y₁)
  rw [Finset.sum_congr rfl (fun h _ => hfix k h y₁), Finset.sum_const,
    tr_card _ _ 1 hu₀ (Nat.zero_le k)] at hsum
  have hp : pz 0 k (ν k y₁) = (l : ℤ_[l]) ^ k • ν 0 y := by
    have h5 := LinearMap.congr_fun (hνp 0 k (Nat.zero_le k)) y₁
    simp only [LinearMap.comp_apply] at h5
    rw [← h5, hy₁, map_smul]
  rw [hp] at hsum
  obtain ⟨w0, hw0⟩ := huz k (k * r) _ ⟨ν k y₁, by
    rw [hsum, ← Nat.cast_smul_eq_nsmul ℤ_[l], Nat.cast_pow, Nat.cast_pow, Nat.sub_zero, ← pow_mul]⟩
  obtain ⟨N, hN⟩ : ∃ N, N = k * r := ⟨_, rfl⟩
  have h3k : 3 * k ≤ N := by rw [hN, mul_comm k r]; exact Nat.mul_le_mul_right k hr
  rw [← hN, show N = (k + k) + (k + (N - 3 * k)) by omega, pow_add, mul_smul, ← mul_smul,
    ← pow_add] at hw0
  have h6 := smul_cancel (k + k) hw0
  exact ⟨(l : ℤ_[l]) ^ (N - 3 * k) • w0, by rw [h6, pow_add, mul_smul]⟩

end PadicSections.G.TransversalSumsBaseCase
