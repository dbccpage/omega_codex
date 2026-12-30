import Mathlib

set_option autoImplicit false
noncomputable section
namespace AbelianUniformBounds.P.TateGaloisTorsionMatrix
open Matrix

variable {ι κ C D : Type} [Group C] [Group D] {n : ℕ+}

theorem map_one_of_mul_on_torsion {φ : C → D}
    (hφ : ∀ P Q : C, P ^ (n : ℕ) = 1 → Q ^ (n : ℕ) = 1 → φ (P * Q) = φ P * φ Q) : φ 1 = 1 :=
  mul_left_cancel ((hφ 1 1 (one_pow _) (one_pow _)).symm.trans (by rw [one_mul, mul_one]))

theorem map_pow_of_mul_on_torsion {φ : C → D}
    (hφ : ∀ P Q : C, P ^ (n : ℕ) = 1 → Q ^ (n : ℕ) = 1 → φ (P * Q) = φ P * φ Q)
    {P : C} (hP : P ^ (n : ℕ) = 1) : ∀ k : ℕ, φ (P ^ k) = φ P ^ k
  | 0 => by rw [pow_zero, pow_zero, map_one_of_mul_on_torsion hφ]
  | k + 1 => by
    rw [pow_succ, pow_succ, hφ _ _ (by rw [← pow_mul, mul_comm, pow_mul, hP, one_pow]) hP, map_pow_of_mul_on_torsion hφ hP k]

theorem exists_matrix_zmod_of_mul_on_torsion [Fintype ι] [DecidableEq ι] [Fintype κ]
    (t : Multiplicative (ι → ZMod n) →* C) (t' : Multiplicative (κ → ZMod n) →* D)
    (ht : ∀ P, P ∈ t.range ↔ P ^ (n : ℕ) = 1)
    (ht' : Function.Injective t') (ht'r : ∀ P, P ∈ t'.range ↔ P ^ (n : ℕ) = 1) {φ : C → D}
    (hφ : ∀ P Q : C, P ^ (n : ℕ) = 1 → Q ^ (n : ℕ) = 1 → φ (P * Q) = φ P * φ Q) :
    ∃ M : Matrix κ ι (ZMod n), ∀ p,
      φ (t (Multiplicative.ofAdd p)) = t' (Multiplicative.ofAdd (M *ᵥ p)) := by
  have htor : ∀ p, t (Multiplicative.ofAdd p) ^ (n : ℕ) = 1 :=
    fun p => (ht _).1 (MonoidHom.mem_range.2 ⟨_, rfl⟩)
  have hex : ∀ p : ι → ZMod n, ∃ q : κ → ZMod n,
      t' (Multiplicative.ofAdd q) = φ (t (Multiplicative.ofAdd p)) := by
    intro p
    obtain ⟨y, hy⟩ := MonoidHom.mem_range.1 ((ht'r _).2
      ((map_pow_of_mul_on_torsion hφ (htor p) n).symm.trans (by rw [htor p, map_one_of_mul_on_torsion hφ])))
    exact ⟨Multiplicative.toAdd y, hy⟩
  choose g hg using hex
  have hadd : ∀ p q, g (p + q) = g p + g q := by
    intro p q
    have h : t' (Multiplicative.ofAdd (g (p + q))) = t' (Multiplicative.ofAdd (g p + g q)) := by
      rw [hg, ofAdd_add, map_mul, hφ _ _ (htor p) (htor q), ofAdd_add, map_mul, hg, hg]
    exact Multiplicative.ofAdd.injective (ht' h)
  refine ⟨LinearMap.toMatrix' (AddMonoidHom.toZModLinearMap (n : ℕ) (AddMonoidHom.mk' g hadd)),
    fun p => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  exact (hg p).symm

theorem matrix_zmod_ext_of_injective {μ : Type} [Fintype μ] (t' : Multiplicative (κ → ZMod n) →* D)
    (ht' : Function.Injective t') {M M' : Matrix κ μ (ZMod n)}
    (h : ∀ p, t' (Multiplicative.ofAdd (M *ᵥ p)) = t' (Multiplicative.ofAdd (M' *ᵥ p))) : M = M' :=
  Matrix.ext_iff_mulVec.2 fun v => Multiplicative.ofAdd.injective (ht' (h v))

end AbelianUniformBounds.P.TateGaloisTorsionMatrix
