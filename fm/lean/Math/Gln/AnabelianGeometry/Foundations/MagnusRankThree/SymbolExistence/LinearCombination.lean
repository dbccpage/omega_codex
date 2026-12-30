import Gln.AnabelianGeometry.Foundations.MagnusRankThree.SymbolExistence.AbelianisationPowers

namespace PadicSections
namespace MagnusRankThree

open PadicSections.MagnusFiltration

theorem exists_map_eq_one_add_mk_sum_smul_generator {p : ℕ} [Fact p.Prime] {g w n : ℕ} (hn : n ≤ w * 2) {F : Type} [Group F]
    (x : SL g → F) (ab : F → (SL g → ℤ_[p])) (hab : ∀ a b, ab (a * b) = ab a + ab b)
    (hx : ∀ i, ab (x i) = Pi.single i 1) (c : SL g → ℕ) (s : Finset (SL g)) :
    ∃ f0 : F, ab f0 = ∑ i ∈ s, (c i : ℤ_[p]) • Pi.single i 1 ∧
      ∀ φ : F →* (SurfaceWordRing p g w n)ˣ,
        (∀ i, ((φ (x i) : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) = 1 + SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i)) →
        ((φ f0 : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) =
          1 + SurfaceWordRing.mk p g w n (∑ i ∈ s, (c i : ℤ) • FreeAlgebra.ι ℤ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, ?_, ?_⟩
    · have := hab 1 1
      simp only [mul_one] at this
      simpa using (add_eq_left.mp this.symm)
    · intro φ _
      simp
  | insert j s hj ih =>
    obtain ⟨f0, h1, h2⟩ := ih
    refine ⟨x j ^ c j * f0, ?_, ?_⟩
    · rw [hab, map_pow_eq_natCast_smul_of_additive ab hab, h1, hx, Finset.sum_insert hj]
    · intro φ hφ
      rw [map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val, hφ, h2 φ hφ,
        one_add_pow_of_mul_self_eq_zero₃ _ (surfaceRing_iota_mul_iota_eq_zero p g w n hn j j), Finset.sum_insert hj, map_add]
      have hz : SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ j) *
          SurfaceWordRing.mk p g w n (∑ i ∈ s, (c i : ℤ) • FreeAlgebra.ι ℤ i) = 0 := by
        simp only [map_sum, Finset.mul_sum, zsmul_eq_mul, Int.cast_natCast]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_mul, map_natCast, ← mul_assoc, ← Nat.cast_comm, mul_assoc, surfaceRing_iota_mul_iota_eq_zero p g w n hn,
          mul_zero]
      rw [map_zsmul, zsmul_eq_mul, Int.cast_natCast]
      rw [add_mul, one_mul, mul_add, mul_one, mul_assoc, hz, mul_zero, add_zero]
      abel

end MagnusRankThree
end PadicSections
