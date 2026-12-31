import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.PoleDivisibility

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem mem_riemannRochSpace_of_pow_mem (p : ℕ) (hp : p ≠ 0) {B : HDiv k F} {u : F}
    (h : u ^ p ∈ LSp ((p : ℤ) • B)) : u ∈ LSp B := by
  rw [mem_riemannRochSpace_iff_inL₃] at h ⊢
  intro V t ht
  have h1 := h V t ht
  rw [map_pow, Finsupp.smul_apply, smul_eq_mul, show -((p : ℤ) * B V) = (-(B V)) * (p : ℤ) by ring,
    zpow_mul, zpow_natCast] at h1
  exact (pow_le_pow_iff_left₀ zero_le zero_le hp).1 h1

theorem eq_const_of_isReducedNonspecial {g : ℕ} {B : HDiv k F} (hB : IsReducedNonspecial g B) {u : F} (hu : u ∈ LSp B) :
    ∃ c : k, u = algebraMap k F c := by
  have h1 : (1 : F) ∈ LSp B := by
    rw [mem_riemannRochSpace_iff_inL₃]
    intro V t ht
    rw [map_one, ← zpow_zero (V.1.valuation t)]
    exact valuation_uniformizer_zpow_le_of_le ht (by have := hB.1 V; simp at this; omega)
  have hne : (⟨1, h1⟩ : LSp B) ≠ 0 := fun h => one_ne_zero (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 hB.2.2.2.2 ⟨u, hu⟩
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simp only [SetLike.val_smul] at this
  rw [← this, Algebra.smul_def, mul_one]

end G
end PadicSections
