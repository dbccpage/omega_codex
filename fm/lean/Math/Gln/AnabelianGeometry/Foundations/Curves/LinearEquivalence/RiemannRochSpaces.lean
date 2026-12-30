import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.Defs

namespace PadicSections
namespace G

open B

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem divisor_deg_add₂ (D E : HDiv k F) : (D + E).deg = D.deg + E.deg := (degHom k F).map_add D E

theorem divisor_deg_sub₂ (D E : HDiv k F) : (D - E).deg = D.deg - E.deg := (degHom k F).map_sub D E

theorem divisor_deg_neg₂ (D : HDiv k F) : (-D).deg = -D.deg := (degHom k F).map_neg D

theorem divisor_deg_zero : (0 : HDiv k F).deg = 0 := (degHom k F).map_zero

theorem divisor_deg_zsmul₂ (n : ℤ) (D : HDiv k F) : (n • D).deg = n * D.deg := by
  have := (degHom k F).map_zsmul n D
  rw [smul_eq_mul] at this
  exact this

theorem divisor_deg_sum (s : Finset ℕ) (f : ℕ → HDiv k F) :
    (∑ c ∈ s, f c).deg = ∑ c ∈ s, (f c).deg := map_sum (degHom k F) f s

theorem inL_sub_mul_of_isDivOf {A E : HDiv k F} {h f : F} (hh : IsDivOf k F h E) (hf : InL A f) :
    InL (A - E) (f * h) := by
  intro V t ht
  have h1 := hf V t ht
  rw [map_mul, hh V t ht]
  have hne := Voc_unif_ne_zero V ht
  have e : -((A - E) V) = -(A V) + E V := by rw [Finsupp.sub_apply]; ring
  rw [e, zpow_add₀ hne]
  exact mul_le_mul' h1 le_rfl

theorem riemannRochSpace_map_mulRight {A E : HDiv k F} {h : F} (h0 : h ≠ 0) (hh : IsDivOf k F h E) :
    (LSp A).map (LinearMap.mulRight k h) = LSp (A - E) := by
  have hhi : IsDivOf k F h⁻¹ (-E) := fun V t ht => by
    rw [map_inv₀, hh V t ht, Finsupp.neg_apply, zpow_neg]
  apply le_antisymm
  · rw [LSp, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨f, hf, rfl⟩
    exact Submodule.subset_span (inL_sub_mul_of_isDivOf hh hf)
  · rw [LSp, Submodule.span_le]
    intro g hg
    refine ⟨g * h⁻¹, Submodule.subset_span ?_, ?_⟩
    · have := inL_sub_mul_of_isDivOf hhi hg
      rwa [sub_neg_eq_add, sub_add_cancel] at this
    · simp only [LinearMap.mulRight_apply]; rw [mul_assoc, inv_mul_cancel₀ h0, mul_one]

theorem exists_map_mulRight_LSp_eq_of_mem_prin {A Y : HDiv k F} (hY : Y ∈ Prin k F) :
    ∃ h : F, h ≠ 0 ∧ (LSp A).map (LinearMap.mulRight k h) = LSp (A + Y) := by
  obtain ⟨h, h0, hh⟩ := (Prin k F).neg_mem hY
  refine ⟨h, h0, ?_⟩
  rw [riemannRochSpace_map_mulRight h0 hh, sub_neg_eq_add]

theorem finrank_LSp_add_of_mem_prin {A Y : HDiv k F} (hY : Y ∈ Prin k F) :
    Module.finrank k (LSp (A + Y)) = Module.finrank k (LSp A) := by
  obtain ⟨h, h0, hm⟩ := exists_map_mulRight_LSp_eq_of_mem_prin (A := A) hY
  have hinj : Function.Injective (LinearMap.mulRight k h) := fun x y hxy => by
    simpa [LinearMap.mulRight_apply, h0] using hxy
  rw [← hm]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj (LSp A))).symm

theorem LSp_add_eq_bot_iff_of_mem_prin {A Y : HDiv k F} (hY : Y ∈ Prin k F) :
    LSp (A + Y) = ⊥ ↔ LSp A = ⊥ := by
  obtain ⟨h, h0, hm⟩ := exists_map_mulRight_LSp_eq_of_mem_prin (A := A) hY
  have hinj : Function.Injective (LinearMap.mulRight k h) := fun x y hxy => by
    simpa [LinearMap.mulRight_apply, h0] using hxy
  have := (Submodule.map_injective_of_injective hinj).eq_iff (a := LSp A) (b := ⊥)
  rw [Submodule.map_bot] at this
  rw [← hm]
  exact this

theorem deg_half_canonical_eq_genus_sub_one {BB : HDiv k F} {g : ℤ} (hg : ∀ D : HDiv k F, FiniteDimensional k (LSp D) ∧
    (Module.finrank k (LSp D) : ℤ) - Module.finrank k (LSp (2 • BB - D)) = D.deg + 1 - g) :
    BB.deg = g - 1 := by
  have := (hg BB).2
  rw [two_nsmul, add_sub_cancel_right] at this
  omega

theorem deg_eq_zero_of_mem_prin {BB : HDiv k F} (hc : IsHalfCanonicalDivisor BB) {Y : HDiv k F} (hY : Y ∈ Prin k F) :
    Y.deg = 0 := by
  obtain ⟨g, hg⟩ := hc
  have h1 := (hg Y).2
  have h0 := (hg (0 : HDiv k F)).2
  have a : Module.finrank k (LSp Y) = Module.finrank k (LSp (0 : HDiv k F)) := by
    have := finrank_LSp_add_of_mem_prin (A := 0) hY
    rwa [zero_add] at this
  have b : Module.finrank k (LSp (2 • BB - Y)) = Module.finrank k (LSp (2 • BB)) := by
    have := finrank_LSp_add_of_mem_prin (A := 2 • BB - Y) hY
    rw [sub_add_cancel] at this
    exact this.symm
  rw [divisor_deg_zero (k := k) (F := F), sub_zero] at h0
  omega

theorem riemannRochSpace_add_eq_bot_iff_sub {BB : HDiv k F} (hc : IsHalfCanonicalDivisor BB) {v : HDiv k F} (hv : v.deg = 0) :
    LSp (BB + v) = ⊥ ↔ LSp (BB - v) = ⊥ := by
  obtain ⟨g, hg⟩ := hc
  have hd := deg_half_canonical_eq_genus_sub_one hg
  have h1 := (hg (BB + v)).2
  have e : 2 • BB - (BB + v) = BB - v := by rw [two_nsmul]; abel
  rw [e, divisor_deg_add₂, hv] at h1
  have hr : Module.finrank k (LSp (BB + v)) = Module.finrank k (LSp (BB - v)) := by omega
  have := (hg (BB + v)).1
  have := (hg (BB - v)).1
  rw [← Submodule.finrank_eq_zero, ← Submodule.finrank_eq_zero, hr]

end

end G
end PadicSections
