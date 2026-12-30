import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldDescent.ExactPoleOrder

noncomputable section

open Classical

namespace PadicSections.G.LargePoleOrderExistence

open PadicSections.B PadicSections.G.DefinableFunctionsPart1 PadicSections.G.OnePlaceRiemannRochSpace PadicSections.G.ExactPoleOrder₂

variable {k Fk : Type} [Field k] [Field Fk] [Algebra k Fk] {v : HPlace k Fk} {π : Fk}

theorem deg_smul_single (hK : IsAlgClosed k) (hF : IsFunField k Fk) (o : ℤ) :
    HDiv.deg (o • Finsupp.single v (1 : ℤ) : HDiv k Fk) = o := by
  have := hK
  obtain ⟨-, -, -, -, -, hd1, -⟩ := PadicSections.V.CBaseT_base k Fk hF
  rw [single_smul, PadicSections.G.UltralimitFunctionField.divisor_deg_single₇, hd1 v]
  simp

theorem exists_pole_order_of_two_mul_genus_le (hK : IsAlgClosed k) (hF : IsFunField k Fk) {g : ℕ} (hg : IsGenus k Fk (g : ℤ))
    (hπ : IsUnif v π) {m : ℕ} (hm : 2 * g ≤ m) : ∃ f, HasExactPoleOrder v π f m := by
  by_contra hne
  push Not at hne
  have hle : LSp ((m : ℤ) • Finsupp.single v (1 : ℤ) : HDiv k Fk) ≤
      LSp (((m : ℤ) - 1) • Finsupp.single v (1 : ℤ) : HDiv k Fk) := by
    intro f hf
    by_contra hf'
    exact hne f ((ex_iff hK hF hπ f m).2 ⟨hf, hf'⟩)
  have hfd := (hg.1 (((m : ℤ) - 1) • Finsupp.single v (1 : ℤ))).1
  have h1 := Submodule.finrank_mono hle
  have r1 := PadicSections.G.UltralimitFunctionField.riemannRochLargeDegree_holds k Fk hK hF (g : ℤ) hg ((m : ℤ) • Finsupp.single v (1 : ℤ))
    (by rw [deg_smul_single hK hF]; omega)
  have r2 := PadicSections.G.UltralimitFunctionField.riemannRochLargeDegree_holds k Fk hK hF (g : ℤ) hg (((m : ℤ) - 1) • Finsupp.single v (1 : ℤ))
    (by rw [deg_smul_single hK hF]; omega)
  rw [deg_smul_single hK hF] at r1 r2
  have h2 : (Module.finrank k (LSp ((m : ℤ) • Finsupp.single v (1 : ℤ) : HDiv k Fk)) : ℤ) ≤
      Module.finrank k (LSp (((m : ℤ) - 1) • Finsupp.single v (1 : ℤ) : HDiv k Fk)) := by
    exact_mod_cast h1
  omega

theorem resid_step (hK : IsAlgClosed k) (hF : IsFunField k Fk) (hπ : IsUnif v π) {f w : Fk}
    {N : ℕ} (hf : HasExactPoleOrder v π f N) (hw : HasExactPoleOrder v π w N) :
    ∃ c : k, f - c • w ∈ LSp (((N : ℤ) - 1) • Finsupp.single v (1 : ℤ) : HDiv k Fk) := by
  have := hK
  obtain ⟨-, -, hdiv, -, -, hd1, -⟩ := PadicSections.V.CBaseT_base k Fk hF
  have hw0 := ex_ne_zero hπ hw
  have hvw0 : v.1.valuation w ≠ 0 := (Valuation.ne_zero_iff _).2 hw0
  have hy1 : v.1.valuation (f / w) = 1 := by
    rw [map_div₀, hf.2, hw.2, div_self (zpow_ne_zero _ (val_unif_ne_zero hπ))]
  have hy : f / w ∈ v.1 := (v.1.valuation_le_one_iff _).1 hy1.le
  obtain ⟨a, ha⟩ := valAt_exists (hd1 v) (f / w)
  have hlt := ha.1 hy
  refine ⟨a, (mem_L_iff _ _ _).2 ⟨fun W t ht hW => ?_, fun t ht => ?_⟩⟩
  · refine (Valuation.map_sub _ _ _).trans (max_le (hf.1 W t ht hW) ?_)
    rw [Algebra.smul_def, map_mul]
    exact mul_le_one' ((W.1.valuation_le_one_iff _).2 (W.2.1 a)) (hw.1 W t ht hW)
  · rw [unif_val_eq hπ ht]
    have he : f - a • w = w * (f / w - algebraMap k Fk a) := by
      rw [mul_sub, mul_div_cancel₀ _ hw0, Algebra.smul_def, mul_comm]
    by_cases h0 : f - a • w = 0
    · rw [h0, map_zero]; exact zero_le
    obtain ⟨E, hE⟩ := hdiv _ h0
    have hv := hE v π hπ
    have hlt2 : v.1.valuation (f - a • w) < v.1.valuation π ^ (-(N : ℤ)) := by
      rw [he, map_mul, ← hw.2]
      exact mul_lt_of_lt_one_right (zero_lt_iff.2 hvw0) hlt
    rw [hv, zpow_lt_iff hπ] at hlt2
    rw [hv, zpow_le_iff hπ]
    omega

end PadicSections.G.LargePoleOrderExistence
