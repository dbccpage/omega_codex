import Mathlib
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.Residues.PairingScalarMultiples
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace Z

open B V

theorem zpow_le_zpow_of_le_one_of_ne_zero₃ {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a : Γ} (h0 : a ≠ 0)
    (h1 : a ≤ 1) {m n : ℤ} (h : m ≤ n) : a ^ n ≤ a ^ m := by
  obtain ⟨k, hk⟩ := Int.le.dest h
  rw [← hk, zpow_add₀ h0, zpow_natCast]
  exact mul_le_of_le_one_right' (pow_le_one₀ zero_le h1)

section Gen

variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem formIn_mono₂ {D D' : HDiv K L} {ω : KaehlerDifferential K L}
    (hF : PadicSections.O.FormIn D ω) (hD : D ≤ D') : PadicSections.O.FormIn D' ω := by
  intro V t ht
  obtain ⟨h, e, v⟩ := hF V t ht
  exact ⟨h, e, v.trans (zpow_le_zpow_of_le_one_of_ne_zero₃ (Voc_unif_ne_zero V ht) ht.1.le (by
    have := hD V; omega))⟩

theorem formIn_of_mem_boundedPoleForms₂ {D : HDiv K L} {ω : KaehlerDifferential K L}
    (hω : ω ∈ PadicSections.O.BoundedPoleForms K L D) : PadicSections.O.FormIn D ω := by
  induction hω using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact fun V t _ => ⟨0, by simp, by simp⟩
  | add x y _ _ hx hy =>
    intro V t ht
    obtain ⟨a, ea, va⟩ := hx V t ht
    obtain ⟨b, eb, vb⟩ := hy V t ht
    exact ⟨a + b, by rw [ea, eb, add_smul], (V.1.valuation.map_add _ _).trans (max_le va vb)⟩
  | smul c x _ hx => exact RResPairGlue_inSmul hx c

theorem inL_of_mem_riemannRochSpace {D : HDiv K L} {f : L} (hf : f ∈ LSp D) : InL D f := by
  induction hf using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact fun V t _ => by simp
  | add x y _ _ hx hy =>
    exact fun V t ht => (V.1.valuation.map_add _ _).trans (max_le (hx V t ht) (hy V t ht))
  | smul c x _ hx =>
    intro V t ht
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 (V.2.1 c))).trans (hx V t ht)

theorem formIn_smul_iff₂ {E Df : HDiv K L} {f : L} (hf : f ≠ 0) (hd : IsDivOf K L f Df)
    {ω : KaehlerDifferential K L} : PadicSections.O.FormIn E (f • ω) ↔ PadicSections.O.FormIn (E + Df) ω := by
  constructor
  · intro H V t ht
    obtain ⟨h', e, v⟩ := H V t ht
    have h0 := Voc_unif_ne_zero V ht
    refine ⟨f⁻¹ * h', ?_, ?_⟩
    · rw [mul_smul, ← e, smul_smul, inv_mul_cancel₀ hf, one_smul]
    · rw [map_mul, map_inv₀, hd V t ht, Finsupp.add_apply]
      calc (V.1.valuation t ^ Df V)⁻¹ * V.1.valuation h' ≤
          (V.1.valuation t ^ Df V)⁻¹ * V.1.valuation t ^ (-(E V)) := by gcongr
        _ = V.1.valuation t ^ (-(E V + Df V)) := by
          rw [← zpow_neg, ← zpow_add₀ h0]; congr 1; ring
  · intro H V t ht
    obtain ⟨h, e, v⟩ := H V t ht
    have h0 := Voc_unif_ne_zero V ht
    refine ⟨f * h, ?_, ?_⟩
    · rw [e, smul_smul]
    · rw [map_mul, hd V t ht]
      rw [Finsupp.add_apply] at v
      calc V.1.valuation t ^ Df V * V.1.valuation h ≤
          V.1.valuation t ^ Df V * V.1.valuation t ^ (-(E V + Df V)) := by gcongr
        _ = V.1.valuation t ^ (-(E V)) := by
          rw [← zpow_add₀ h0]; congr 1; ring

end Gen

end Z
end PadicSections
