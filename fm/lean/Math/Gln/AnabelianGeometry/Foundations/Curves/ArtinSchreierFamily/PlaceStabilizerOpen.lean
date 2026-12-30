import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Differentials.UniformizerAlmostEverywhere

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem place_eq_of_le₃ (hunif : ∀ V : HPlace k F, ∃ t : F, IsUnif V t)
    (hdiv : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D) (V W : HPlace k F)
    (h : V.1 ≤ W.1) : V = W := by
  by_contra hne
  have hne' : V.1 ≠ W.1 := fun e => hne (Subtype.ext e)
  obtain ⟨b, hbW, hbV⟩ : ∃ b, b ∈ W.1 ∧ b ∉ V.1 := by
    by_contra hc
    push Not at hc
    exact hne' (le_antisymm h fun b hb => hc b hb)
  obtain ⟨t, ht⟩ := hunif V
  obtain ⟨s, hs⟩ := hunif W
  have ht0 : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
  have hs0 : s ≠ 0 := by
    intro e; exact Voc_unif_ne_zero W hs (by rw [e, map_zero])
  have hm : ∀ a, W.1.valuation a < 1 → V.1.valuation a < 1 := by
    intro a ha
    by_contra hV
    push Not at hV
    have ha0 : a ≠ 0 := by rintro rfl; simp at hV
    have h1 : V.1.valuation a⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ hV
    have h2 : a⁻¹ ∈ W.1 := h ((V.1.valuation_le_one_iff _).1 h1)
    have h3 := (W.1.valuation_le_one_iff _).2 h2
    have h4 : W.1.valuation (a * a⁻¹) < 1 := by
      rw [map_mul]; exact (mul_le_of_le_one_right' h3).trans_lt ha
    simp [mul_inv_cancel₀ ha0] at h4
  have hb0 : b ≠ 0 := by rintro rfl; exact hbV V.1.zero_mem
  have hbv : 1 < V.1.valuation b := by
    rw [← not_le, V.1.valuation_le_one_iff]; exact hbV
  have hu : V.1.valuation b⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hbv
  have hut := ht.2 _ hu
  have hc : b⁻¹ * t⁻¹ ∈ V.1 := by
    rw [← V.1.valuation_le_one_iff, map_mul, map_inv₀ _ t]
    calc V.1.valuation b⁻¹ * (V.1.valuation t)⁻¹ ≤ V.1.valuation t * (V.1.valuation t)⁻¹ :=
          by gcongr
      _ = 1 := mul_inv_cancel₀ ht0
  have htW : t⁻¹ ∈ W.1 := by
    have e : t⁻¹ = b⁻¹ * t⁻¹ * b := by field_simp
    rw [e]; exact W.1.mul_mem _ _ (h hc) hbW
  have htW' := (W.1.valuation_le_one_iff _).2 htW
  have hlt : ∀ n : ℕ, V.1.valuation s < V.1.valuation t ^ n := by
    intro n
    have h1 : W.1.valuation (s * t⁻¹ ^ n) < 1 := by
      rw [map_mul, map_pow]
      exact (mul_le_of_le_one_right' (pow_le_one' htW' n)).trans_lt hs.1
    have h2 := hm _ h1
    have e : s = s * t⁻¹ ^ n * t ^ n := by
      have : t ≠ 0 := by rintro rfl; exact ht0 (map_zero _)
      rw [inv_pow, inv_mul_cancel_right₀ (pow_ne_zero n this)]
    rw [e, map_mul, map_pow]
    have := mul_lt_mul_of_pos_right h2 (zero_lt_iff.2 (pow_ne_zero n ht0))
    simpa using this
  obtain ⟨D, hD⟩ := hdiv s hs0
  have hsD := hD V t ht
  set γ := V.1.valuation t with hγ
  have hγ1 : γ ≤ 1 := ht.1.le
  set n := (D V).toNat
  set m := ((n : ℤ) - D V).toNat
  have hm' : ((m : ℕ) : ℤ) = (n : ℤ) - D V := Int.toNat_of_nonneg (by omega)
  have e1 : γ ^ (n : ℤ) = γ ^ (D V) * γ ^ m := by
    rw [← zpow_natCast γ m, ← zpow_add₀ ht0, hm']; congr 1; ring
  have h5 := hlt n
  rw [hsD, ← zpow_natCast, e1] at h5
  have h6 : γ ^ (D V) * γ ^ m ≤ γ ^ (D V) := mul_le_of_le_one_right' (pow_le_one' hγ1 m)
  exact absurd (h5.trans_le h6) (lt_irrefl _)

theorem exists_finset_fixing_imp_push_eq (hunif : ∀ V : HPlace k F, ∃ t : F, IsUnif V t)
    (hdiv : ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D) (V : HPlace k F) :
    ∃ T : Finset F, ∀ s : ConstantPreservingAut₃ k F, (∀ f ∈ T, s.σ f = f) → HPlace.push s V = V := by
  classical
  obtain ⟨t, ht⟩ := hunif V
  have ht0 : t ≠ 0 := by intro e; exact Voc_unif_ne_zero V ht (by rw [e, map_zero])
  have hZ := PadicSections.V.finite_places_valuation_ne_one hunif hdiv ht0
  have hf : ∀ W : HPlace k F, W ≠ V → ∃ f, f ∈ V.1 ∧ f ∉ W.1 := by
    intro W hW
    by_contra hc
    push Not at hc
    exact hW (place_eq_of_le₃ hunif hdiv V W hc).symm
  let fW : HPlace k F → F := fun W => if h : W = V then t else Classical.choose (hf W h)
  refine ⟨insert t (hZ.toFinset.image fW), fun s hs => ?_⟩
  have hst : s.σ.symm t = t := by
    rw [RingEquiv.symm_apply_eq]; exact (hs t (Finset.mem_insert_self _ _)).symm
  by_contra hW
  set W := HPlace.push s V with hWdef
  have hWZ : W ∈ hZ.toFinset := by
    rw [Set.Finite.mem_toFinset]
    show W.1.valuation t ≠ 1
    have : W.1.valuation t < W.1.valuation 1 := by
      rw [hWdef, HPlace.push_lt_iff, hst, map_one]; simpa using ht.1
    rw [map_one] at this
    exact this.ne
  have hmem : fW W ∈ insert t (hZ.toFinset.image fW) :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hWZ)
  have hfix := hs _ hmem
  have hc := Classical.choose_spec (hf W hW)
  have hfe : fW W = Classical.choose (hf W hW) := dif_neg hW
  rw [hfe] at hfix
  apply hc.2
  show Classical.choose (hf W hW) ∈ V.1.comap s.σ.symm.toRingHom
  rw [ValuationSubring.mem_comap]
  have : s.σ.symm (Classical.choose (hf W hW)) = Classical.choose (hf W hW) := by
    rw [RingEquiv.symm_apply_eq]; exact hfix.symm
  change s.σ.symm _ ∈ V.1
  rw [this]; exact hc.1

end G
end PadicSections
