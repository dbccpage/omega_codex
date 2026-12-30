import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionDegree.PoleDivisor
import Gln.AnabelianGeometry.Foundations.Curves.GenusConstantExtension.NoPolesConstant
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma
import Gln.AnabelianGeometry.Foundations.Curves.FunctionDegree.EffectiveDivisors
import Gln.AnabelianGeometry.Foundations.Ordinarity.NonHyperelliptic.RiemannRochBound

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open PadicSections.B

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem coeff_le_deg_of_effective₂ (hdeg : ∀ V : HPlace K F, V.deg = 1) {E : HDiv K F} (hE : ∀ V, 0 ≤ E V)
    (V : HPlace K F) : E V ≤ E.deg := by
  classical
  have h := divisor_deg_mono₂ (Y := Finsupp.single V (E V)) (Z := E) (fun W => by
    rw [Finsupp.single_apply]; split_ifs with h
    · rw [h]
    · exact hE W)
  rwa [PadicSections.V.CPMove_deg_single, hdeg V, Nat.cast_one, mul_one] at h

theorem inL_zero_of_poles {f : F} {E : HDiv K F} (hE : IsDivOf K F f E)
    (hz : ∀ V, poleDiv E V = 0) : InL (0 : HDiv K F) f := by
  intro V t ht
  rw [hE V t ht, Finsupp.zero_apply, neg_zero, zpow_le_zpow_iff_ge_of_lt_one (Voc_unif_ne_zero V ht) ht.1]
  have := hz V
  rw [poleDiv_apply_eq_max_zero_neg] at this
  have := le_max_right 0 (-E V)
  omega

theorem degreeGrowth_U3c (g : ℤ) : U3c K F g := by
  classical
  intro hK hF hg
  obtain ⟨⟨g0, hg0⟩, -, hdiv, hl0, hinf, hdeg1, -⟩ := PadicSections.V.CBaseT_base K F hF
  have hgg : g = g0 := PadicSections.O.isGenus_unique₁₅ hg hg0
  have hgn : 0 ≤ g := by rw [hgg]; exact Int.natCast_nonneg _
  obtain ⟨P⟩ : Nonempty (HPlace K F) := by
    have := hinf; exact inferInstance
  have hX0 : ∀ V, 0 ≤ (Finsupp.single P (g + 1) : HDiv K F) V := fun V => by
    rw [Finsupp.single_apply]; split_ifs <;> omega
  have hdX : HDiv.deg (Finsupp.single P (g + 1) : HDiv K F) = g + 1 := by
    rw [PadicSections.V.CPMove_deg_single, hdeg1 P, Nat.cast_one, mul_one]
  have hlX := (hg.1 (Finsupp.single P (g + 1))).2
  rw [hdX] at hlX
  have hle : LSp (0 : HDiv K F) ≤ LSp (Finsupp.single P (g + 1)) :=
    riemannRochSpace_mono_divisor fun V => by simpa using hX0 V
  have hlt : LSp (0 : HDiv K F) < LSp (Finsupp.single P (g + 1)) :=
    lt_of_le_of_ne hle fun h => by rw [h] at hl0; omega
  obtain ⟨f, hfX, hf0⟩ := SetLike.exists_of_lt hlt
  have hfne : f ≠ 0 := fun h => hf0 (h ▸ zero_mem _)
  obtain ⟨E, hE⟩ := hdiv f hfne
  refine ⟨f, poleDiv E, hfne, ⟨E, hE, rfl⟩, ?_, ?_⟩
  · by_cases hz : ∀ V, poleDiv E V = 0
    · exact absurd ((PadicSections.V.CPMove_mem _ _).2 (inL_zero_of_poles hE hz)) hf0
    · push Not at hz
      obtain ⟨V, hV⟩ := hz
      have h1 := coeff_le_deg_of_effective₂ hdeg1 (poleDiv_nonneg E) V
      have h2 := poleDiv_nonneg E V
      omega
  · rw [← hdX]
    refine divisor_deg_mono₂ fun V => ?_
    rw [PadicSections.V.CPMove_mem] at hfX
    obtain ⟨t, ht⟩ := (PadicSections.V.CBaseT_base K F hF).2.1 V
    have h := hfX V t ht
    rw [hE V t ht, zpow_le_zpow_iff_ge_of_lt_one (Voc_unif_ne_zero V ht) ht.1] at h
    rw [poleDiv_apply_eq_max_zero_neg]
    exact max_le (hX0 V) (by omega)

end UltralimitFunctionField
end G
end PadicSections
