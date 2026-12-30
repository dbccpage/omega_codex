import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.Statements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.ClassicalTheorems
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.RiemannRochSpaces
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticRiemannRoch.DimensionDrop

universe u

namespace PadicSections
namespace O
open PadicSections.B

theorem regularOff_separates_places₂ (q : ℕ) (iB : PadicSections.V.CurveBasicProperties.{u}) (iR : PadicSections.V.RiemannRochAlgClosed.{u})
    (iDP : PadicSections.V.PrincipalDivisorDegreeZero₄.{u}) : RegularFunctionsSeparatePlaces₂.{u} q := by
  intro k F _ _ _ _ _ _ _ hFF g hg hg2 _ _ S hS hS0 V W hSV hSW hVW
  obtain ⟨_, hU, hDiv, hL0, _, hdeg, _⟩ := iB k F hFF
  have hgn : ((g.toNat : ℕ) : ℤ) = g := Int.toNat_of_nonneg (by omega)
  have hgN : IsGenus k F ((g.toNat : ℕ) : ℤ) := by rw [hgn]; exact hg
  obtain ⟨Kd, hRR⟩ := iR k F hFF g.toNat hgN
  have hvan : ∀ E : HDiv k F, HDiv.deg E < 0 → Module.finrank k (LSp E) = 0 := by
    intro E hE
    have hbot : LSp E = ⊥ := by
      rw [LSp, Submodule.span_eq_bot]
      intro f hf
      by_contra hf0
      obtain ⟨P, hP⟩ := hDiv f hf0
      have h1 := PadicSections.V.le_of_InL hU hP hf
      have h2 : 0 ≤ HDiv.deg (P + E) := by
        unfold HDiv.deg Finsupp.sum
        apply Finset.sum_nonneg
        intro X _
        dsimp only
        rw [hdeg X]
        simpa using h1 X
      rw [PadicSections.K.RiemannRochDimensionChain.deg_add, iDP k F hFF P ⟨f, hf0, hP⟩] at h2
      omega
    rw [hbot]
    exact finrank_bot k F
  have hdeg0 : HDiv.deg (0 : HDiv k F) = 0 := (degHom k F).map_zero
  have hK0 := hRR 0
  have hKK := hRR Kd
  rw [sub_zero, hdeg0, hL0] at hK0
  rw [sub_self, hL0] at hKK
  have hdK : HDiv.deg Kd = 2 * g - 2 := by push_cast at hK0 hKK; omega
  obtain ⟨U0, hU0⟩ : ∃ U0, S U0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hS0 (Finsupp.ext fun X => by simpa using h X)
  have hdS : 1 ≤ HDiv.deg S := by
    have := PadicSections.K.RiemannRochDimensionChain.deg_pos_of hdeg S hS U0 (lt_of_le_of_ne (hS U0) (Ne.symm hU0))
    have := hS U0
    omega
  set n : ℕ := 2 * g.toNat + 1 with hn
  set D1 : HDiv k F := (n : ℤ) • S - Finsupp.single V 1 with hD1
  set D2 : HDiv k F := D1 - Finsupp.single W 1 with hD2
  have hdnS : HDiv.deg ((n : ℤ) • S) = (n : ℤ) * HDiv.deg S := map_zsmul (degHom k F) (n : ℤ) S
  have hd1 : HDiv.deg D1 = (n : ℤ) * HDiv.deg S - 1 := by
    rw [hD1, PadicSections.K.RiemannRochDimensionChain.deg_sub, hdnS, PadicSections.K.RiemannRochDimensionChain.deg_single V (hdeg V)]
  have hd2 : HDiv.deg D2 = (n : ℤ) * HDiv.deg S - 2 := by
    rw [hD2, PadicSections.K.RiemannRochDimensionChain.deg_sub, hd1, PadicSections.K.RiemannRochDimensionChain.deg_single W (hdeg W)]; ring
  have hnS : (n : ℤ) * HDiv.deg S ≥ (n : ℤ) := by nlinarith
  have hn' : (n : ℤ) = 2 * g + 1 := by rw [hn]; push_cast; omega
  have hl1 := hRR D1
  have hl2 := hRR D2
  rw [hvan (Kd - D1) (by rw [PadicSections.K.RiemannRochDimensionChain.deg_sub, hdK, hd1]; omega)] at hl1
  rw [hvan (Kd - D2) (by rw [PadicSections.K.RiemannRochDimensionChain.deg_sub, hdK, hd2]; omega)] at hl2
  have hlt : Module.finrank k (LSp D2) < Module.finrank k (LSp D1) := by
    push_cast at hl1 hl2; omega
  have : FiniteDimensional k (LSp D2) := (hg.1 D2).1
  obtain ⟨f, hf1, hf2⟩ : ∃ f, InL D1 f ∧ f ∉ LSp D2 := by
    by_contra h
    push Not at h
    have hle : LSp D1 ≤ LSp D2 := Submodule.span_le.2 fun f hf => h f hf
    have := Submodule.finrank_mono hle
    omega
  have hD1V : D1 V = -1 := by simp [hD1, hSV]
  have hD1W : D1 W = 0 := by simp [hD1, hSW, hVW]
  have hD2W : D2 W = -1 := by simp [hD2, hD1W]
  have hD2U : ∀ U, U ≠ W → D2 U = D1 U := by
    intro U hUW
    simp [hD2, Ne.symm hUW]
  have hyp124 : ∀ U, D1 U ≤ ((n : ℤ) • S) U := by
    intro U
    have h0 : 0 ≤ (Finsupp.single V (1 : ℤ)) U := by
      classical
      rw [Finsupp.single_apply]; split_ifs <;> norm_num
    simp only [hD1, Finsupp.coe_sub, Pi.sub_apply]
    omega
  have hnot : ¬ InL D2 f := fun h => hf2 (PadicSections.V.mem_of_InL h)
  simp only [InL, not_forall, not_le] at hnot
  obtain ⟨U, t, ht, hlt2⟩ := hnot
  have hUW : U = W := by
    by_contra hUW
    have := hf1 U t ht
    rw [← hD2U U hUW] at this
    exact absurd this (not_le.2 hlt2)
  subst hUW
  have hWv : U.1.valuation f = 1 := by
    have a1 := hf1 U t ht
    rw [hD1W, neg_zero, zpow_zero] at a1
    rw [hD2W, neg_neg, zpow_one] at hlt2
    rcases lt_or_eq_of_le a1 with h | h
    · exact absurd (ht.2 f h) (not_le.2 hlt2)
    · exact h
  obtain ⟨tV, htV⟩ := hU V
  refine ⟨f, ⟨n, fun X s hs => ?_⟩, ?_, hWv⟩
  · exact (hf1 X s hs).trans ((PadicSections.V.valuation_uniformizer_zpow_le_iff₃ X hs _ _).2 (by have := hyp124 X; omega))
  · have a2 := hf1 V tV htV
    rw [hD1V, neg_neg, zpow_one] at a2
    exact a2.trans_lt htV.1

end O
end PadicSections
