import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaces.ConstantResidues
import Gln.AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.PlaceBelow

noncomputable section

namespace PadicSections
namespace G
namespace HR
namespace GenusZeroSimplePoleFunction

open B

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem val_c (V : HPlace k L) {c : k} (hc : c ≠ 0) : V.1.valuation (algebraMap k L c) = 1 := by
  have h1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have h2 := (V.1.valuation_le_one_iff _).2 (V.2.1 c⁻¹)
  rw [map_inv₀, map_inv₀] at h2
  have h0 : V.1.valuation (algebraMap k L c) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; simpa using hc
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 h0)).1 h2)

theorem trans_of (hF : IsFunField k L) (V : HPlace k L) {f : L} (hf : f ≠ 0)
    (hv : V.1.valuation f ≠ 1) : Transcendental k f := by
  intro halg
  obtain ⟨c, rfl⟩ := hF.2.2 f halg
  have hc : c ≠ 0 := by rintro rfl; exact hf (map_zero _)
  exact hv (val_c V hc)

theorem exists_mem_riemannRochSpace_of_genus_zero (hg : IsGenus k L ((0 : ℕ) : ℤ)) (D : HDiv k L) (hD : 0 ≤ D.deg) :
    ∃ f : L, f ≠ 0 ∧ InL D f := by
  obtain ⟨-, hle⟩ := hg.1 D
  by_contra h
  push Not at h
  have hb : LSp D = ⊥ := by
    unfold LSp
    rw [Submodule.span_eq_bot]
    intro f hf
    by_contra h0
    exact h f h0 hf
  rw [hb, finrank_bot] at hle
  push_cast at hle
  omega

theorem exists_generator_zero_pole_of_genus_zero [IsAlgClosed k] (hF : IsFunField k L) (hg : IsGenus k L ((0 : ℕ) : ℤ))
    (P0 P2 : HPlace k L) (h02 : P0 ≠ P2) :
    ∃ f : L, f ≠ 0 ∧ Transcendental k f ∧ IntermediateField.adjoin k {f} = ⊤ ∧
      P0.1.valuation f < 1 ∧ 1 < P2.1.valuation f ∧ ∀ V, V ≠ P0 → V ≠ P2 → V.1.valuation f ≤ 1 := by
  classical
  obtain ⟨-, hU, hDv, -, -, hdeg1, -⟩ := PadicSections.V.CBaseT_base k L hF
  set D : HDiv k L := Finsupp.single P2 1 - Finsupp.single P0 1 with hDdef
  have hDd : D.deg = 0 := by
    rw [hDdef, PadicSections.V.CPMove_deg_sub, PadicSections.V.CPMove_deg_single, PadicSections.V.CPMove_deg_single, hdeg1, hdeg1]
    simp
  obtain ⟨f, hf0, hfL⟩ := exists_mem_riemannRochSpace_of_genus_zero hg D (by rw [hDd])
  have hD0 : D P0 = -1 := by simp [hDdef, h02.symm]
  have hD2 : D P2 = 1 := by simp [hDdef, h02]
  have hDo : ∀ V, V ≠ P0 → V ≠ P2 → D V = 0 := by
    intro V h0 h2
    simp [hDdef, Ne.symm h0, Ne.symm h2]
  obtain ⟨Df, hDf⟩ := hDv f hf0
  have key : ∀ V, -(D V) ≤ Df V := by
    intro V
    obtain ⟨t, ht⟩ := hU V
    have h1 := hfL V t ht
    rw [hDf V t ht] at h1
    exact (zpow_le_zpow_iff_right_of_lt_one₀ (PlaceRestriction₂.unif_pos ht) ht.1).1 h1
  have hv0 : P0.1.valuation f < 1 := by
    obtain ⟨t, ht⟩ := hU P0
    have := hfL P0 t ht
    rw [hD0, neg_neg, zpow_one] at this
    exact lt_of_le_of_lt this ht.1
  have htr : Transcendental k f := trans_of hF P0 hf0 (ne_of_lt hv0)
  obtain ⟨hFD, hfr⟩ := (PadicSections.K.poleDegreeEqFieldDegree_holds k L hF f htr).2 Df hDf
  have hpole : PadicSections.O.DivisorPolePart₂ Df = Finsupp.single P2 (max (-(Df P2)) 0) := by
    ext V
    simp only [PadicSections.O.DivisorPolePart₂, Finsupp.mapRange_apply]
    by_cases h : V = P2
    · subst h; rw [Finsupp.single_eq_same]
    · rw [Finsupp.single_apply, if_neg (fun e => h e.symm)]
      have hk := key V
      by_cases h0 : V = P0
      · subst h0; rw [hD0] at hk; omega
      · rw [hDo V h0 h] at hk; omega
  rw [hpole, PadicSections.V.CPMove_deg_single, hdeg1] at hfr
  have hpos : 0 < Module.finrank (IntermediateField.adjoin k {f}) L := Module.finrank_pos
  have hk2 := key P2
  rw [hD2] at hk2
  have hm : Df P2 = -1 := by
    have : (0 : ℤ) < max (-(Df P2)) 0 := by push_cast at hfr; omega
    omega
  have hfr1 : Module.finrank (IntermediateField.adjoin k {f}) L = 1 := by
    rw [hm] at hfr; push_cast at hfr; omega
  refine ⟨f, hf0, htr, IntermediateField.finrank_eq_one_iff_eq_top.1 hfr1, hv0, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := hU P2
    rw [hDf P2 t ht, hm, zpow_neg_one]
    exact (one_lt_inv₀ (PlaceRestriction₂.unif_pos ht)).2 ht.1
  · intro V h0 h2
    obtain ⟨t, ht⟩ := hU V
    have := hfL V t ht
    rwa [hDo V h0 h2, neg_zero, zpow_zero] at this

end GenusZeroSimplePoleFunction
end HR
end G
end PadicSections
