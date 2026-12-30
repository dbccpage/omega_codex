import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.Statements
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.Regularity
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.MinimalDivisorDefs
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.FromMinimalDivisor

noncomputable section

namespace PadicSections
namespace G
namespace K

open PadicSections.K

open B V

theorem deg_poleDivisor_le_of_single_pole {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L]
    (hF : IsFunField K L) (V : HPlace K L) (N : ℕ) {f : L} (hf : f ∈ LSp (PlaceMultipleDivisor₂ V N))
    {D : HDiv K L} (hD : IsDivOf K L f D) : HDiv.deg (PadicSections.O.DivisorPolePart₂ D) ≤ N := by
  classical
  rw [CPMove_mem] at hf
  have hge : ∀ W, -(PlaceMultipleDivisor₂ V N) W ≤ D W := by
    intro W
    obtain ⟨t, ht⟩ := (CBaseT_base K L hF).2.1 W
    have h1 := hf W t ht
    rw [hD W t ht] at h1
    by_contra hlt
    rw [not_le] at hlt
    have hpos := valuation_pos_of_isUnif₄ ht
    have := zpow_lt_zpow_right_of_lt_one₀ hpos ht.1 hlt
    exact absurd h1 (not_le.2 this)
  have hP : PadicSections.O.DivisorPolePart₂ D = Finsupp.single V ((PadicSections.O.DivisorPolePart₂ D) V) := by
    ext W
    by_cases hW : W = V
    · subst hW; rw [Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne hW]
      have h := hge W
      have e : (PlaceMultipleDivisor₂ V N) W = 0 := by
        unfold PlaceMultipleDivisor₂; exact Finsupp.single_eq_of_ne hW
      rw [e] at h
      unfold PadicSections.O.DivisorPolePart₂
      rw [Finsupp.mapRange_apply]
      omega
  have hV : (PadicSections.O.DivisorPolePart₂ D) V ≤ N := by
    have h := hge V
    unfold PlaceMultipleDivisor₂ at h
    rw [Finsupp.single_eq_same] at h
    unfold PadicSections.O.DivisorPolePart₂
    rw [Finsupp.mapRange_apply]
    omega
  rw [hP]
  unfold HDiv.deg
  rw [Finsupp.sum_single_index (by simp), placesDegreeOneOverAlgClosed_holds K L hF V]
  simpa using hV


theorem minimalDivisorDegreeUpperBound_of_isPoleDivisor (hGen : MinimalDivisorIsPoleDivisor) : MinimalDivisorDegreeUpperBound := by
  classical
  intro hDD hPI E _ O F _ _ Fb _ _ hc G hG V N X hX
  have hkc : IsAlgClosed (IsLocalRing.ResidueField O) := hc.2.2.2.1
  have hEc : IsAlgClosed E := hc.1
  obtain ⟨f, hfL, hfA, Dr, hDr, hXD⟩ := hGen E O F Fb hc G hG V N X hX
  have hXP : X = PadicSections.O.DivisorPolePart₂ Dr := by
    ext W
    unfold PadicSections.O.DivisorPolePart₂
    rw [Finsupp.mapRange_apply]
    have h0 := hX.1 W
    by_cases hW : W ∈ X.support
    · have := (hXD W).1 hW
      omega
    · have hz : X W = 0 := Finsupp.notMem_support_iff.1 hW
      have := (hXD W).2
      omega
  by_cases hX0 : X = 0
  · rw [hX0]; simp [HDiv.deg]
  obtain ⟨W, hW⟩ : ∃ W, W ∈ X.support := by
    by_contra h
    push Not at h
    exact hX0 (Finsupp.ext fun W => Finsupp.notMem_support_iff.1 (h W))
  have hWpos : 0 < X W := lt_of_le_of_ne (hX.1 W) (Ne.symm (Finsupp.mem_support_iff.1 hW))
  have hDrW : Dr W < 0 := by rw [(hXD W).1 hW]; omega
  have hnot := RPlaceG_notMemG G.isFunField_reduction hDr hDrW
  have htr : Transcendental (IsLocalRing.ResidueField O) (G.red f) := by
    intro halg
    obtain ⟨c, hc'⟩ := G.isFunField_reduction.2.2 _ halg
    exact hnot (hc' ▸ W.2.1 c)
  have htrE : Transcendental E f := by
    intro halg
    obtain ⟨c, hc'⟩ := G.fun_F.2.2 _ halg
    subst hc'
    have hcO : c ∈ O := (G.int_iff c).1 hfA
    apply htr
    rw [Defs_red_mem G hfA, G.res_const c hcO]
    exact isAlgebraic_algebraMap _
  obtain ⟨-, hb⟩ := hPI _ Fb G.isFunField_reduction (G.red f) htr
  obtain ⟨-, hbe⟩ := hb Dr hDr
  obtain ⟨⟨Dv, hDv⟩, hF⟩ := hPI E F G.fun_F f htrE
  obtain ⟨-, hfe⟩ := hF Dv hDv
  obtain ⟨-, hle⟩ := hDD E O F Fb hEc G hG f hfA htr
  have hpole := deg_poleDivisor_le_of_single_pole G.fun_F V N hfL hDv
  rw [hXP, ← hbe]
  have : (Module.finrank (IntermediateField.adjoin (IsLocalRing.ResidueField O) ({G.red f} : Set Fb)) Fb : ℤ) ≤
      Module.finrank (IntermediateField.adjoin E ({f} : Set F)) F := by exact_mod_cast hle
  omega

end K
end G
end PadicSections
