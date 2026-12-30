import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V Polynomial

theorem dvd_redDiv2_redPt2_of_dvd {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F]
    [Algebra E F] {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    {S : Set (HPlace E F)} (R : GoodReductionWithPlaces E O F Fb S) (hall : ∀ V : HPlace E F, V.deg = 1) (l : ℕ)
    (D : HDiv E F) (hoff : ∀ P, P ∉ S → (l : ℤ) ∣ D P) (P : HPlace E F) (hPS : P ∈ S)
    (hDP : (l : ℤ) ∣ D P) : (l : ℤ) ∣ R.Gr.redDiv2 R.h D (R.Gr.redPt2 R.h P (hall P)) := by
  classical
  set W := R.Gr.redPt2 R.h P (hall P) with hW
  have hPW : R.Gr.RedAt P W := (R.h P (hall P)).1.choose_spec.1
  set D' : HDiv E F := D - Finsupp.single P (D P) with hD'
  have h1 : (l : ℤ) ∣ R.Gr.redDiv2 R.h D' W := by
    unfold GoodRed.redDiv2
    rw [Finsupp.liftAddHom_apply, Finsupp.sum, Finsupp.finsetSum_apply]
    apply Finset.dvd_sum
    intro V _
    rw [dif_pos (hall V), Finsupp.singleAddHom_apply, Finsupp.single_apply]
    split_ifs with hVW
    · by_cases hVP : V = P
      · subst hVP
        simp [hD']
      · have hDV : D' V = D V := by
          simp [hD', Ne.symm hVP]
        rw [hDV]
        by_cases hVS : V ∈ S
        · exfalso
          have hVW' : R.Gr.RedAt V W := by
            rw [← hVW]; exact (R.h V (hall V)).1.choose_spec.1
          exact hVP (R.inj V hVS P hPS W hVW' hPW)
        · exact hoff V hVS
    · exact dvd_zero _
  have h2 : D = D' + Finsupp.single P (D P) := by simp [hD']
  have h3 : R.Gr.redDiv2 R.h D W = R.Gr.redDiv2 R.h D' W + D P := by
    conv_lhs => rw [h2]
    rw [map_add, Finsupp.add_apply]
    unfold GoodRed.redDiv2
    rw [Finsupp.liftAddHom_apply_single, dif_pos (hall P), Finsupp.singleAddHom_apply, ← hW,
      Finsupp.single_eq_same]
  rw [h3]
  exact dvd_add h1 hDP

theorem rootOfUnity_mem_valuationSubring {E : Type} [Field E] (O : ValuationSubring E) {l : ℕ} (hl : 0 < l)
    {ξ : E} (hξ : ξ ^ l = 1) : ξ ∈ O := by
  rw [← O.valuation_le_one_iff]
  by_contra h
  push Not at h
  have := one_lt_pow₀ h hl.ne'
  rw [← map_pow, hξ, map_one] at this
  exact lt_irrefl _ this

theorem residue_rootOfUnity_ne_one {E : Type} [Field E] (O : ValuationSubring E) {l : ℕ} (hl : 0 < l)
    (hlk : (l : IsLocalRing.ResidueField O) ≠ 0) {ξ : E} (hξ : ξ ^ l = 1) (hξ1 : ξ ≠ 1) :
    IsLocalRing.residue O ⟨ξ, rootOfUnity_mem_valuationSubring O hl hξ⟩ ≠ 1 := by
  intro h
  set ξO : O := ⟨ξ, rootOfUnity_mem_valuationSubring O hl hξ⟩
  have hsE : (∑ i ∈ Finset.range l, ξ ^ i) = 0 := by
    have hg := geom_sum_mul ξ l
    rw [hξ, sub_self] at hg
    exact (mul_eq_zero.1 hg).resolve_right (sub_ne_zero.2 hξ1)
  have hsO : (∑ i ∈ Finset.range l, ξO ^ i) = 0 := by
    apply Subtype.ext
    simpa [ξO] using hsE
  have := congrArg (IsLocalRing.residue O) hsO
  rw [map_sum, map_zero] at this
  simp only [map_pow, h, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
  exact hlk this

theorem natCast_ne_zero_of_ringChar_eq_residueField {E : Type} [Field E] (O : ValuationSubring E)
    (hch : ringChar E = ringChar (IsLocalRing.ResidueField O)) {l : ℕ}
    (hlk : (l : IsLocalRing.ResidueField O) ≠ 0) : (l : E) ≠ 0 := by
  intro h
  apply hlk
  rw [ringChar.spec] at h ⊢
  rw [← hch]; exact h

theorem exists_isPrimitiveRoot_of_isAlgClosed₂ {E : Type} [Field E] [IsAlgClosed E] {l : ℕ} (hl : 0 < l)
    (hlE : (l : E) ≠ 0) : ∃ ζ : E, IsPrimitiveRoot ζ l := by
  have : NeZero (l : E) := ⟨hlE⟩
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (cyclotomic l E) (degree_cyclotomic_pos l E hl).ne'
  exact ⟨ζ, (isRoot_cyclotomic_iff).1 hζ⟩

end G
end PadicSections
