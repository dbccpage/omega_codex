import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem redDiv2_single {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F]
    [Algebra E F] {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : GoodRed E O F Fb) (h : G.DegreeOnePlaceReductionUnique) (P : HPlace E F) (hP : P.deg = 1) (n : ℤ) :
    G.redDiv2 h (Finsupp.single P n) = Finsupp.single (G.redPt2 h P hP) n := by
  unfold GoodRed.redDiv2
  rw [Finsupp.liftAddHom_apply_single, dif_pos hP, Finsupp.singleAddHom_apply]

theorem dvd_divisor_of_dvd_off_of_dvd_reduction {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F]
    [Algebra E F] {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    {S : Set (HPlace E F)} (R : GoodReductionWithPlaces E O F Fb S) (hall : ∀ V : HPlace E F, V.deg = 1) (l : ℕ)
    (D : HDiv E F) (hoff : ∀ P, P ∉ S → (l : ℤ) ∣ D P)
    (hred : ∀ W, (l : ℤ) ∣ R.Gr.redDiv2 R.h D W) : ∀ P, (l : ℤ) ∣ D P := by
  classical
  intro P
  by_cases hPS : P ∉ S
  · exact hoff P hPS
  push Not at hPS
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
    rw [map_add, Finsupp.add_apply, redDiv2_single R.Gr R.h P (hall P), ← hW,
      Finsupp.single_eq_same]
  have h4 : D P = R.Gr.redDiv2 R.h D W - R.Gr.redDiv2 R.h D' W := by rw [h3]; ring
  rw [h4]
  exact dvd_sub (hred W) h1

end G
end PadicSections
