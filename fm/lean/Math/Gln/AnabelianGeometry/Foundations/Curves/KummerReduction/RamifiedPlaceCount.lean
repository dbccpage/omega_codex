import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerReduction.Lemmas

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

open Classical in
theorem redDiv2_apply {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F]
    [Algebra E F] {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : GoodRed E O F Fb) (h : G.DegreeOnePlaceReductionUnique) (hall : AllDegOne E F) (D : HDiv E F)
    (W : HPlace (IsLocalRing.ResidueField O) Fb) :
    G.redDiv2 h D W = ∑ V ∈ D.support, if G.redPt2 h V (hall V) = W then D V else 0 := by
  classical
  unfold GoodRed.redDiv2
  rw [Finsupp.liftAddHom_apply, Finsupp.sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun V _ => ?_
  rw [dif_pos (hall V)]
  simp [Finsupp.single_apply]

theorem reductionKeepsNonDivisibleCount_holds : ReductionKeepsNonDivisibleCount := by
  intro E _ O F _ _ Fb _ _ S l hl R D hall hDl
  classical
  set r : HPlace E F → HPlace (IsLocalRing.ResidueField O) Fb :=
    fun V => R.Gr.redPt2 R.h V (hall V) with hr
  have hrat : ∀ V, R.Gr.RedAt V (r V) := fun V => (R.h V (hall V)).1.choose_spec.1
  have happ := redDiv2_apply R.Gr R.h hall D
  have hS : ∀ P, ¬ (l : ℤ) ∣ D P → P ∈ S := fun P hP => by
    by_contra h; exact hP (hDl P h)
  refine Finset.card_bij (fun P _ => r P) ?_ ?_ ?_
  · intro P hP
    rw [mem_nonDivisiblePlaces_iff] at hP ⊢
    have hPS := hS P hP
    have hPsupp : P ∈ D.support := Finsupp.mem_support_iff.2 fun h0 => hP (h0 ▸ dvd_zero _)
    rw [happ, ← Finset.add_sum_erase _ _ hPsupp, if_pos rfl]
    intro hd
    apply hP
    have hrest : (l : ℤ) ∣ ∑ V ∈ D.support.erase P, if r V = r P then D V else 0 := by
      refine Finset.dvd_sum fun V hV => ?_
      split_ifs with hV'
      · have hne : V ≠ P := Finset.ne_of_mem_erase hV
        by_contra hdv
        exact hne (R.inj V (hS V hdv) P hPS (r P) (hV' ▸ hrat V) (hrat P))
      · exact dvd_zero _
    have := dvd_sub hd hrest
    simpa [hr] using this
  · intro P₁ h₁ P₂ h₂ he
    rw [mem_nonDivisiblePlaces_iff] at h₁ h₂
    exact R.inj P₁ (hS P₁ h₁) P₂ (hS P₂ h₂) (r P₁) (hrat P₁) (he ▸ hrat P₂)
  · intro W hW
    rw [mem_nonDivisiblePlaces_iff, happ] at hW
    by_contra hno
    push Not at hno
    apply hW
    refine Finset.dvd_sum fun V hV => ?_
    split_ifs with hV'
    · by_contra hdv
      exact hno V ((mem_nonDivisiblePlaces_iff l D V).2 hdv) hV'
    · exact dvd_zero _

end G
end PadicSections
