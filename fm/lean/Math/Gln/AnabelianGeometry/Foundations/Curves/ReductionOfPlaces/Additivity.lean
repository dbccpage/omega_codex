import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.Statements
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.MinimalDivisorDefs
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.Regularity
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.LiftRiemannRochSpace
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Ordinarity.RationalClasses.RiemannRochSpaces

noncomputable section

namespace PadicSections
namespace G
namespace K

open PadicSections.K

open B V

section
variable {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L]

theorem RPlaceA_exactG (hF : IsFunField K L) {X : HDiv K L} {W : HPlace K L} {r : L}
    (hr : r ∈ LSp X) (hr' : r ∉ LSp (X - Finsupp.single W 1)) :
    ∃ Dr, IsDivOf K L r Dr ∧ Dr W = -X W ∧ ∀ W', 0 ≤ X W' + Dr W' := by
  have hB := CBaseT_base K L hF
  have r0 : r ≠ 0 := by rintro rfl; exact hr' (Submodule.zero_mem _)
  obtain ⟨Dr, hDr⟩ := hB.2.2.1 r r0
  rw [CPMove_mem] at hr
  have hnn : ∀ W', 0 ≤ X W' + Dr W' := fun W' => PadicSections.O.add_nonneg_of_isDivOf_of_inL hB.2.1 hDr hr W'
  refine ⟨Dr, hDr, ?_, hnn⟩
  by_contra hne
  apply hr'
  rw [CPMove_mem]
  refine PadicSections.O.inL_of_isDivOf_of_add_nonneg₂ hDr (fun V' => ?_)
  rw [Finsupp.sub_apply]
  by_cases hV : V' = W
  · subst hV; rw [Finsupp.single_eq_same]; have := hnn V'; omega
  · rw [Finsupp.single_eq_of_ne hV]; have := hnn V'; omega

end

theorem RPlaceA_divMulG {K L : Type} [Field K] [Field L] [Algebra K L] {r s : L}
    {Dr Ds : HDiv K L} (hr : IsDivOf K L r Dr) (hs : IsDivOf K L s Ds) :
    IsDivOf K L (r * s) (Dr + Ds) := by
  intro V t ht
  rw [map_mul, hr V t ht, hs V t ht, Finsupp.add_apply, zpow_add₀ (Voc_unif_ne_zero V ht)]

section
variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

theorem reducedRiemannRochSpan_mono (G : GoodRed E O F Fb) (V : HPlace E F) {N M : ℕ} (h : N ≤ M) :
    ReducedRiemannRochSpan G V N ≤ ReducedRiemannRochSpan G V M := by
  unfold ReducedRiemannRochSpan ReductionSpan
  apply Submodule.span_mono
  apply Set.image_mono
  rintro f ⟨hf, hfA⟩
  refine ⟨?_, hfA⟩
  rw [CPMove_mem] at hf ⊢
  exact inL_mono_of_le (by unfold PlaceMultipleDivisor₂; exact Finsupp.single_mono (by exact_mod_cast h)) hf

theorem mul_mem_reducedRiemannRochSpan_add (G : GoodRed E O F Fb) (V : HPlace E F) {N M : ℕ} {r s : Fb}
    (hr : r ∈ ReducedRiemannRochSpan G V N) (hs : s ∈ ReducedRiemannRochSpan G V M) :
    r * s ∈ ReducedRiemannRochSpan G V (N + M) := by
  obtain ⟨f, hf, hfA, rfl⟩ := exists_red_eq_of_mem_reductionSpan G _ hr
  obtain ⟨g, hg, hgA, rfl⟩ := exists_red_eq_of_mem_reductionSpan G _ hs
  have hm : f * g ∈ G.A := G.A.mul_mem _ _ hfA hgA
  have e : G.red f * G.red g = G.red (f * g) := by
    rw [Defs_red_mem G hfA, Defs_red_mem G hgA, Defs_red_mem G hm, ← map_mul]; rfl
  rw [e]
  apply Submodule.subset_span
  refine ⟨f * g, ⟨?_, hm⟩, rfl⟩
  rw [CPMove_mem] at hf hg ⊢
  have := CPMove_mul_mem hf hg
  have e2 : PlaceMultipleDivisor₂ V M + PlaceMultipleDivisor₂ V N = PlaceMultipleDivisor₂ V (N + M) := by
    unfold PlaceMultipleDivisor₂; rw [← Finsupp.single_add]; push_cast; ring_nf
  rw [e2] at this
  exact this

end

theorem RPlaceA_addG : MinimalDivisorAdditivity := by
  intro E _ O F _ _ Fb _ _ hc G hG V N M X Y Z hX hY hZ dX dY dZ
  have hkc : IsAlgClosed (IsLocalRing.ResidueField O) := hc.2.2.2.1
  have h1 := placesDegreeOneOverAlgClosed_holds _ Fb G.isFunField_reduction
  have hB := CBaseT_base _ Fb G.isFunField_reduction
  have wit : ∀ (P : ℕ) (Q : HDiv (IsLocalRing.ResidueField O) Fb), RPlaceK_IsMinG G V P Q →
      ∀ W, 0 < Q W → ∃ r ∈ ReducedRiemannRochSpan G V P, ∃ Dr,
        IsDivOf (IsLocalRing.ResidueField O) Fb r Dr ∧ Dr W = -Q W := by
    intro P Q hQ W hW
    have hmem : W ∈ Q.support := Finsupp.mem_support_iff.2 (by omega)
    obtain ⟨r, hr, hr'⟩ := SetLike.not_le_iff_exists.1 (hQ.2.2 W hmem)
    obtain ⟨Dr, hDr, hDW, -⟩ := RPlaceA_exactG G.isFunField_reduction (hQ.2.1 hr) hr'
    exact ⟨r, hr, Dr, hDr, hDW⟩
  have low : ∀ r, r ∈ ReducedRiemannRochSpan G V (N + M) → ∀ Dr,
      IsDivOf (IsLocalRing.ResidueField O) Fb r Dr → ∀ W, 0 ≤ Z W + Dr W := by
    intro r hr Dr hDr W
    exact PadicSections.O.add_nonneg_of_isDivOf_of_inL hB.2.1 hDr ((CPMove_mem _ _).1 (hZ.2.1 hr)) W
  have hle : ∀ W, X W + Y W ≤ Z W := by
    intro W
    have hx := hX.1 W
    have hy := hY.1 W
    have hz := hZ.1 W
    rcases hx.lt_or_eq with hxp | hx0
    · obtain ⟨r, hr, Dr, hDr, hrW⟩ := wit N X hX W hxp
      rcases hy.lt_or_eq with hyp | hy0
      · obtain ⟨s, hs, Ds, hDs, hsW⟩ := wit M Y hY W hyp
        have := low _ (mul_mem_reducedRiemannRochSpan_add G V hr hs) _ (RPlaceA_divMulG hDr hDs) W
        rw [Finsupp.add_apply] at this
        omega
      · have := low _ (reducedRiemannRochSpan_mono G V (Nat.le_add_right N M) hr) _ hDr W
        omega
    · rcases hy.lt_or_eq with hyp | hy0
      · obtain ⟨s, hs, Ds, hDs, hsW⟩ := wit M Y hY W hyp
        have := low _ (reducedRiemannRochSpan_mono G V (Nat.le_add_left M N) hs) _ hDs W
        omega
      · omega
  have hd : HDiv.deg (Z - (X + Y)) = 0 := by
    rw [CPMove_deg_sub, CPMove_deg_add, dX, dY, dZ]; push_cast; ring
  rw [divisor_deg_eq_sum_of_deg_eq_one h1] at hd
  have hnn : ∀ W, 0 ≤ (Z - (X + Y)) W := fun W => by
    rw [Finsupp.sub_apply, Finsupp.add_apply]; have := hle W; omega
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun W _ => hnn W)).1 hd
  ext W
  have h0 : (Z - (X + Y)) W = 0 := by
    by_cases hs : W ∈ (Z - (X + Y)).support
    · exact hall W hs
    · exact Finsupp.notMem_support_iff.1 hs
  rw [Finsupp.sub_apply, Finsupp.add_apply] at h0
  rw [Finsupp.add_apply]
  omega

end K
end G
end PadicSections
