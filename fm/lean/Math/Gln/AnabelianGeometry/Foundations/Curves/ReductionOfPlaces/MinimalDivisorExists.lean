import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.Statements
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.MinimalDivisorDefs

noncomputable section

namespace PadicSections
namespace G
namespace K

open PadicSections.K

open B V

section
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem mem_riemannRochSpace_of_inL {X : HDiv K L} {f : L} (h : InL X f) : f ∈ LSp X :=
  Submodule.subset_span h

theorem inL_mono_of_forall_le {X Y : HDiv K L} (hXY : ∀ W, X W ≤ Y W) {f : L} (hf : InL X f) :
    InL Y f := by
  intro W t ht
  have h0 : 0 < W.1.valuation t := zero_lt_iff.2 (Voc_unif_ne_zero W ht)
  exact (hf W t ht).trans (zpow_le_zpow_right_of_le_one₀ h0 ht.1.le (by linarith [hXY W]))

theorem riemannRochSpace_mono_of_forall_le {X Y : HDiv K L} (hXY : ∀ W, X W ≤ Y W) : LSp X ≤ LSp Y :=
  Submodule.span_mono fun _ hf => inL_mono_of_forall_le hXY hf

theorem RPlaceKEx_constG (X : HDiv K L) (hX : ∀ W, 0 ≤ X W) (c : K) :
    InL X (algebraMap K L c) := by
  intro W t ht
  have h0 : 0 < W.1.valuation t := zero_lt_iff.2 (Voc_unif_ne_zero W ht)
  exact ((W.1.valuation_le_one_iff _).2 (W.2.1 c)).trans
    (one_le_zpow_of_nonpos₀ h0 ht.1.le (by linarith [hX W]))

theorem inL_poleDivisor_of_isDivOf {f : L} {D : HDiv K L} (hD : IsDivOf K L f D) :
    InL (PadicSections.O.DivisorPolePart₂ D) f := by
  intro W t ht
  have h0 : 0 < W.1.valuation t := zero_lt_iff.2 (Voc_unif_ne_zero W ht)
  rw [hD W t ht]
  apply zpow_le_zpow_right_of_le_one₀ h0 ht.1.le
  simp only [PadicSections.O.DivisorPolePart₂, Finsupp.mapRange_apply]
  have := le_max_left (-D W) 0
  have := le_max_right (-D W) 0
  omega

theorem RPlaceKEx_cosetSumElement (hP : PadicSections.O.PoleDegreeEqFieldDegree.{0}) [IsAlgClosed K] (hF : IsFunField K L) (g : L) :
    ∃ X : HDiv K L, (∀ W, 0 ≤ X W) ∧ g ∈ LSp X := by
  by_cases ha : IsAlgebraic K g
  · obtain ⟨c, rfl⟩ := hF.2.2 g ha
    exact ⟨0, fun _ => le_rfl, mem_riemannRochSpace_of_inL (RPlaceKEx_constG 0 (fun _ => le_rfl) c)⟩
  · obtain ⟨⟨D, hD⟩, -⟩ := hP K L hF g ha
    refine ⟨PadicSections.O.DivisorPolePart₂ D, fun W => ?_, mem_riemannRochSpace_of_inL (inL_poleDivisor_of_isDivOf hD)⟩
    simp only [PadicSections.O.DivisorPolePart₂, Finsupp.mapRange_apply]
    exact le_max_right _ _

theorem RPlaceKEx_coverG (hP : PadicSections.O.PoleDegreeEqFieldDegree.{0}) [IsAlgClosed K] (hF : IsFunField K L)
    (S : Submodule K L) [FiniteDimensional K S] :
    ∃ X : HDiv K L, (∀ W, 0 ≤ X W) ∧ S ≤ LSp X := by
  classical
  obtain ⟨T, hT⟩ := (Submodule.fg_iff_finiteDimensional S).2 inferInstance
  choose Xg hXg0 hXg using RPlaceKEx_cosetSumElement (K := K) (L := L) hP hF
  refine ⟨∑ g ∈ T, Xg g, fun W => ?_, ?_⟩
  · rw [Finsupp.finsetSum_apply]
    exact Finset.sum_nonneg fun g _ => hXg0 g W
  · rw [← hT, Submodule.span_le]
    intro g hg
    refine riemannRochSpace_mono_of_forall_le (fun W => ?_) (hXg g)
    rw [Finsupp.finsetSum_apply]
    exact Finset.single_le_sum (f := fun g' => Xg g' W) (fun g' _ => hXg0 g' W) hg

theorem exists_minimal_effective_divisor_le_riemannRochSpace (S : Submodule K L) (h : ∃ X : HDiv K L, (∀ W, 0 ≤ X W) ∧ S ≤ LSp X) :
    ∃ X : HDiv K L, (∀ W, 0 ≤ X W) ∧ S ≤ LSp X ∧
      ∀ W ∈ X.support, ¬ (S ≤ LSp (X - Finsupp.single W 1)) := by
  classical
  have hex : ∃ n : ℕ, ∃ X : HDiv K L, (∀ W, 0 ≤ X W) ∧ S ≤ LSp X ∧
      X.sum (fun _ m => m) = (n : ℤ) := by
    obtain ⟨X, h0, hS⟩ := h
    have : 0 ≤ X.sum (fun _ m => m) := by
      unfold Finsupp.sum; exact Finset.sum_nonneg fun W _ => h0 W
    exact ⟨(X.sum fun _ m => m).toNat, X, h0, hS, (Int.toNat_of_nonneg this).symm⟩
  obtain ⟨X, h0, hS, hn⟩ := Nat.find_spec hex
  refine ⟨X, h0, hS, fun W hW hY => ?_⟩
  have hXW : 1 ≤ X W := by
    have := Finsupp.mem_support_iff.1 hW
    have := h0 W
    omega
  have hY0 : ∀ W', 0 ≤ (X - Finsupp.single W 1 : HDiv K L) W' := by
    intro W'
    rw [Finsupp.sub_apply]
    by_cases hw : W' = W
    · subst hw; rw [Finsupp.single_eq_same]; omega
    · rw [Finsupp.single_eq_of_ne hw]; have := h0 W'; omega
  have hsum : (X - Finsupp.single W 1).sum (fun _ m => m) = X.sum (fun _ m => m) - 1 := by
    rw [Finsupp.sum_sub_index (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  have hpos : 0 ≤ (X - Finsupp.single W 1).sum (fun _ m => m) := by
    unfold Finsupp.sum; exact Finset.sum_nonneg fun W' _ => hY0 W'
  have hn1 : 1 ≤ Nat.find hex := by omega
  refine Nat.find_min hex (m := Nat.find hex - 1) (by omega) ⟨_, hY0, hY, ?_⟩
  rw [hsum, hn]
  omega

end

theorem minimalDivisorExists_of_dim_of_poleDegree (hD : RCore0_DimRed.{0}) (hP : PadicSections.O.PoleDegreeEqFieldDegree.{0}) : RPlaceK_ExistG := by
  intro E _ O F _ _ Fb _ _ hC G hG V N
  have : IsAlgClosed E := hC.1
  have : IsAlgClosed (IsLocalRing.ResidueField O) := hC.2.2.2.1
  have hfd : FiniteDimensional E (LSp (PlaceMultipleDivisor₂ V N)) := (G.genus_F.1 _).1
  have h1 : (1 : F) ∈ LSp (PlaceMultipleDivisor₂ V N) := by
    have hnn : ∀ W, 0 ≤ (PlaceMultipleDivisor₂ V N) W := by
      intro W
      classical
      unfold PlaceMultipleDivisor₂
      rw [Finsupp.single_apply]
      split_ifs <;> omega
    simpa using mem_riemannRochSpace_of_inL (RPlaceKEx_constG (PlaceMultipleDivisor₂ V N) hnn (1 : E))
  have hpos : 0 < Module.finrank E (LSp (PlaceMultipleDivisor₂ V N)) :=
    Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨1, h1⟩, by simp⟩
  have hrs := hD E O F Fb hC.1 G hG _ hfd
  have hfin : FiniteDimensional (IsLocalRing.ResidueField O) (ReducedRiemannRochSpan G V N) :=
    Module.finite_of_finrank_pos (by unfold ReducedRiemannRochSpan; rw [hrs]; exact hpos)
  obtain ⟨X, h0, hS, hm⟩ := exists_minimal_effective_divisor_le_riemannRochSpace _ (RPlaceKEx_coverG hP G.isFunField_reduction (ReducedRiemannRochSpan G V N))
  exact ⟨X, h0, hS, hm⟩

end K
end G
end PadicSections
