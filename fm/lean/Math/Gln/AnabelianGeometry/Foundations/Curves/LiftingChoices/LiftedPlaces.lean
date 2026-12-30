import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LiftingChoices.Defs
import Gln.AnabelianGeometry.Foundations.Curves.HenselNormLifting.PlaceLiftByUniformizer
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.ClassRepresentation
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

section Gen

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem hDiv_deg_single_of_forall_deg_one (hall : ∀ V : HPlace k F, V.deg = 1) (V : HPlace k F) (n : ℤ) :
    HDiv.deg (Finsupp.single V n) = n := by
  unfold HDiv.deg
  rw [Finsupp.sum_single_index (by simp), hall V]
  simp

theorem degHom_eq_hDiv_deg (D : HDiv k F) : degHom k F D = HDiv.deg D := rfl

theorem hDiv_deg_sum_single_of_forall_deg_one (hall : ∀ V : HPlace k F, V.deg = 1) {g : ℕ} (X : Fin g → HPlace k F) :
    HDiv.deg (∑ i, Finsupp.single (X i) (1 : ℤ)) = g := by
  rw [← degHom_eq_hDiv_deg, map_sum]
  simp only [degHom_eq_hDiv_deg, hDiv_deg_single_of_forall_deg_one hall, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem mem_place_iff_div_nonneg (hunif : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) {f : F}
    {Df : HDiv k F} (hf : IsDivOf k F f Df) (V : HPlace k F) : f ∈ V.1 ↔ 0 ≤ Df V := by
  obtain ⟨π, hπ⟩ := hunif V
  have h1 := PadicSections.G.V.valuation_pos_and_lt_one_of_isUnif hπ
  rw [← V.1.valuation_le_one_iff, hf V π hπ]
  conv_lhs => rw [← zpow_zero (V.1.valuation π)]
  exact zpow_le_zpow_iff_right_of_lt_one₀ h1.1 h1.2

theorem valuation_lt_one_iff_div_pos (hunif : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) {f : F}
    {Df : HDiv k F} (hf : IsDivOf k F f Df) (V : HPlace k F) : V.1.valuation f < 1 ↔ 0 < Df V := by
  obtain ⟨π, hπ⟩ := hunif V
  have h1 := PadicSections.G.V.valuation_pos_and_lt_one_of_isUnif hπ
  rw [hf V π hπ]
  conv_lhs => rw [← zpow_zero (V.1.valuation π)]
  exact zpow_lt_zpow_iff_right_of_lt_one₀ h1.1 h1.2

theorem transcendental_of_not_mem_place (hF : IsFunField k F) {f : F} (V : HPlace k F) (hV : f ∉ V.1) :
    Transcendental k f := by
  intro halg
  obtain ⟨c, rfl⟩ := hF.2.2 f halg
  exact hV (V.2.1 c)

end Gen

section Red

variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

theorem exists_redPt2_eq (hRU : Api_RedUnit5G.{0}) (hset : IsClosedEquicharRankOneValuedField E O) (hall : AllDegOne E F)
    (G : GoodRed E O F Fb) (hnd : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique)
    (W : HPlace (IsLocalRing.ResidueField O) Fb) : ∃ V : HPlace E F, G.redPt2 h V (hall V) = W := by
  obtain ⟨V, hV⟩ := exists_redAt_of_placeReductionUnique hRU hset G hnd h W
  exact ⟨V, (h V (hall V)).2 _ _ (h V (hall V)).1.choose_spec.1 hV⟩

theorem deg_redDiv2_eq_deg (G : GoodRed E O F Fb) (h : G.DegreeOnePlaceReductionUnique) (hall : AllDegOne E F)
    (hallB : ∀ W : HPlace (IsLocalRing.ResidueField O) Fb, W.deg = 1) (D : HDiv E F) :
    HDiv.deg (G.redDiv2 h D) = HDiv.deg D := by
  have e : (degHom _ Fb).comp (G.redDiv2 h) = degHom E F := by
    refine Finsupp.addHom_ext fun V n => ?_
    show HDiv.deg (G.redDiv2 h (Finsupp.single V n)) = HDiv.deg (Finsupp.single V n)
    rw [PadicSections.G.V.redDiv_single_of_deg_eq_one G h V (hall V), hDiv_deg_single_of_forall_deg_one hallB,
      hDiv_deg_single_of_forall_deg_one hall]
  exact congrArg (fun φ : HDiv E F →+ ℤ => φ D) e

theorem redDiv2_sum_single_one (G : GoodRed E O F Fb) (h : G.DegreeOnePlaceReductionUnique) (hall : AllDegOne E F)
    {g : ℕ} (X : Fin g → HPlace E F) :
    G.redDiv2 h (∑ i, Finsupp.single (X i) (1 : ℤ)) =
      ∑ i, Finsupp.single (G.redPt2 h (X i) (hall (X i))) (1 : ℤ) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => PadicSections.G.V.redDiv_single_of_deg_eq_one G h (X i) (hall (X i)) 1

theorem apply_le_redDiv2_apply_redPt2 (G : GoodRed E O F Fb) (h : G.DegreeOnePlaceReductionUnique) (hall : AllDegOne E F)
    (B : HDiv E F) (hB : ∀ V, 0 ≤ B V) (V : HPlace E F) :
    B V ≤ G.redDiv2 h B (G.redPt2 h V (hall V)) := by
  classical
  rw [PadicSections.G.V.redDiv_apply_eq_sum_support G h hall]
  by_cases hV : V ∈ B.support
  · have := Finset.single_le_sum (f := fun V' => if G.redPt2 h V' (hall V') = G.redPt2 h V (hall V)
      then B V' else 0) (fun V' _ => by split_ifs <;> simp [hB]) hV
    simpa using this
  · rw [Finsupp.notMem_support_iff.1 hV]
    exact Finset.sum_nonneg fun V' _ => by split_ifs <;> simp [hB]

end Red

end G
end PadicSections
