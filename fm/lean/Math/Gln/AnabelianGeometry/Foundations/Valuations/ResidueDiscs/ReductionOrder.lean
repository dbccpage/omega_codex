import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueDiscs.GoodReductionStatements
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristic
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusTraceConstantExtension

open _root_.PadicSections.B _root_.PadicSections.V

variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

theorem redPt2_eq_iff_redAt (G : GoodRed E O F Fb) (h : G.DegreeOnePlaceReductionUnique) (V : HPlace E F)
    (hV : V.deg = 1) (W : HPlace (IsLocalRing.ResidueField O) Fb) :
    G.redPt2 h V hV = W ↔ G.RedAt V W := by
  have hs := (h V hV).1.choose_spec
  unfold GoodRed.redPt2
  constructor
  · rintro rfl; exact hs.1
  · intro hW; exact (h V hV).2 _ _ hs.1 hW

open Classical in
theorem redDiv_apply (G : GoodRed E O F Fb) (h : G.DegreeOnePlaceReductionUnique)
    (hall : ∀ V : HPlace E F, V.deg = 1) (D : HDiv E F)
    (W : HPlace (IsLocalRing.ResidueField O) Fb) :
    G.redDiv2 h D W = ∑ V ∈ D.support with G.RedAt V W, D V := by
  rw [Finset.sum_filter]
  unfold GoodRed.redDiv2
  rw [Finsupp.liftAddHom_apply, Finsupp.sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun V _ => ?_
  rw [dif_pos (hall V), Finsupp.singleAddHom_apply, Finsupp.single_apply]
  by_cases hr : G.RedAt V W
  · rw [if_pos ((redPt2_eq_iff_redAt G h V (hall V) W).2 hr), if_pos hr]
  · rw [if_neg (mt (redPt2_eq_iff_redAt G h V (hall V) W).1 hr), if_neg hr]

theorem closedRk1G_of_isClosedEquicharValuedField {E : Type} [Field E] {O : ValuationSubring E} (hs : IsClosedEquicharRankOneValuedField E O) :
    ClosedRk1G E O :=
  ⟨hs.1, hs.2.2.2.2, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩

theorem deg_eq_one_of_goodReductionWithPlaces {S : Set (HPlace E F)} (hs : IsClosedEquicharRankOneValuedField E O) (R : GoodReductionWithPlaces E O F Fb S) :
    ∀ V : HPlace E F, V.deg = 1 := by
  have := hs.1
  exact (CBaseT_base E F R.Gr.fun_F).2.2.2.2.2.1

open Classical in
theorem valuation_red_eq_zpow_sum_redAt {S : Set (HPlace E F)} (hs : IsClosedEquicharRankOneValuedField E O) (R : GoodReductionWithPlaces E O F Fb S)
    (f : F) (D : HDiv E F) (hfA : f ∈ R.Gr.A) (hf1 : R.Gr.A.valuation f = 1)
    (hD : IsDivOf E F f D) (W : HPlace (IsLocalRing.ResidueField O) Fb) (t : Fb)
    (ht : IsUnif W t) :
    W.1.valuation (R.Gr.red f) = W.1.valuation t ^ (∑ V ∈ D.support with R.Gr.RedAt V W, D V) := by
  have := hs.2.2.1
  have hall := deg_eq_one_of_goodReductionWithPlaces hs R
  have := F0_holds.2.1 E O F Fb (closedRk1G_of_isClosedEquicharValuedField hs) inferInstance R.Gr R.nd R.h f D hfA hf1 hD
    (fun V _ => hall V) W t ht
  rw [this, redDiv_apply R.Gr R.h hall D W]

theorem exists_isUnif_of_goodReductionWithPlaces {S : Set (HPlace E F)} (hs : IsClosedEquicharRankOneValuedField E O) (R : GoodReductionWithPlaces E O F Fb S)
    (V : HPlace E F) : ∃ t : F, IsUnif V t := by
  have := hs.1
  exact (CBaseT_base E F R.Gr.fun_F).2.1 V

theorem exists_isUnif_reduction {S : Set (HPlace E F)} (hs : IsClosedEquicharRankOneValuedField E O) (R : GoodReductionWithPlaces E O F Fb S)
    (W : HPlace (IsLocalRing.ResidueField O) Fb) : ∃ t : Fb, IsUnif W t := by
  have := hs.2.2.1
  exact (CBaseT_base (IsLocalRing.ResidueField O) Fb R.Gr.isFunField_reduction).2.1 W

theorem exists_isDivOf_of_goodReductionWithPlaces {S : Set (HPlace E F)} (hs : IsClosedEquicharRankOneValuedField E O) (R : GoodReductionWithPlaces E O F Fb S)
    (f : F) (hf : f ≠ 0) : ∃ D : HDiv E F, IsDivOf E F f D := by
  have := hs.1
  exact (CBaseT_base E F R.Gr.fun_F).2.2.1 f hf

section
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem isDivOf_apply_nonneg_of_mem₂ {f : L} {D : HDiv K L} (hD : IsDivOf K L f D) {V : HPlace K L}
    {t : L} (ht : IsUnif V t) (hf : f ∈ V.1) : 0 ≤ D V := by
  have h0 : 0 < V.1.valuation t := zero_lt_iff.2 (Voc_unif_ne_zero V ht)
  have h1 := (V.1.valuation_le_one_iff f).2 hf
  rw [hD V t ht] at h1
  exact (zpow_le_one_iff_right_of_lt_one₀ h0 ht.1).1 h1

theorem one_le_isDivOf_apply_of_valuation_lt_one {f : L} {D : HDiv K L} (hD : IsDivOf K L f D) {V : HPlace K L}
    {t : L} (ht : IsUnif V t) (hf : V.1.valuation f < 1) : 1 ≤ D V := by
  have h0 : 0 < V.1.valuation t := zero_lt_iff.2 (Voc_unif_ne_zero V ht)
  rw [hD V t ht] at hf
  by_contra hlt
  have h2 : V.1.valuation t ^ (0 : ℤ) ≤ V.1.valuation t ^ D V :=
    (zpow_le_zpow_iff_right_of_lt_one₀ h0 ht.1).2 (by omega)
  rw [zpow_zero] at h2
  exact absurd hf (not_lt.2 h2)

theorem isUnif_of_isDivOf_apply_eq_one {f : L} {D : HDiv K L} (hD : IsDivOf K L f D) {V : HPlace K L}
    {t : L} (ht : IsUnif V t) (h1 : D V = 1) : IsUnif V f := by
  have e : V.1.valuation f = V.1.valuation t := by rw [hD V t ht, h1, zpow_one]
  exact ⟨e ▸ ht.1, fun a ha => e ▸ ht.2 a ha⟩

theorem valuation_eq_one_of_isDivOf_apply_eq_zero {f : L} {D : HDiv K L} (hD : IsDivOf K L f D) {V : HPlace K L}
    {t : L} (ht : IsUnif V t) (h1 : D V = 0) : V.1.valuation f = 1 := by
  rw [hD V t ht, h1, zpow_zero]

theorem eq_one_of_isUnif_valuation_eq_zpow {x : L} {V : HPlace K L} {t : L} (ht : IsUnif V t) (hx : IsUnif V x)
    {n : ℤ} (h : V.1.valuation x = V.1.valuation t ^ n) : n = 1 := by
  have h0 : 0 < V.1.valuation t := zero_lt_iff.2 (Voc_unif_ne_zero V ht)
  have e : V.1.valuation x = V.1.valuation t := le_antisymm (ht.2 x hx.1) (hx.2 t ht.1)
  rw [e, ← zpow_one (V.1.valuation t), zpow_one] at h
  have h' : V.1.valuation t ^ (1 : ℤ) = V.1.valuation t ^ n := by rw [zpow_one]; exact h
  exact (zpow_right_injective₀ h0 (ne_of_lt ht.1) h').symm

theorem exists_valuation_sub_lt_one_of_deg_eq_one₂ (V : HPlace K L) (hV : V.deg = 1) (x : L)
    (hx : V.1.valuation x ≤ 1) : ∃ c : K, V.1.valuation (x - algebraMap K L c) < 1 := by
  let N := (V.max).comap V.ring.subtype
  let one : V.ring := ⟨1, V.1.one_mem⟩
  let xr : V.ring := ⟨x, (V.1.valuation_le_one_iff x).1 hx⟩
  have h1 : N.mkQ one ≠ 0 := by
    intro h
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
    have h' : V.1.valuation (1 : L) < 1 := h
    simp at h'
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ h1).1 hV (N.mkQ xr)
  rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hc
  have h2 : V.1.valuation (c • (1 : L) - x) < 1 := hc
  rw [Algebra.smul_def, mul_one, Valuation.map_sub_swap] at h2
  exact ⟨c, h2⟩

end

end FrobeniusTraceConstantExtension
end G
end PadicSections
