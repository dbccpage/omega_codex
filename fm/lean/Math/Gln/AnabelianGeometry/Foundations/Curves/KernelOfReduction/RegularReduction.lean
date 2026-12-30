import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.Statements
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.LinearEstimateStatement
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.RankOneStatements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.LocalEstimate
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties

namespace PadicSections
namespace G
namespace V

open PadicSections.V

open B

theorem unif_eqG {K L : Type} [Field K] [Field L] [Algebra K L] {V : HPlace K L} {a b : L}
    (ha : IsUnif V a) (hb : IsUnif V b) : V.1.valuation a = V.1.valuation b :=
  le_antisymm (hb.2 a ha.1) (ha.2 b hb.1)

theorem exponent_nonneg_of_mem_place {K L : Type} [Field K] [Field L] [Algebra K L] {V : HPlace K L} {a π : L}
    (hπ : IsUnif V π) {n : ℤ} (hv : V.1.valuation a = V.1.valuation π ^ n) (ha : a ∈ V.1) :
    0 ≤ n := by
  by_contra hn
  have h1 : V.1.valuation a ≤ 1 := (V.1.valuation_le_one_iff a).2 ha
  rw [hv] at h1
  have hπ0 : V.1.valuation π ≠ 0 := Voc_unif_ne_zero V hπ
  obtain ⟨m, hm⟩ : ∃ m : ℕ, -n = (m : ℤ) := ⟨(-n).toNat, by omega⟩
  have e : V.1.valuation π ^ n * V.1.valuation π ^ (m : ℤ) = 1 := by
    rw [← zpow_add₀ hπ0, ← hm, add_neg_cancel, zpow_zero]
  have hlt : V.1.valuation π ^ (m : ℤ) < 1 := by
    rw [zpow_natCast]; exact pow_lt_one₀ zero_le hπ.1 (by omega)
  have hpos : 0 < V.1.valuation π ^ n := zpow_pos (pos_iff_ne_zero.2 hπ0) n
  have h2 := mul_lt_mul_of_pos_left hlt hpos
  rw [e, mul_one] at h2
  exact absurd h1 (not_le.2 h2)

section NP

variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

open Classical in
theorem redDiv_applyG (G : GoodRed E O F Fb) (h : G.DegreeOnePlaceReductionUnique)
    (hdeg : ∀ V : HPlace E F, V.deg = 1) (D : HDiv E F)
    (W' : HPlace (IsLocalRing.ResidueField O) Fb) :
    G.redDiv2 h D W' = ∑ V ∈ D.support, if G.redPt2 h V (hdeg V) = W' then D V else 0 := by
  unfold GoodRed.redDiv2
  rw [Finsupp.liftAddHom_apply, Finsupp.sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun V _ => ?_
  rw [dif_pos (hdeg V), Finsupp.singleAddHom_apply, Finsupp.single_apply]

theorem red_mem_place_of_regular_on_residueDisc (hRU : Api_RedUnit2.{0}) (hB : CurveBasicProperties.{0}) (hcl : ClosedRk1G E O)
    (hR : PerfectField (IsLocalRing.ResidueField O)) (G : GoodRed E O F Fb) (hND : G.NoDefect)
    (h : G.DegreeOnePlaceReductionUnique) (W' : HPlace (IsLocalRing.ResidueField O) Fb) (a : F) (ha : a ∈ G.A)
    (hreg : ∀ V : HPlace E F, G.RedAt V W' → a ∈ V.1) : G.red a ∈ W'.1 := by
  have := hcl.1
  have : IsAlgClosed (IsLocalRing.ResidueField O) := hcl.2.2.2.1
  obtain ⟨-, hUF, hDF, -, -, hdegF, -⟩ := hB E F G.fun_F
  obtain ⟨-, hUb, -, -, -, -, -⟩ := hB (IsLocalRing.ResidueField O) Fb G.isFunField_reduction
  by_cases hlt : G.A.valuation a < 1
  · rw [(red_eq_zero_iff_valuation_lt_one G ha).2 hlt]; exact W'.1.zero_mem
  have ha1 : G.A.valuation a = 1 :=
    le_antisymm ((G.A.valuation_le_one_iff _).2 ha) (not_lt.1 hlt)
  have ha0 : a ≠ 0 := by intro h0; rw [h0, map_zero] at ha1; exact zero_ne_one ha1
  obtain ⟨D, hD⟩ := hDF a ha0
  have hred := hRU E O F Fb hR G hND h a D ha ha1 hD (fun V _ => hdegF V)
  obtain ⟨τ, hτ⟩ := hUb W'
  have hv := hred W' τ hτ
  have hn : 0 ≤ G.redDiv2 h D W' := by
    rw [redDiv_applyG G h hdegF]
    refine Finset.sum_nonneg fun V _ => ?_
    split_ifs with hVW
    · obtain ⟨π, hπ⟩ := hUF V
      have hRA : G.RedAt V W' := by
        rw [← hVW]; exact (h V (hdegF V)).1.choose_spec.1
      exact exponent_nonneg_of_mem_place hπ (hD V π hπ) (hreg V hRA)
    · exact le_rfl
  rw [← W'.1.valuation_le_one_iff, hv]
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hn
  rw [hm, zpow_natCast]
  exact pow_le_one₀ zero_le hτ.1.le

end NP

end V
end G
end PadicSections
