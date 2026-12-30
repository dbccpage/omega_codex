import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.HenselNormLifting.FinsuppFibreCount
import Gln.AnabelianGeometry.Foundations.Curves.HenselNormLifting.ZeroDivisorDegree
import Gln.AnabelianGeometry.Foundations.Curves.HenselNormLifting.HenselEquations
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.ClassRepresentation
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

section
variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

theorem pos_iff_valuation_lt_one_and_nonneg_iff {K L : Type} [Field K] [Field L] [Algebra K L] {V : HPlace K L} {π x : L}
    (hπ : IsUnif V π) {n : ℤ} (hx : V.1.valuation x = V.1.valuation π ^ n) :
    (0 < n ↔ V.1.valuation x < 1) ∧ (0 ≤ n ↔ V.1.valuation x ≤ 1) := by
  have h0 : 0 < V.1.valuation π := zero_lt_iff.2 (Voc_unif_ne_zero V hπ)
  rw [hx, zpow_lt_one_iff_right_of_lt_one₀ h0 hπ.1, zpow_le_one_iff_right_of_lt_one₀ h0 hπ.1]
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem adjoin_sub_algebraMap {K L : Type} [Field K] [Field L] [Algebra K L] (x : L) (c : K) :
    IntermediateField.adjoin K ({x - algebraMap K L c} : Set L) =
      IntermediateField.adjoin K ({x} : Set L) := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact sub_mem (IntermediateField.mem_adjoin_simple_self K x)
      (IntermediateField.algebraMap_mem _ c)
  · rw [IntermediateField.adjoin_simple_le_iff]
    have h := add_mem (IntermediateField.mem_adjoin_simple_self K (x - algebraMap K L c))
      (IntermediateField.algebraMap_mem (IntermediateField.adjoin K ({x - algebraMap K L c} : Set L)) c)
    simpa using h

theorem transcendental_sub_algebraMap {K L : Type} [Field K] [Field L] [Algebra K L] (hL : IsFunField K L)
    {x : L} (hx : Transcendental K x) (c : K) : Transcendental K (x - algebraMap K L c) := by
  intro hu
  obtain ⟨d, hd⟩ := hL.2.2 _ hu
  apply hx
  have : x = algebraMap K L (d + c) := by rw [map_add, hd, sub_add_cancel]
  rw [this]
  exact isAlgebraic_algebraMap _

theorem red_sub_algebraMap (G : GoodRed E O F Fb) {x : F} (hx : x ∈ G.A) (c : O) :
    x - algebraMap E F (c : E) ∈ G.A ∧ G.red (x - algebraMap E F (c : E)) =
      G.red x - algebraMap (IsLocalRing.ResidueField O) Fb (IsLocalRing.residue O c) := by
  have hc : algebraMap E F (c : E) ∈ G.A := (G.int_iff _).2 c.2
  have hm : x - algebraMap E F (c : E) ∈ G.A := G.A.sub_mem hx hc
  refine ⟨hm, ?_⟩
  rw [Defs_red_mem G hm, Defs_red_mem G hx, ← G.res_const _ c.2, ← map_sub]
  rfl

end

section
variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

theorem fibre_reduction (hRU : Api_RedUnit5G.{0}) (hset : IsClosedEquicharRankOneValuedField E O) (hall : AllDegOne E F)
    (G : GoodRed E O F Fb) (hnd : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique) {t : F} (htA : t ∈ G.A)
    (htr : Transcendental (IsLocalRing.ResidueField O) (G.red t))
    [FiniteDimensional (IntermediateField.adjoin E ({t} : Set F)) F]
    [Algebra.IsSeparable (IntermediateField.adjoin E ({t} : Set F)) F]
    [FiniteDimensional (IntermediateField.adjoin (IsLocalRing.ResidueField O) ({G.red t} : Set Fb)) Fb]
    [Algebra.IsSeparable (IntermediateField.adjoin (IsLocalRing.ResidueField O) ({G.red t} : Set Fb)) Fb]
    (hrank : Module.finrank (IntermediateField.adjoin E ({t} : Set F)) F =
      Module.finrank (IntermediateField.adjoin (IsLocalRing.ResidueField O) ({G.red t} : Set Fb)) Fb)
    (hpole : ∀ V : HPlace E F, t ∉ V.1 → G.red t ∉ (G.redPt2 h V (hall V)).1) (a : O) :
    (∀ V : HPlace E F, V.1.valuation (t - algebraMap E F (a : E)) < 1 →
      (G.redPt2 h V (hall V)).1.valuation
        (G.red t - algebraMap (IsLocalRing.ResidueField O) Fb (IsLocalRing.residue O a)) < 1) ∧
    ∀ W : HPlace (IsLocalRing.ResidueField O) Fb,
      IsUnif W (G.red t - algebraMap (IsLocalRing.ResidueField O) Fb (IsLocalRing.residue O a)) →
      ∃ V : HPlace E F, V.1.valuation (t - algebraMap E F (a : E)) < 1 ∧
        G.redPt2 h V (hall V) = W ∧ ∀ V' : HPlace E F,
          V'.1.valuation (t - algebraMap E F (a : E)) < 1 → G.redPt2 h V' (hall V') = W → V' = V := by
  classical
  have hEac : IsAlgClosed E := hset.1
  have hkac : IsAlgClosed (IsLocalRing.ResidueField O) := hset.2.2.1
  obtain ⟨-, hunifE, hdivE, -, -, -, -⟩ := CBaseT_base E F G.fun_F
  obtain ⟨-, hunifB, -, -, -, -, -⟩ := CBaseT_base _ Fb G.isFunField_reduction
  have ht : Transcendental E t := by
    intro hta
    obtain ⟨c, hc⟩ := G.fun_F.2.2 t hta
    have hcO : c ∈ O := (G.int_iff c).1 (hc ▸ htA)
    apply htr
    rw [← hc, Defs_red_mem G ((G.int_iff c).2 hcO), G.res_const c hcO]
    exact isAlgebraic_algebraMap _
  obtain ⟨huA, hured⟩ := red_sub_algebraMap G htA a
  have hut := transcendental_sub_algebraMap G.fun_F ht (a : E)
  have hubt := transcendental_sub_algebraMap G.isFunField_reduction htr (IsLocalRing.residue O a)
  have heq := adjoin_sub_algebraMap t (a : E)
  have heqb := adjoin_sub_algebraMap (G.red t) (IsLocalRing.residue O a)
  generalize hu : t - algebraMap E F (a : E) = u at huA hured hut heq ⊢
  generalize hub : G.red t - algebraMap (IsLocalRing.ResidueField O) Fb (IsLocalRing.residue O a) = ub
    at hured hubt heqb ⊢
  haveI : FiniteDimensional (IntermediateField.adjoin E ({u} : Set F)) F := by
    rw [heq]; infer_instance
  haveI : Algebra.IsSeparable (IntermediateField.adjoin E ({u} : Set F)) F := by
    rw [heq]; infer_instance
  haveI : FiniteDimensional
      (IntermediateField.adjoin (IsLocalRing.ResidueField O) ({ub} : Set Fb)) Fb := by
    rw [heqb]; infer_instance
  haveI : Algebra.IsSeparable
      (IntermediateField.adjoin (IsLocalRing.ResidueField O) ({ub} : Set Fb)) Fb := by
    rw [heqb]; infer_instance
  have hu0 : u ≠ 0 := fun h0 => hut (h0 ▸ isAlgebraic_zero)
  have hub0 : ub ≠ 0 := fun h0 => hubt (h0 ▸ isAlgebraic_zero)
  have hv : G.A.valuation u = 1 := by
    refine le_antisymm ((G.A.valuation_le_one_iff u).2 huA) (not_lt.1 fun hlt => hub0 ?_)
    rw [← hured, Defs_red_mem G huA]
    exact (G.res_eq_zero _).2 hlt
  obtain ⟨Du, hDu⟩ := hdivE u hu0
  have hRd := hRU E O F Fb (closedRankOne_of_isClosedEquicharValuedField hset) inferInstance G hnd h u Du huA hv hDu
    (fun V _ => hall V)
  rw [hured] at hRd
  have hZ := sum_zeros_eq_finrank_adjoin G.fun_F hut Du hDu
  have hZb := sum_zeros_eq_finrank_adjoin G.isFunField_reduction hubt (G.redDiv2 h Du) hRd
  have hm : Module.finrank (IntermediateField.adjoin E ({u} : Set F)) F =
      Module.finrank (IntermediateField.adjoin (IsLocalRing.ResidueField O) ({ub} : Set Fb)) Fb := by
    rw [heq, heqb, hrank]
  rw [hm] at hZ
  have hposE : ∀ V : HPlace E F, 0 < Du V ↔ V.1.valuation u < 1 := by
    intro V
    obtain ⟨π, hπ⟩ := hunifE V
    exact (pos_iff_valuation_lt_one_and_nonneg_iff hπ (hDu V π hπ)).1
  have hposB : ∀ W : HPlace (IsLocalRing.ResidueField O) Fb,
      0 < G.redDiv2 h Du W ↔ W.1.valuation ub < 1 := by
    intro W
    obtain ⟨π, hπ⟩ := hunifB W
    exact (pos_iff_valuation_lt_one_and_nonneg_iff hπ (hRd W π hπ)).1
  have hreg : ∀ V : HPlace E F, (G.redPt2 h V (hall V)).1.valuation ub < 1 → 0 ≤ Du V := by
    intro V hV
    have htV : t ∈ V.1 := by
      by_contra hn
      apply hpole V hn
      have e : G.red t = ub + algebraMap (IsLocalRing.ResidueField O) Fb (IsLocalRing.residue O a) := by
        rw [← hub]; ring
      rw [e]
      exact add_mem (((G.redPt2 h V (hall V)).1.valuation_le_one_iff _).1 hV.le)
        ((G.redPt2 h V (hall V)).2.1 _)
    have huV : u ∈ V.1 := by
      rw [← hu]
      exact sub_mem htV (V.2.1 _)
    obtain ⟨π, hπ⟩ := hunifE V
    exact (pos_iff_valuation_lt_one_and_nonneg_iff hπ (hDu V π hπ)).2.2 ((V.1.valuation_le_one_iff _).2 huV)
  obtain ⟨hA, hB⟩ := finsupp_eq_sum_fibre (fun V => G.redPt2 h V (hall V)) Du (G.redDiv2 h Du)
    (fun V => V.1.valuation u < 1) (fun W => W.1.valuation ub < 1) _
    (fun W => PadicSections.G.V.redDiv_apply_eq_sum_support G h hall Du W) hposE hreg hposB hZ hZb
  refine ⟨hB, fun W hW => ?_⟩
  have hW1 : G.redDiv2 h Du W = 1 := by
    have h0 : 0 < W.1.valuation ub := zero_lt_iff.2 (Voc_unif_ne_zero W hW)
    have e : W.1.valuation ub ^ (1 : ℤ) = W.1.valuation ub ^ (G.redDiv2 h Du W) := by
      rw [zpow_one]; exact hRd W ub hW
    exact (zpow_right_injective₀ h0 (ne_of_lt hW.1) e).symm
  rw [hA W hW.1] at hW1
  obtain ⟨V0, hV0S, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hW1 ▸ one_ne_zero)
  have hmem := Finset.mem_filter.1 hV0S
  refine ⟨V0, hmem.2.1, hmem.2.2, fun V1 hV1 hV1W => ?_⟩
  by_contra hne
  have hV1S : V1 ∈ Du.support.filter (fun V => V.1.valuation u < 1 ∧ G.redPt2 h V (hall V) = W) :=
    Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 (ne_of_gt ((hposE V1).2 hV1)), hV1, hV1W⟩
  have hsub : ({V0, V1} : Finset (HPlace E F)) ⊆
      Du.support.filter (fun V => V.1.valuation u < 1 ∧ G.redPt2 h V (hall V) = W) := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hV0S
    · exact hV1S
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun x hx _ => le_of_lt ((hposE x).2 (Finset.mem_filter.1 hx).2.1))
  rw [Finset.sum_pair (Ne.symm hne), hW1] at hle
  have h3 := (hposE V0).2 hmem.2.1
  have h4 := (hposE V1).2 hV1
  omega

end

end G
end PadicSections
