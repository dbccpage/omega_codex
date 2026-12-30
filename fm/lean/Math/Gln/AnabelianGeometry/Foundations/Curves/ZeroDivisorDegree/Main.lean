import Gln.AnabelianGeometry.Foundations.Curves.ZeroDivisorDegree.RationalSubfieldElements

noncomputable section
open scoped Classical
open Polynomial

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem sum_zeros_deg_le_finrank_adjoin (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (hK : B.IsFunField ka K) (a : K) (hta : Transcendental ka a) (c : ka) (D : B.HDiv ka K)
    (hD : B.IsDivOf ka K (a - algebraMap ka K c) D) :
    ∑ x ∈ D.support.filter (fun x => 0 < D x), D x * (x.deg : ℤ) ≤
      Module.finrank (IntermediateField.adjoin ka ({a} : Set K)) K := by
  have hB := FunctionFieldLFunctionRoots.base_holds ka K hK
  have hfd : FiniteDimensional (IntermediateField.adjoin ka ({a} : Set K)) K :=
    UnramifiedCoverNorm.finiteDimensional_adjoin_simple_of_isAlgebraic ka K a hK.1 (AddLValEmbB.algOver hK a hta)
  set Z := D.support.filter (fun x => 0 < D x) with hZ
  have hZpos : ∀ y : Z, 0 < D y.1 := fun y => (Finset.mem_filter.1 y.2).2
  set tt : B.HPlace ka K → K := fun V => Classical.choose (hB.1 V) with htt
  have htt1 : ∀ V, B.IsUnif V (tt V) := fun V => Classical.choose_spec (hB.1 V)
  set e : Z → ℕ := fun y => (D y.1).toNat with he
  have hee : ∀ y : Z, ((e y : ℕ) : ℤ) = D y.1 := fun y => Int.toNat_of_nonneg (hZpos y).le
  have hzr : ∀ y : Z, y.1.1.valuation (a - algebraMap ka K c) < 1 := fun y => by
    rw [hD y.1 (tt y.1) (htt1 y.1)]; exact zpow_lt (htt1 y.1).1 (hZpos y)
  have heu : ∀ y : Z, y.1.1.valuation (a - algebraMap ka K c) = y.1.1.valuation (tt y.1) ^ e y :=
    fun y => by rw [hD y.1 (tt y.1) (htt1 y.1), ← hee y, zpow_natCast]
  choose β hβ hβi using fun y : Z => exists_residue_independent_family_deg y.1 (hB.2.2.2.2.2.2.1 y.1).1
  set M : ℤ := ∑ y ∈ Z, D y with hM
  have hMe : ∀ y : Z, ((e y : ℕ) : ℤ) ≤ M := fun y => by
    rw [hee y, hM]
    exact Finset.single_le_sum (f := fun y => D y) (fun x hx => (Finset.mem_filter.1 hx).2.le) y.2
  have hbound : ∀ (y : Z) (w : K), y.1.1.valuation w ≤ y.1.1.valuation (tt y.1) ^ M →
      y.1.1.valuation w ≤ y.1.1.valuation (tt y.1) ^ e y := fun y w h => by
    refine le_trans h ?_
    rw [← zpow_natCast]
    exact UltralimitFunctionField.zpow_le_zpow_of_lt_one_of_ge (PadicSections.B.Voc_unif_ne_zero _ (htt1 y.1)) (htt1 y.1).1 (hMe y)
  set av : (Σ y : Z, Fin (e y) × Fin y.1.deg) → B.HPlace ka K → K := fun i V =>
    if V = i.1.1 then tt i.1.1 ^ (i.2.1 : ℕ) * β i.1 i.2.2 else 0 with hav
  choose z hz using fun i => hB.2.2.2.2.2.2.2.1 Z (av i) tt M (fun V _ => htt1 V)
  have hli := zerosAdjoinElement_indep hta (fun y : Z => y.1) hzr (fun y => tt y.1) (fun y => htt1 y.1) e heu
    β hβ hβi z (fun i => hbound i.1 _ (by
      have h := hz i i.1.1 i.1.2
      have h2 : av i i.1.1 = tt i.1.1 ^ (i.2.1 : ℕ) * β i.1 i.2.2 := if_pos rfl
      rwa [h2] at h))
    (fun i y hy => hbound y _ (by
      have h := hz i y.1 y.2
      have hne : y.1 ≠ i.1.1 := fun h2 => hy (Subtype.ext h2)
      have h2 : av i y.1 = 0 := if_neg hne
      rwa [h2, sub_zero] at h))
  have hc := hli.fintype_card_le_finrank
  rw [Fintype.card_sigma] at hc
  simp only [Fintype.card_prod, Fintype.card_fin] at hc
  have hc2 : ((∑ y : Z, e y * y.1.deg : ℕ) : ℤ) ≤
      (Module.finrank (IntermediateField.adjoin ka ({a} : Set K)) K : ℤ) := by exact_mod_cast hc
  refine le_trans (le_of_eq ?_) hc2
  push_cast
  rw [← Finset.sum_coe_sort Z]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [hee y]

theorem zerosDegreeEqFinrank_holds : ZerosDegreeEqFinrank := by
  intro ka K _ _ _ _ hK a hta c D hD
  refine le_antisymm (sum_zeros_deg_le_finrank_adjoin ka K hK a hta c D hD) ?_
  rw [← divisorPosPart_deg]
  exact finrank_adjoin_le_deg_divisorPosPart hK a hta c D hD

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
