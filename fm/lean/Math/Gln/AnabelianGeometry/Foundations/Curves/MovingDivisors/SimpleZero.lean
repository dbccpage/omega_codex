import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.SimpleZeroFunction
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
theorem exists_function_simple_zero_in_chart (hM1 : M1) (hM2 : M2) (hCn : ModelConstantsStatement) (M : GaussModel b F) (i0 : Fin M.n) (W : HPlace κ (M.Fb i0))
    (P : HPlace Ω F) (hw : M.Gd ⟨i0, W⟩) (hwa : M.red i0 M.t ∈ W.1) (hP : M.PlaceReducesTo₂ P ⟨i0, W⟩) :
    ∃ (g1 : F) (E1 : HDiv Ω F) (E0 : HDiv κ (M.Fb i0)), g1 ∈ IntegralOverChart b M.t ∧ IsPrincipalDivisorOf g1 E1 ∧ (M.V i0).valuation g1 = 1 ∧
      E1 P = 1 ∧ (∀ R, R ≠ P → M.PlaceReducesTo₂ R ⟨i0, W⟩ → E1 R = 0) ∧ IsPrincipalDivisorOf (M.red i0 g1) E0 ∧ E0 W = 1 ∧
      ∀ R (w' : M.SpecialFibrePlace), M.red w'.1 M.t ∈ w'.2.1 → M.PlaceReducesTo₂ R w' → 0 ≤ E1 R := by
  have hΩ := LtL_algClosed b
  have hunif : ∀ R : HPlace Ω F, ∃ t, IsUnif R t := fun R => PadicSections.G.SUnitFiniteGeneration.unif_ex M.ff.1 R
  have hch : M.ch ⟨i0, W⟩ = M.t := by unfold GaussModel.ch; rw [if_pos hwa]
  obtain ⟨a, ha, hau⟩ := hw.2
  have haT : a ∈ IntegralOverChart b M.t := hch ▸ ha
  obtain ⟨c, hcP, hcW⟩ := hP a ha
  have hr : b.r c = 0 := PoleOfReducedParameter.value_eq_zero_of_valuation_lt_one W _ _ hcW hau.1
  have hM1t := (hM1 l Ω κ F b M M.t (Or.inl rfl)).1
  have hgs : ∀ i (d : Ω), algebraMap Ω F d ∈ M.V i ↔ d ∈ b.O := fun i d => ((M.ff.2.2.2 (M.V i)).2 ⟨i, rfl⟩).1 d
  let g1 := a - algebraMap Ω F c
  have hg1T : g1 ∈ IntegralOverChart b M.t := IsIntegral.sub haT (SmallValueFunction.algebraMap_mem_integral₂ c)
  have hg1V : ∀ i, g1 ∈ M.V i := ((hM1t g1).1 hg1T).1
  have haV : ∀ i, a ∈ M.V i := ((hM1t a).1 haT).1
  have hred : M.red i0 g1 = M.red i0 a := by
    rw [ReductionSubtraction.reduction_sub i0 a _ (haV i0) ((hgs i0 c).2 c.2), ReductionMultiplicativity.reduction_algebraMap i0 c ((hgs i0 c).2 c.2), hr, map_zero, sub_zero]
  have hra0 : M.red i0 a ≠ 0 := fun h => Voc_unif_ne_zero W hau (by rw [h, map_zero])
  have hv1 : (M.V i0).valuation g1 = 1 := by
    by_contra hne
    have hlt : (M.V i0).valuation g1 < 1 := lt_of_le_of_ne (((M.V i0).valuation_le_one_iff _).2 (hg1V i0)) hne
    exact hra0 (hred ▸ SmallValueFunction.reduction_eq_zero_of_valuation_lt_one i0 g1 (hg1V i0) hlt)
  have hg10 : g1 ≠ 0 := fun h => by rw [h, map_zero] at hv1; exact zero_ne_one hv1
  obtain ⟨E1, hE1⟩ := (PadicSections.V.CBaseT_base Ω F M.ff.1).2.2.1 g1 hg10
  have : IsAlgClosed κ := b.ok.1.2.1
  obtain ⟨E0, hE0⟩ := (PadicSections.V.CBaseT_base κ (M.Fb i0) (M.rd i0).1).2.2.1 (M.red i0 g1) (hred ▸ hra0)
  have hE0W : E0 W = 1 := by
    have h1 := hE0 W _ (hred ▸ hau)
    rw [hred] at h1
    conv_lhs at h1 => rw [← zpow_one (W.1.valuation (M.red i0 a))]
    have a1 := (valuation_zpow_le_zpow_iff_of_isUnif₂ hau _ _).1 h1.le
    have a2 := (valuation_zpow_le_zpow_iff_of_isUnif₂ hau _ _).1 h1.ge
    omega
  have hsum := ReductionSubtraction.degree_on_residueDisc_eq_order_reduction hM1 hM2 hCn g1 E1 ⟨hg10, hE1⟩ i0 W hw E0 ⟨hred ▸ hra0, hE0⟩
  rw [hE0W] at hsum
  have hregA : ∀ R (w' : M.SpecialFibrePlace), M.red w'.1 M.t ∈ w'.2.1 → M.PlaceReducesTo₂ R w' → 0 ≤ E1 R := by
    intro R w' hw' hR
    obtain ⟨t, ht⟩ := hunif R
    exact (DivisorOrderValuation.mem_place_iff_ord_nonneg hE1 R t ht).1 (((hM1t g1).1 hg1T).2 R (PoleOfReducedParameter.tin w' hw' R hR))
  have hE1P : 1 ≤ E1 P := by
    obtain ⟨t, ht⟩ := hunif P
    exact (DivisorOrderValuation.valuation_lt_one_iff_ord_pos hE1 P t ht).1 hcP
  have hPs : P ∈ E1.support := by rw [Finsupp.mem_support_iff]; omega
  have hsplit : (E1.sum fun R n => if M.PlaceReducesTo₂ R ⟨i0, W⟩ then n else 0) =
      E1 P + ∑ R ∈ E1.support.erase P, (if M.PlaceReducesTo₂ R ⟨i0, W⟩ then E1 R else 0) := by
    simp only [Finsupp.sum]
    rw [← Finset.add_sum_erase _ _ hPs, if_pos hP]
  have hrest : ∀ R ∈ E1.support.erase P, 0 ≤ (if M.PlaceReducesTo₂ R ⟨i0, W⟩ then E1 R else 0) := by
    intro R _
    split_ifs with h
    · exact hregA R ⟨i0, W⟩ hwa h
    · exact le_rfl
  have hrs := Finset.sum_nonneg hrest
  rw [hsplit] at hsum
  have hE1P1 : E1 P = 1 := by omega
  have hrest0 := (Finset.sum_eq_zero_iff_of_nonneg hrest).1 (by omega)
  have hothers : ∀ R, R ≠ P → M.PlaceReducesTo₂ R ⟨i0, W⟩ → E1 R = 0 := by
    intro R hRP hR
    by_cases hRs : R ∈ E1.support
    · have := hrest0 R (Finset.mem_erase.2 ⟨hRP, hRs⟩)
      rwa [if_pos hR] at this
    · exact Finsupp.notMem_support_iff.1 hRs
  exact ⟨g1, E1, E0, hg1T, ⟨hg10, hE1⟩, hv1, hE1P1, hothers, ⟨hred ▸ hra0, hE0⟩, hE0W, hregA⟩
end PadicSections.G.LocalCurveModels
