import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfUnits.FromSinglePole
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfUnits.SinglePoleStatements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.GoodReduction.DegreeDrop
import Gln.AnabelianGeometry.Foundations.Curves.Curves.GoodReduction.TranscendentalLift
import Gln.AnabelianGeometry.Foundations.Ordinarity.NonHyperelliptic.Uniformizer

noncomputable section

namespace PadicSections
namespace G
namespace K

open PadicSections.K

open B V

theorem valuation_zpow_le_zpow_iff_of_isUnif {K L : Type} [Field K] [Field L] [Algebra K L] {V : HPlace K L} {t : L}
    (ht : IsUnif V t) {a b : ℤ} : V.1.valuation t ^ a ≤ V.1.valuation t ^ b ↔ b ≤ a :=
  zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 (Voc_unif_ne_zero V ht)) ht.1

theorem RUnitSPole_nonnegG {K L : Type} [Field K] [Field L] [Algebra K L] {f : L}
    {D : HDiv K L} (hD : IsDivOf K L f D) {V : HPlace K L} {t : L} (ht : IsUnif V t)
    (hf : f ∈ V.1) : 0 ≤ D V := by
  have h1 : V.1.valuation f ≤ 1 := (V.1.valuation_le_one_iff f).2 hf
  exact (valuation_zpow_le_zpow_iff_of_isUnif ht (a := D V) (b := 0)).1 (by rw [zpow_zero, ← hD V t ht]; exact h1)

theorem RUnitSPole_boundG {K L : Type} [Field K] [Field L] [Algebra K L] {f : L}
    {D : HDiv K L} (hD : IsDivOf K L f D) {V : HPlace K L} {t : L} (ht : IsUnif V t) {m : ℤ}
    (hL : InL (Finsupp.single V m) f) : -m ≤ D V := by
  have h1 := hL V t ht
  rw [Finsupp.single_eq_same, hD V t ht] at h1
  exact (valuation_zpow_le_zpow_iff_of_isUnif ht).1 h1

theorem coeff_mul_deg_le_deg_of_nonneg {K L : Type} [Field K] [Field L] [Algebra K L] (D : HDiv K L)
    (h : ∀ V, 0 ≤ D V) (W : HPlace K L) : D W * (W.deg : ℤ) ≤ D.deg := by
  classical
  unfold HDiv.deg Finsupp.sum
  by_cases hW : W ∈ D.support
  · exact Finset.single_le_sum (f := fun V => D V * (V.deg : ℤ))
      (fun V _ => mul_nonneg (h V) (Int.natCast_nonneg _)) hW
  · rw [Finsupp.notMem_support_iff.1 hW, zero_mul]
    exact Finset.sum_nonneg fun V _ => mul_nonneg (h V) (Int.natCast_nonneg _)

theorem RUnitSPole_deg_singleG {K L : Type} [Field K] [Field L] [Algebra K L] (V : HPlace K L)
    (c : ℤ) : HDiv.deg (Finsupp.single V c : HDiv K L) = c * (V.deg : ℤ) := by
  unfold HDiv.deg
  exact Finsupp.sum_single_index (zero_mul _)

theorem singlePoleReductionBound_of_poleDegree (hP : PadicSections.O.PoleDegreeEqFieldDegree.{0}) : SinglePoleReductionBound := by
  intro E _ O F _ _ Fb _ _ hC G hN h V₀ hV₀ ψ m hψA hreg hL
  have : IsAlgClosed E := hC.1
  have : IsAlgClosed (IsLocalRing.ResidueField O) := hC.2.2.2.1
  have hW₀ : G.RedAt V₀ (G.redPt2 h V₀ hV₀) ∧ (G.redPt2 h V₀ hV₀).deg = 1 :=
    (h V₀ hV₀).1.choose_spec
  have hoff : ∀ W, W ≠ G.redPt2 h V₀ hV₀ → G.red ψ ∈ W.1 := by
    intro W hW
    by_contra hn
    exact hW ((h V₀ hV₀).2 W _ ⟨ψ, hψA, hreg, hn⟩ hW₀.1)
  intro W t ht
  by_cases hWW : W = G.redPt2 h V₀ hV₀
  swap
  · rw [Finsupp.single_eq_of_ne hWW, neg_zero, zpow_zero]
    exact (W.1.valuation_le_one_iff _).2 (hoff W hWW)
  subst hWW
  rw [Finsupp.single_eq_same]
  by_cases hr0 : G.red ψ ∈ (G.redPt2 h V₀ hV₀).1
  · have h1 := ((G.redPt2 h V₀ hV₀).1.valuation_le_one_iff _).2 hr0
    refine h1.trans ?_
    rw [← zpow_zero ((G.redPt2 h V₀ hV₀).1.valuation t)]
    exact (valuation_zpow_le_zpow_iff_of_isUnif ht).2 (by omega)
  have htr : Transcendental (IsLocalRing.ResidueField O) (G.red ψ) := by
    intro halg
    obtain ⟨c, hc⟩ := G.isFunField_reduction.2.2 _ halg
    exact hr0 (hc ▸ (G.redPt2 h V₀ hV₀).2.1 c)
  have hDD := RDegDrop_main E O F Fb hC.1 G hN ψ hψA htr
  have htrE : Transcendental E ψ := RDegDropT_tr G ψ hψA htr
  obtain ⟨⟨D, hD⟩, hPD⟩ := hP E F G.fun_F ψ htrE
  have hdegF := (hPD D hD).2
  obtain ⟨⟨Db, hDb⟩, hPDb⟩ := hP (IsLocalRing.ResidueField O) Fb G.isFunField_reduction (G.red ψ) htr
  have hdegFb := (hPDb Db hDb).2
  have hpoleF : PadicSections.O.DivisorPolePart₂ D = Finsupp.single V₀ (PadicSections.O.DivisorPolePart₂ D V₀) := by
    ext V
    by_cases hV : V = V₀
    · subst hV; rw [Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne hV, PadicSections.O.poleDivisor_apply₃]
      obtain ⟨s, hs⟩ := PadicSections.O.uniformizersExist_holds E F G.fun_F V
      have := RUnitSPole_nonnegG hD hs (hreg V hV)
      omega
  obtain ⟨s₀, hs₀⟩ := PadicSections.O.uniformizersExist_holds E F G.fun_F V₀
  have hb0 := RUnitSPole_boundG hD hs₀ hL
  have hp0 := PadicSections.O.poleDivisor_apply₃ D V₀
  rw [hpoleF, RUnitSPole_deg_singleG, hV₀] at hdegF
  have hFb := coeff_mul_deg_le_deg_of_nonneg (PadicSections.O.DivisorPolePart₂ Db) (PadicSections.O.poleDivisor_nonneg₂ Db)
    (G.redPt2 h V₀ hV₀)
  rw [hW₀.2] at hFb
  have hge := PadicSections.O.pole_ge Db (G.redPt2 h V₀ hV₀)
  have hle := hDD.2
  rw [hDb _ t ht]
  exact (valuation_zpow_le_zpow_iff_of_isUnif ht).2 (by push_cast at *; omega)

end K
end G
end PadicSections
