import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDescent.Approximation
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDescent.FromApproximation
import Gln.AnabelianGeometry.Foundations.Valuations.Defectless.RationalFunctionNormalization
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

theorem R_eq_zero_of_valuation_lt_one {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
    (M : GaussModel b F) (j : Fin M.n) (a : M.V j) (ha : (M.V j).valuation (a : F) < 1) : M.R j a = 0 := by
  by_contra hne
  have _ := (M.rd j).2.1
  have hu : IsUnit a := isUnit_of_map_unit (M.R j) a (isUnit_iff_ne_zero.2 hne)
  exact absurd ((ValuationSubring.valuation_eq_one_iff _ a).1 hu) (ne_of_lt ha)

theorem residueApproximation_of_m0 (hM0 : M0) : ResidueApproximation₂ := by
  intro l _ Ω κ F _ _ _ _ b M g
  have hc : CharP κ l := ((hM0 l Ω F).2 κ b).1
  have hz : ∀ i, ∃ z : M.V i, M.R i z = g i := fun i => (M.rd i).2.2.1 (g i)
  choose z hz using hz
  have hw := fun i => exists_weak_approximation_integral M hc i (z i).2
  choose w hwV hwi hwj using hw
  refine ⟨∑ i, w i, fun j => ⟨sum_mem (fun i _ => hwV i j), ?_⟩⟩
  rw [red_eq_R_of_mem₂ M (sum_mem (fun i _ => hwV i j))]
  have e1 : (⟨∑ i, w i, sum_mem (fun i _ => hwV i j)⟩ : M.V j) = ∑ i, (⟨w i, hwV i j⟩ : M.V j) := by
    apply Subtype.ext; simp
  rw [e1, map_sum, Finset.sum_eq_single j]
  · have e2 : (⟨w j, hwV j j⟩ : M.V j) = z j + ⟨w j - z j, sub_mem (hwV j j) (z j).2⟩ := by
      apply Subtype.ext; simp
    rw [e2, map_add, R_eq_zero_of_valuation_lt_one M j ⟨w j - z j, sub_mem (hwV j j) (z j).2⟩ (hwi j), add_zero, hz]
  · intro i _ hij
    exact R_eq_zero_of_valuation_lt_one M j _ (hwj i j (Ne.symm hij))
  · intro h; exact absurd (Finset.mem_univ j) h

theorem tcr_of_m0_of_m7 (hM0 : M0) (hM7 : M7) : TCr := tcr_of_residueApproximation hM0 hM7 (residueApproximation_of_m0 hM0)
end PadicSections.G.LocalCurveModels
