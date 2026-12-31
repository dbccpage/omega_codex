import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SeriesEvaluation.ValuesAtPlace
import Gln.AnabelianGeometry.Foundations.Curves.SeriesEvaluation.OneVariableSeries

noncomputable section

namespace PadicSections
namespace G
namespace BlockEvaluationNonvanishing
open PadicSections.B PadicSections.O UniformizerSeriesValues SingleVariableSeries

variable {k F : Type} [Field k] [Field F] [Algebra k F] {g q : ℕ}

def MixedBlockMatrix (h : Fin g × Fin q → Fin g × Fin q → F) (ah : Fin g × Fin q → Fin g → Fin q → ℕ → k)
    (S : Finset (Fin g)) (z : Fin g → HPlace k F) :
    Matrix (Fin g × Fin q) (Fin g × Fin q) (MvPowerSeries (Fin g) k) :=
  Matrix.of fun r i => if i.1 ∈ S then MvPowerSeries.C (ev (z i.1) (h r i))
    else HPsEnt 1 i.1 0 (ah r i.1 i.2)

theorem step (b : Fin g → HPlace k F) (T : Fin g → F) (hT : ∀ j, IsUnif (b j) (T j))
    (h : Fin g × Fin q → Fin g × Fin q → F) (ah : Fin g × Fin q → Fin g → Fin q → ℕ → k)
    (hser : ∀ r i, IsSer (b i.1) (T i.1) (h r i) (ah r i.1 i.2))
    (Good : Set (HPlace k F)) (hGood : ∀ E : Set (HPlace k F), E.Finite → ∃ V ∈ Good, V ∉ E)
    (hreg : ∀ V ∈ Good, V.deg = 1 ∧ ∀ r i, V.1.valuation (h r i) ≤ 1)
    (hfin : ∀ f : F, f ≠ 0 → {V : HPlace k F | V.1.valuation f ≠ 1}.Finite)
    (S : Finset (Fin g)) (m : Fin g) (hm : m ∉ S) (z : Fin g → HPlace k F)
    (hdet : (MixedBlockMatrix h ah S z).det ≠ 0) :
    ∃ w ∈ Good, w ∉ z '' S ∧ (MixedBlockMatrix h ah (insert m S) (Function.update z m w)).det ≠ 0 := by
  classical
  set N := MixedBlockMatrix h ah S z with hN
  let P : Fin g × Fin q → Prop := fun i => i.1 = m
  let Aσ : Equiv.Perm (Fin g × Fin q) → MvPowerSeries (Fin g) k := fun σ =>
    ((Equiv.Perm.sign σ : ℤ) : MvPowerSeries (Fin g) k) *
      ∏ i ∈ Finset.univ.filter (fun i => ¬ P i), N (σ i) i
  let Pσ : Equiv.Perm (Fin g × Fin q) → PowerSeries k := fun σ =>
    ∏ i ∈ Finset.univ.filter P, PowerSeries.mk (ah (σ i) m i.2)
  let Hσ : Equiv.Perm (Fin g × Fin q) → F := fun σ => ∏ i ∈ Finset.univ.filter P, h (σ i) i
  have hNA : ∀ σ, NoVar m (Aσ σ) := by
    intro σ
    refine noVar_mul (noVar_int m _) (noVar_prod _ _ fun i hi => ?_)
    have hi' : i.1 ≠ m := (Finset.mem_filter.1 hi).2
    simp only [hN, MixedBlockMatrix, Matrix.of_apply]
    split_ifs
    · exact noVar_C m _
    · exact noVar_ps hi' _
  have hdetN : N.det = ∑ σ, Aσ σ * MvPowerSeries.rename (emb m) (Pσ σ) := by
    rw [Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ P]
    have e : ∏ i ∈ Finset.univ.filter P, N (σ i) i = MvPowerSeries.rename (emb m) (Pσ σ) := by
      simp only [Pσ, map_prod]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi' : i.1 = m := (Finset.mem_filter.1 hi).2
      have hS : i.1 ∉ S := by rw [hi']; exact hm
      simp only [hN, MixedBlockMatrix, Matrix.of_apply, if_neg hS]
      rw [hi', ps_rename]
    rw [e]; simp only [Aσ]; ring
  obtain ⟨μ, hμ⟩ : ∃ μ, MvPowerSeries.coeff μ N.det ≠ 0 := by
    by_contra hc; push Not at hc; exact hdet (MvPowerSeries.ext fun μ => by simp [hc μ])
  set aσ : Equiv.Perm (Fin g × Fin q) → k := fun σ => MvPowerSeries.coeff (μ.erase m) (Aσ σ)
  have hcoef : MvPowerSeries.coeff μ N.det = ∑ σ, aσ σ * PowerSeries.coeff (μ m) (Pσ σ) := by
    rw [hdetN, map_sum]
    exact Finset.sum_congr rfl fun σ _ => coeff_mul_rename (hNA σ) _ μ
  have hserH : ∀ σ, IsSer (b m) (T m) (Hσ σ) (fun n => PowerSeries.coeff n (Pσ σ)) := by
    intro σ
    refine ser_prod _ (hT m).1.le _ _ fun i hi => ?_
    have hi' : i.1 = m := (Finset.mem_filter.1 hi).2
    have := hser (σ i) i
    rw [hi'] at this
    exact this
  set G : F := ∑ σ, algebraMap k F (aσ σ) * Hσ σ
  have hserG : IsSer (b m) (T m) G (fun n => ∑ σ, aσ σ * PowerSeries.coeff n (Pσ σ)) :=
    TwistSeriesSums.sum _ _ _ fun σ _ => TwistSeriesSums.isSeries_const_mul _ (hserH σ)
  have hG : G ≠ 0 := by
    intro h0
    rw [h0] at hserG
    exact hμ (by rw [hcoef]; exact ser_zero (hT m) hserG (μ m))
  obtain ⟨w, hwG, hwE⟩ := hGood ({V | V.1.valuation G ≠ 1} ∪ z '' (S : Set (Fin g)))
    ((hfin G hG).union ((S.finite_toSet).image z))
  simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_not] at hwE
  obtain ⟨hw1, hwz⟩ := hwE
  obtain ⟨hwd, hwr⟩ := hreg w hwG
  set cσ : Equiv.Perm (Fin g × Fin q) → k := fun σ =>
    ∏ i ∈ Finset.univ.filter P, ev w (h (σ i) i)
  have hvalG : HValAt w G (∑ σ, aσ σ * cσ σ) :=
    val_sum _ _ _ fun σ _ => val_mul (val_const w _)
      (val_prod _ _ _ fun i _ => ev_spec hwd (hwr _ _))
  have hne : ∑ σ, aσ σ * cσ σ ≠ 0 := by
    intro h0
    rw [h0] at hvalG
    unfold HValAt at hvalG
    rw [map_zero, sub_zero] at hvalG
    rw [hw1] at hvalG
    exact lt_irrefl _ hvalG
  refine ⟨w, hwG, hwz, fun h0 => hne ?_⟩
  have hdet' : (MixedBlockMatrix h ah (insert m S) (Function.update z m w)).det =
      ∑ σ, Aσ σ * MvPowerSeries.C (cσ σ) := by
    rw [Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ P]
    have e1 : ∏ i ∈ Finset.univ.filter P, MixedBlockMatrix h ah (insert m S) (Function.update z m w) (σ i) i =
        MvPowerSeries.C (cσ σ) := by
      simp only [cσ, map_prod]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi' : i.1 = m := (Finset.mem_filter.1 hi).2
      have hS : i.1 ∈ insert m S := by rw [hi']; exact Finset.mem_insert_self _ _
      simp only [MixedBlockMatrix, Matrix.of_apply, if_pos hS]
      rw [hi', Function.update_self]
    have e2 : ∏ i ∈ Finset.univ.filter (fun i => ¬ P i),
        MixedBlockMatrix h ah (insert m S) (Function.update z m w) (σ i) i =
        ∏ i ∈ Finset.univ.filter (fun i => ¬ P i), N (σ i) i := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi' : i.1 ≠ m := (Finset.mem_filter.1 hi).2
      have hS : (i.1 ∈ insert m S) ↔ i.1 ∈ S := by simp [hi']
      simp only [hN, MixedBlockMatrix, Matrix.of_apply, Function.update_of_ne hi']
      by_cases hs : i.1 ∈ S
      · rw [if_pos hs, if_pos (hS.2 hs)]
      · rw [if_neg hs, if_neg (fun h' => hs (hS.1 h'))]
    rw [e1, e2]; simp only [Aσ]; ring
  have := congrArg (MvPowerSeries.coeff (μ.erase m)) h0
  rw [hdet', map_sum, map_zero] at this
  rw [← this]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [MvPowerSeries.coeff_mul_C]

end BlockEvaluationNonvanishing
end G
end PadicSections

end
