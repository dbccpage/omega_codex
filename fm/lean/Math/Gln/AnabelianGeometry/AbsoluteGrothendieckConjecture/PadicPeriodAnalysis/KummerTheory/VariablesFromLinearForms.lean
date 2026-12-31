import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.LinearFormApproximation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.BaseChange.FromGenerators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.SmallCharacters.HodgeTateMatrix

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift
  AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

def isLinearFormCombination (C1 : Subfield Cp) (g : S.PS) : Prop :=
  ∃ α : Fin S.h → Cp, (∀ i, α i ∈ C1) ∧
    g = ∑ i, MvPowerSeries.C (α i) * linearFormSeries S (S.lin (Pi.single i 1))

lemma w_approx_const (C1 : Subfield Cp) {c : Cp} (hc : c ∈ C1) :
    isExpCombinationLimit S C1 (MvPowerSeries.C c) := by
  apply isExpCombinationLimit_of_isComb
  refine ⟨{0}, fun _ => c, fun t ht => ?_, ?_⟩
  · rw [Finset.mem_singleton] at ht
    subst ht
    exact ⟨(mem_smallSubgroup_iff_mem_small S).mp (zero_mem _), hc⟩
  · rw [Finset.sum_singleton, aedeca_lin_zero, aedeca_expLin_zero, mul_one]

theorem w_approx_of_linComb (C1 : Subfield Cp) {g : S.PS}
    (hg : isLinearFormCombination S C1 g) : isExpCombinationLimit S C1 g := by
  classical
  obtain ⟨α, hα, rfl⟩ := hg
  induction (Finset.univ : Finset (Fin S.h)) using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact isExpCombinationLimit_of_isComb S C1 ⟨∅, 0, by simp, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isExpCombinationLimit_add S C1 (isExpCombinationLimit_mul S C1
      (w_approx_const S C1 (hα a)) (w_approx_linForm S C1 _)) ih

theorem w_gens_of (C1 : Subfield Cp)
    (h0 : isLinearFormCombination S C1 (MvPowerSeries.X 0))
    (h1 : ∀ j : Fin S.d, isLinearFormCombination S C1
      (MvPowerSeries.C (S.ta j.succ) * MvPowerSeries.X 0))
    (h2 : ∀ l : Fin S.e, isLinearFormCombination S C1 (MvPowerSeries.X l.succ)) :
    variablesExpApproximable S C1 :=
  ⟨w_approx_of_linComb S C1 h0, fun j => w_approx_of_linComb S C1 (h1 j),
    fun l => w_approx_of_linComb S C1 (h2 l)⟩

lemma w_lin_zero' (a : padicRationalSpace p S.h) : S.lin a 0 = S.be a := rfl

lemma w_lin_succ (a : padicRationalSpace p S.h) (l : Fin S.e) : S.lin a l.succ = S.up l a := rfl

lemma w_sum_linForm (α : Fin S.h → Cp) :
    ∑ i, MvPowerSeries.C (α i) * linearFormSeries S (S.lin (Pi.single i 1)) =
      MvPowerSeries.C (∑ i, α i * S.be (Pi.single i 1)) * MvPowerSeries.X 0 +
        ∑ l : Fin S.e, MvPowerSeries.C (∑ i, α i * S.up l (Pi.single i 1)) *
          MvPowerSeries.X l.succ := by
  have hL : ∀ a : padicRationalSpace p S.h, linearFormSeries S (S.lin a) =
      MvPowerSeries.C (S.be a) * MvPowerSeries.X 0 +
        ∑ l : Fin S.e, MvPowerSeries.C (S.up l a) * MvPowerSeries.X l.succ := by
    intro a
    rw [linearFormSeries, Fin.sum_univ_succ]
    rfl
  simp only [hL, mul_add, Finset.sum_add_distrib, Finset.mul_sum, map_sum, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, mul_assoc]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, mul_assoc]

theorem w_gens_lin (C1 : Subfield Cp) (hC : S.C ≤ C1) :
    isLinearFormCombination S C1 (MvPowerSeries.X 0) ∧
    (∀ j : Fin S.d, isLinearFormCombination S C1 (MvPowerSeries.C (S.ta j.succ) * MvPowerSeries.X 0)) ∧
    ∀ l : Fin S.e, isLinearFormCombination S C1 (MvPowerSeries.X l.succ) := by
  classical
  obtain ⟨N1, N2, hN1, hN2, hdual⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.SmallCharacters.exists_hodgeTate_matrix_dual S
  set A : Matrix (Fin S.h) (Fin (S.d + 1) ⊕ Fin S.e) Cp := fun i col =>
    Sum.elim (fun j => S.c j (Pi.single i 1)) (fun l => S.up l (Pi.single i 1)) col with hA
  set B : Matrix (Fin (S.d + 1) ⊕ Fin S.e) (Fin S.h) Cp := fun col i' =>
    Sum.elim (N1 i') (N2 i') col with hB
  have hAB : A * B = 1 := by
    ext i i'
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    simp only [hA, hB, Sum.elim_inl, Sum.elim_inr]
    rw [hdual i i']
    by_cases h : i = i'
    · subst h; simp
    · rw [if_neg (Ne.symm h), if_neg h]
  have hcard : Fintype.card (Fin S.h) = Fintype.card (Fin (S.d + 1) ⊕ Fin S.e) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, S.h_eq]
  have hBA : B * A = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq _ _ _ (A := A) (B := B) hcard).mp hAB
  have key : ∀ col col', ∑ i, B col i * A i col' = if col = col' then 1 else 0 := by
    intro col col'
    have := congrFun (congrFun hBA col) col'
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    exact this
  have hcomb : ∀ col0, isLinearFormCombination S C1
      (MvPowerSeries.C (∑ i, B col0 i * S.be (Pi.single i 1)) * MvPowerSeries.X 0 +
        ∑ l : Fin S.e, MvPowerSeries.C (∑ i, B col0 i * S.up l (Pi.single i 1)) *
          MvPowerSeries.X l.succ) := by
    intro col0
    refine ⟨fun i => B col0 i, fun i => ?_, (w_sum_linForm S _).symm⟩
    rcases col0 with j | l
    · exact hC (hN1 i j)
    · exact hC (hN2 i l)
  have hbe : ∀ col0, ∑ i, B col0 i * S.be (Pi.single i 1) =
      ∑ j, S.ta j * (if col0 = Sum.inl j then 1 else 0) := by
    intro col0
    simp only [W4Base.be, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← key col0 (Sum.inl j), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hA, Sum.elim_inl]
    ring
  have hup : ∀ col0 (l : Fin S.e), ∑ i, B col0 i * S.up l (Pi.single i 1) =
      if col0 = Sum.inr l then 1 else 0 := by
    intro col0 l
    rw [← key col0 (Sum.inr l)]
    rfl
  refine ⟨?_, fun j => ?_, fun l => ?_⟩
  · have h := hcomb (Sum.inl 0)
    rw [hbe] at h
    simp only [hup, Finset.sum_ite_eq, Finset.mem_univ, if_true, reduceCtorEq, if_false,
      map_zero, zero_mul, Finset.sum_const_zero, add_zero] at h
    convert h using 1
    rw [Finset.sum_eq_single 0]
    · rw [if_pos rfl, mul_one, S.auxiliary_zero_case, map_one, one_mul]
    · intro b _ hb; rw [if_neg (fun h => hb (Sum.inl_injective h).symm), mul_zero]
    · intro h; exact absurd (Finset.mem_univ 0) h
  · have h := hcomb (Sum.inl j.succ)
    rw [hbe] at h
    simp only [hup, reduceCtorEq, if_false, map_zero, zero_mul, Finset.sum_const_zero,
      add_zero] at h
    convert h using 2
    rw [Finset.sum_eq_single j.succ]
    · rw [if_pos rfl, mul_one]
    · intro b _ hb; rw [if_neg (fun h => hb (Sum.inl_injective h).symm), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have h := hcomb (Sum.inr l)
    rw [hbe] at h
    simp only [reduceCtorEq, if_false, mul_zero, Finset.sum_const_zero, map_zero, zero_mul,
      zero_add] at h
    convert h using 1
    rw [Finset.sum_eq_single l]
    · rw [hup, if_pos rfl, map_one, one_mul]
    · intro b _ hb
      rw [hup, if_neg (fun h => hb (Sum.inr_injective h).symm), map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem w_gens_C1 : variablesExpApproximable S (closedGaussVariableField S) := by
  have hC : S.C ≤ closedGaussVariableField S := fun x hx =>
    Subfield.le_topologicalClosure _ (Subfield.subset_closure (Or.inl hx))
  obtain ⟨h0, h1, h2⟩ := w_gens_lin S (closedGaussVariableField S) hC
  exact w_gens_of S _ h0 h1 h2

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory
