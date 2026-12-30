import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.TorsionCongruence.LimitConeStatements
import Gln.AbcConjecture.Foundations.Preliminaries.Filtrations.FlatLaws

open Fintype Finset MeasureTheory
open scoped NNReal
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone Classical

theorem nrm_F_sq (A : Arith) {I : Finset Name} {Y : Var Name} (h : Y.IsVariableOn I) :
    nrm (A.F (LeveledPartitionParty.F Y)) ^ 2 = ent I Y := by
  rw [(A.mean_F ⟨I, LeveledPartitionParty.isOn_F h⟩).2, (LeveledPartitionParty.isOn_F h).norm_sq, (LeveledPartitionParty.oneChain_F h le_rfl).2]

theorem F_add_F (Y Y' : Var Name) : (LeveledPartitionParty.F Y).add (LeveledPartitionParty.F Y') = LeveledPartitionParty.F (Y ⊓ Y') := by
  funext t
  simp only [LeveledPartitionParty.add, LeveledPartitionParty.F]
  split_ifs <;> simp

theorem fine_anti' {I I' : Finset Name} (h : I ⊆ I') : fine I' ≤ fine I :=
  fun _ _ e => funext fun n => congrFun e ⟨n, h n.2⟩

theorem flat_disjoint_index_sets (A : Arith) {ι : Type} [Fintype ι] (I : ι → Finset Name)
    (hd : ∀ i j, i ≠ j → Disjoint (I i) (I j)) :
    ∃ Ψ : (ι → ℝ≥0) → A.M.F, (∀ a b, Ψ (a + b) = Ψ a ⊞₂ Ψ b) ∧ (∀ (c : ℝ≥0) a, Ψ (c • a) = c • Ψ a) ∧
      (∀ a b, dist (Ψ a) (Ψ b) ^ 2 = ∑ i, ent (I i) (fine (I i)) * ((a i : ℝ) - b i) ^ 2) ∧
      ∀ J : Finset ι, Ψ ((J : Set ι).indicator 1) = A.F (LeveledPartitionParty.F (J.inf fun i => fine (I i))) := by
  have top : ∀ i, (LeveledPartitionParty.F (fine (I i))).IsOn (I i) := fun i => LeveledPartitionParty.isOn_F le_rfl
  have top' : ∀ i, (LeveledPartitionParty.FT ⊤ (I i)).IsOn (I i) := fun i => LeveledPartitionParty.isOn_variablePartition le_top
  have comm : Fil.Comm (fun i => A.F (LeveledPartitionParty.F (fine (I i)))) (fun i => A.F (LeveledPartitionParty.FT ⊤ (I i))) := by
    refine ⟨fun i => A.opp_top _, fun i j => ?_⟩
    by_cases h : j = i
    · subst h
      exact ⟨(A.opp_top _).keeps_left, (A.opp_top _).keeps_right⟩
    · rw [(A.opp_top _).keeps_iff_par, (A.opp_top _).keeps_iff_par, Par, Par,
        A.inner_eq_zero_of_disjoint₂ (top j) (top i) (hd _ _ h), A.inner_eq_zero_of_disjoint₂ (top j) (top' i) (hd _ _ h),
        A.inner_eq_zero_of_disjoint₂ (top' j) (top i) (hd _ _ h), A.inner_eq_zero_of_disjoint₂ (top' j) (top' i) (hd _ _ h)]
      simp
  obtain ⟨ν, _, Φ, hΦ⟩ := comm.exists_flat
  have mem : ∀ i, MemLp (fun ω : ι → ℝ => ω i) 2 ν := fun i => Φ.memLp (hΦ i)
  have ex : ∀ a : ι → ℝ≥0, ∃ x, Φ.Rep (fun ω => ∑ i, (a i : ℝ) * ω i) x := fun a =>
    Φ.ex (by fun_prop) (memLp_finset_sum _ fun i _ => (mem i).const_mul _)
  choose Ψ hΨ using ex
  have gram : ∀ i j, ∫ ω, ω i * ω j ∂ν = if i = j then ent (I i) (fine (I i)) else 0 := fun i j => by
    rw [← Φ.ip_eq (hΦ i) (hΦ j)]
    split_ifs with h
    · subst h; rw [coneInner_self, nrm_F_sq A le_rfl]
    · exact A.inner_eq_zero_of_disjoint₂ (top i) (top j) (hd _ _ h)
  refine ⟨Ψ, fun a b => ?_, fun c a => ?_, fun a b => ?_, fun J => ?_⟩
  · refine Fil.Flat.unique (hΨ _) ?_
    convert Φ.add (hΨ a) (hΨ b) using 2
    simp [add_mul, Finset.sum_add_distrib]
  · refine Fil.Flat.unique (hΨ _) ?_
    convert Φ.smul c (hΨ a) using 2
    simp [Finset.mul_sum, mul_assoc]
  · rw [Fil.Flat.dist_sq (hΨ a) (hΨ b)]
    have e : ∀ ω : ι → ℝ, (∑ i, (a i : ℝ) * ω i - ∑ i, (b i : ℝ) * ω i) ^ 2 =
        ∑ i, ∑ j, (((a i : ℝ) - b i) * ((a j : ℝ) - b j)) * (ω i * ω j) := fun ω => by
      rw [← Finset.sum_sub_distrib, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have int : ∀ i j, Integrable (fun ω : ι → ℝ =>
        (((a i : ℝ) - b i) * ((a j : ℝ) - b j)) * (ω i * ω j)) ν := fun i j =>
      ((mem i).integrable_mul (mem j)).const_mul _
    simp only [e]
    rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => int i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum _ fun j _ => int i j]
    simp only [integral_const_mul, gram, mul_ite, mul_zero, Finset.sum_ite_eq, mem_univ, if_true]
    ring
  · refine Fil.Flat.unique (hΨ _) ?_
    have key : Φ.Rep (fun ω => ∑ i ∈ J, ω i) (A.F (LeveledPartitionParty.F (J.inf fun i => fine (I i)))) := by
      induction J using Finset.induction_on with
      | empty =>
        have : A.F (LeveledPartitionParty.F ⊤) = 0 := A.F_zero
        simpa [this] using Φ.zero
      | insert i J hi ih =>
        have on : Var.IsVariableOn (J.inf fun i => fine (I i)) (J.biUnion I) :=
          Finset.le_inf fun j hj => fine_anti' (Finset.subset_biUnion_of_mem I hj)
        rw [Finset.inf_insert, ← F_add_F, A.add _ _ _ _ (top i) (LeveledPartitionParty.isOn_F on)
          ((Finset.disjoint_biUnion_right _ _ _).2 fun j hj => hd _ _ (by rintro rfl; exact hi hj))]
        simpa only [Finset.sum_insert hi] using Φ.add (hΦ i) ih
    convert key using 2
    simp [Set.indicator_apply, apply_ite, Finset.sum_ite_mem]

end HeightLimitLattices
