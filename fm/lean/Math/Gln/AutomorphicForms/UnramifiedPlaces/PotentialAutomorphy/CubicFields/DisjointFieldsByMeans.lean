import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Assembly.Statements
import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.CubicFields.DisjointFields
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Basic

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Descent
open GeneralLinearForms.ProductsFromTransfers (HasResidueDegreeOne)

namespace DisjointCubicFields

theorem tr_ind (K : Type) [Field K] [NumberField K] (w : Pl ℚ) : tr (inductionToRat (SatakeSystemBackground.one : Sys K)) w = (cnt K w : ℂ) := by
  choose T _ hT using (degs K).fib
  rw [trace_inductionToRat hT]
  exact (sum_cnt (hT w) (HasResidueDegreeOne ℚ) (fun _ => Iff.rfl) (c := 1) fun v _ _ => Multiset.sum_singleton _).trans (mul_one _)

theorem norm_cnt (K : Type) [Field K] [NumberField K] (w : Pl ℚ) : ‖(cnt K w : ℂ)‖ ≤ (Module.finrank ℚ K : ℕ) := by
  obtain ⟨T, h, hT⟩ := (degs K).fib w
  exact cnt_norm hT h

def boundedMeanZero : Submodule ℂ (RationalFinitePlace → ℂ) where
  carrier := {φ | Bd (k := ℚ) φ ∧ HasDirichletMean₂ (k := ℚ) φ 0}
  add_mem' := fun a b => ⟨Pair.bd_add a.1 b.1, add_zero (0 : ℂ) ▸ (auxiliary_assembly_step_holds ℚ).add _ _ _ _ a.1 b.1 a.2 b.2⟩
  zero_mem' := ⟨Pair.bd_const 0, hasDirichletMean_zero_of_eventually_zero (.of_forall fun _ => rfl)⟩
  smul_mem' := fun c _ a => ⟨Pair.bd_smul c a.1, mul_zero c ▸ (auxiliary_assembly_step_holds ℚ).mul _ _ c a.2⟩

theorem mem_nul_of_eventuallyEq_cofinite : ∀ φ ∈ boundedMeanZero, ∀ ψ, φ =ᶠ[cofinite] ψ → ψ ∈ boundedMeanZero := fun _ a _ e => ⟨bounded_congr_cofinite a.1 e, hasDirichletMean_congr_cofinite a.1 e a.2⟩

theorem degreeOne_count_sub_one_mean_zero (K : Type) [Field K] [NumberField K] : (fun w => (cnt K w : ℂ) - 1) ∈ boundedMeanZero := by
  choose T _ hT using (degs K).fib
  have b : Bd fun w : Pl ℚ => (cnt K w : ℂ) := ⟨_, norm_cnt K⟩
  have m := (hasDirichletMean_degreeOnePlaceSum_iff hT (degs K) (Pair.bd_const 1) 1).2 (auxiliary_assembly_step_holds K).one
  have e : degreeOnePlaceSum T (fun _ : Pl K => (1 : ℂ)) = fun w : Pl ℚ => (cnt K w : ℂ) := funext fun w =>
    (sum_cnt (hT w) (HasResidueDegreeOne ℚ) (fun _ => Iff.rfl) (c := 1) fun v _ _ => rfl).trans (mul_one _)
  rw [e] at m
  have s := (auxiliary_assembly_step_holds ℚ).add _ _ _ _ b (Pair.bd_const ((-1 : ℂ) * 1)) m ((auxiliary_assembly_step_holds ℚ).mul _ _ (-1) (auxiliary_assembly_step_holds ℚ).one)
  have z : (1 : ℂ) + -1 * 1 = 0 := by ring
  rw [z] at s
  refine mem_nul_of_eventuallyEq_cofinite _ ⟨Pair.bd_add b (Pair.bd_const ((-1 : ℂ) * 1)), s⟩ _ (.of_forall fun w => ?_)
  show (cnt K w : ℂ) + -1 * 1 = cnt K w - 1
  ring

theorem orth {k : Type} [Field k] [NumberField k] {η : ℕ → Pl k → ℂ} {C : ℝ} (b : ∀ j v, ‖η j v‖ ≤ C) (h : ∀ i j, i ≠ j → HasMeanInnerProduct (η i) (η j) 0) : Orth η :=
  ⟨⟨C, fun j => .of_forall (b j)⟩, fun i => (Set.finite_singleton i).subset fun j hj => by_contra fun e => hj (h i j fun x => e x.symm)⟩

theorem fields (k : Type) [Field k] [NumberField k] (I : Algebra ℚ k) (cy : IsCyclotomicExtension {4} ℚ k) : ∃ X : ℕ → Cub k,
    Orth (fun j => tr (inductionToRat (SatakeSystemBackground.one : Sys (X j).E)) - tr (inductionToRat (SatakeSystemBackground.one : Sys k))) ∧ Orth fun j v => tr (res k (inductionToRat (SatakeSystemBackground.one : Sys (X j).K))) v ^ 2 - 2 := by
  obtain rfl : I = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  obtain ⟨X, hX⟩ := family k boundedMeanZero mem_nul_of_eventuallyEq_cofinite degreeOne_count_sub_one_mean_zero
  have b : ∀ j (v : Pl k), ‖tr (res k (inductionToRat (SatakeSystemBackground.one : Sys (X j).K))) v ^ 2 - 2‖ ≤ 83 := fun j v => by
    choose T hN hT using (degs (X j).K).fib
    rw [tr, res, inductionToRat_eq_sum_nthRoots hT]
    exact sum_roots (hN _) (X j).three _
  refine ⟨X, orth (C := 12 + (Module.finrank ℚ k : ℕ)) (fun j w => ?_) fun i j ne => ?_, orth b fun i j ne => ?_⟩
  · rw [Pi.sub_apply, tr_ind, tr_ind]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_cnt _ w).trans (by exact_mod_cast (X j).le)) (norm_cnt k w))
  · refine hasDirichletMean_congr_cofinite (hX i j ne).1.1 (.of_forall fun w => ?_) (hX i j ne).1.2
    simp only [Pi.sub_apply, tr_ind]
    exact conj_a _ _ _ _
  · choose T _ hT using (degs k).fib
    refine (hasDirichletMean_degreeOnePlaceSum_iff hT (degs k) (Pair.bounded_mul_conj ⟨_, b i⟩ ⟨_, b j⟩) 0).1 (hasDirichletMean_congr_cofinite (hX i j ne).2.1 (.of_forall fun w => ?_) (hX i j ne).2.2)
    refine (sum_cnt (hT w) (HasResidueDegreeOne ℚ) (fun _ => Iff.rfl) fun v h1 h2 => ?_).symm
    have e : ∀ l, tr (res k (inductionToRat (SatakeSystemBackground.one : Sys (X l).K))) v = (cnt (X l).K w : ℂ) := fun l => by
      rw [← tr_ind, tr, tr, res, h1, h2]
      simp only [pow_one, Multiset.map_id']
    simp only [e]
    exact conj_b _ _

end DisjointCubicFields

theorem s_fields : St_fields := fun _ _ => by
  obtain ⟨X, h⟩ := DisjointCubicFields.fields GaussianRationalField inferInstance inferInstance
  exact ⟨fun j => ⟨(X j).K, (X j).E, (X j).gal, (X j).three, (X j).le⟩, h⟩

end UnramifiedPlaces.PotentialAutomorphy
