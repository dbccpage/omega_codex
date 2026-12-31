module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory Set

namespace Science.HeckeCharacters

variable {ι : Type*} [Fintype ι]

theorem hasSum_integral_cube {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : (ι → ℝ) → E} (hh : Integrable h) :
    HasSum (fun n : ι → ℤ => ∫ x in {x : ι → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) 1},
      h (x + fun i => (n i : ℝ))) (∫ x, h x) := by
  let Q (n : ι → ℤ) : Set (ι → ℝ) := {x | ∀ i, x i ∈ Ioc (n i : ℝ) (n i + 1)}
  have hQ (n : ι → ℤ) : MeasurableSet (Q n) := by
    simp only [Q, mem_Ioc]
    measurability
  have hc (n : ι → ℤ) (x : ι → ℝ) : x ∈ Q n ↔ ∀ i, n i + 1 = ⌈x i⌉ := by
    refine forall_congr' fun i => ?_
    rw [eq_comm, Int.ceil_eq_iff]
    simp
  have hd : Pairwise (Function.onFun Disjoint Q) := fun n m hnm =>
    Set.disjoint_left.2 fun x h1 h2 => hnm (funext fun i =>
      add_right_cancel (((hc n x).1 h1 i).trans ((hc m x).1 h2 i).symm))
  have hu : ⋃ n, Q n = univ := eq_univ_of_forall fun x =>
    mem_iUnion.2 ⟨fun i => ⌈x i⌉ - 1, (hc _ x).2 fun i => by simp⟩
  have := hasSum_integral_iUnion hQ hd (hh.integrableOn (s := ⋃ n, Q n))
  rw [hu, Measure.restrict_univ] at this
  convert this using 2 with n
  have h0 : MeasurableSet {x : ι → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) 1} := by
    simp only [mem_Ioc]
    measurability
  rw [← integral_indicator h0, ← integral_indicator (hQ n),
    ← integral_add_right_eq_self ((Q n).indicator h) fun i => (n i : ℝ)]
  congr 1 with x
  have : x ∈ {x : ι → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) 1} ↔ (x + fun i => (n i : ℝ)) ∈ Q n := by
    simp [Q, add_comm _ (1 : ℝ)]
  classical
  simp only [indicator_apply, this]

end Science.HeckeCharacters
