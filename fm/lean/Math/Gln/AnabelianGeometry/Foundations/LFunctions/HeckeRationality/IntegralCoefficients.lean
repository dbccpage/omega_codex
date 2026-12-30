import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeRationality.LowCoefficients

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem norm_sum_le_one_of_forall_norm_le_one {F : Type*} [NormedField F] [IsUltrametricDist F] {ι : Type*}
    (s : Finset ι) (f : ι → F) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) : ‖∑ i ∈ s, f i‖ ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _)
      (max_le (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem norm_cf_one_le_one {l : ℕ} [Fact l.Prime] (pi : B.HPlace ka K → Kˣ)
    (ch : Ide ka K →* (PadicAlgCl l)ˣ) (hch : ∃ n : ℕ, 0 < n ∧ ∀ x, ch x ^ n = 1)
    (f : Finset (B.HPlace ka K)) (j : ℤ) (hfin : {E : B.HDiv ka K | 0 ≤ E ∧ E.deg = j}.Finite) :
    ‖cf pi (fun _ => (1 : PadicAlgCl l)) ch f j‖ ≤ 1 := by
  have hS : {E : B.HDiv ka K | 0 ≤ E ∧ E.deg = j ∧ ∀ v ∈ f, E v = 0}.Finite :=
    hfin.subset fun E hE => ⟨hE.1, hE.2.1⟩
  unfold cf
  change ‖∑ᶠ E ∈ {E : B.HDiv ka K | 0 ≤ E ∧ E.deg = j ∧ ∀ v ∈ f, E v = 0},
    (1 : PadicAlgCl l) * (ch (piE pi E) : PadicAlgCl l)‖ ≤ 1
  rw [finsum_mem_eq_finite_toFinset_sum _ hS]
  refine norm_sum_le_one_of_forall_norm_le_one _ _ fun E _ => ?_
  rw [one_mul, norm_character_eq_one_of_finite_order ch hch]

theorem completeHomogeneous_singleton_one {R : Type} [CommRing R] (k : ℕ) : hC ({1} : Multiset R) k = 1 := by
  simp [hC]

theorem powerSum_singleton_one {R : Type} [CommRing R] (k : ℕ) : ps ({1} : Multiset R) k = 1 := by
  simp [ps]

theorem euler_product_series_mul_prod_eq_prod (hEul : EulerProductCoefficientIdentity) [Finite ka] (hF : B.IsFunField ka K) (hFin : DivisorPlaceFiniteness ka K)
    {l : ℕ} [Fact l.Prime] (pi : B.HPlace ka K → Kˣ) (f : Finset (B.HPlace ka K))
    (ch : Ide ka K →* (PadicAlgCl l)ˣ) (Bp Bm : Multiset (PadicAlgCl l)) :
    (∀ m : ℕ, 1 ≤ m → tS pi f (fun _ => (1 : PadicAlgCl l)) ch m = ps Bm m - ps Bp m) ↔
      PowerSeries.mk (fun n : ℕ => cf pi (fun _ => (1 : PadicAlgCl l)) ch f (n : ℤ)) *
          (Bm.map fun b => 1 - PowerSeries.C b * PowerSeries.X).prod =
        (Bp.map fun b => 1 - PowerSeries.C b * PowerSeries.X).prod := by
  refine hEul ka K hF hFin l pi f (fun _ => 1) (fun _ => 1) ch (fun _ => {1}) ?_ ?_ Bp Bm
  · intro E _ _
    simp [completeHomogeneous_singleton_one]
  · intro x _ k _
    rw [powerSum_singleton_one]

end FunctionFieldLFunctionRoots
end G
end PadicSections
