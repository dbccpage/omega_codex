import Gln.ForMathlib.Analysis.TensorPowerTrick
import Gln.ForMathlib.Entropy.MethodOfTypes
import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Layout.Basic

open Finset Tensor Real Filter Topology
open Fintype (card)

namespace Gaussian.Layout

variable {K Ω ι T : Type} [CommRing K] [ValuedDomainWithHeight K] [Fintype Ω]
    (F : GeodesicFunctional K)
  {L L' : Layout Ω} {μ : Ω → K} {b : ℝ}

theorem rpow_le_size_of_smul_add [F.IsHomogeneous] {t : ℝ} (ht : 0 < t) (c : Plane)
    (h : ∀ p, L'.partitionAt (t • p + c) ≤ L.partitionAt p) : L.size F μ ^ t ≤ L'.size F μ := by
  refine le_of_tendsto' ((tendsto_size F L μ).rpow_const (.inr ht.le)) fun P => ?_
  calc F (L.restrict μ P) ^ t = F.comap (t • · + c) (L.restrict μ P) := by
        simpa [F.comap_add_const] using!
          (GeodesicFunctional.IsHomogeneous.comap_smul (F := F) id _ ht).symm
    _ ≤ _ := comap_le_size F fun p _ _ known => Partitions.restrict_apply.2 fun _ => h p known

theorem size_le_of_add [F.IsHomogeneous] (c : Plane)
    (h : ∀ p, L'.partitionAt (p + c) ≤ L.partitionAt p) : L.size F μ ≤ L'.size F μ := by
  simpa using rpow_le_size_of_smul_add F one_pos c (by simpa using h)

theorem size_sub_le {ν : Ω → K} (hμ : L.size F μ ≤ b) (hν : L.size F ν ≤ b) :
    L.size F (μ - ν) ≤ b * exp (F.ghzRateOn L.support * log 2) := by
  have neg : L.size F (-ν) = L.size F ν := by simpa using size_smul F L (-1) ν
  simpa [sub_eq_add_neg] using size_sum_le_mul_exp_rate_of_size_le F (L := L) univ ![μ, -ν]
    ((size_nonneg ..).trans hμ) (by simp [neg, hμ, hν])

variable [Fintype ι] [DecidableEq T]

theorem size_le_mul_exp_of_fibres (c : Ω → T) {m : ℕ} (few : #(univ.image c) ≤ m) (hb : 0 ≤ b)
    (h : ∀ i ∈ univ.image c, L.size F (fun s => if c s = i then μ s else 0) ≤ b) :
    L.size F μ ≤ b * exp (F.ghzRateOn L.support * log m) := by
  have log_le : log #(univ.image c) ≤ log m := by
    obtain zero | pos := (#(univ.image c)).eq_zero_or_pos
    · simp [zero, log_natCast_nonneg]
    · gcongr
  grw [← log_le, ← size_sum_le_mul_exp_rate_of_size_le F _ _ hb h]
  · simp [sum_fn]
  · bound

theorem size_le_of_types (τ : ∀ {n}, (Fin n → Ω) → T)
    (hτ : ∀ {n} s (σ : Equiv.Perm (Fin n)), τ (s ∘ σ) = τ s) (hb : 0 ≤ b)
    (h : ∀ n (w : Fin n → Ω),
      (L.pow n).size F (fun s => if τ s = τ w then ∏ l, μ (s l) else 0) ≤ b ^ n) :
    L.size F μ ≤ b := by
  refine le_of_forall_pow_le_pow_mul_exp (c := 0)
    (d := F.ghzRateOn L.support * card Ω) hb fun n => ?_
  simpa [size_pow, mul_assoc] using size_le_mul_exp_of_fibres F τ
    (Discrete.card_image_le_of_comp_perm hτ) (by positivity) (forall_mem_image.2 fun w _ => h n w)

theorem size_ite_le_of_sum_nonneg {p : ι → Plane} {f : ι → Ω → ℤ}
    (knows : ∀ i, L.partitionAt (p i) ≤ .ker (f i)) (nonneg : ∀ s, μ s ≠ 0 → 0 ≤ ∑ i, f i s) :
    L.size F (fun s => if ∑ i, f i s = 0 then μ s else 0) ≤ L.size F μ := by
  classical
  let total {n} (s : Fin n → Ω) (i) := ∑ l, f i (s l)
  refine size_le_of_types F total (fun s σ => funext fun i => Equiv.sum_comp σ (f i ∘ s))
    (size_nonneg ..) fun n w => ?_
  have power (s : Fin n → Ω) : ∏ l, (if ∑ i, f i (s l) = 0 then μ (s l) else 0) =
      if ∑ i, total s i = 0 then ∏ l, μ (s l) else 0 := by
    by_cases zero : ∏ l, μ (s l) = 0
    · simp [Fintype.prod_ite_zero, zero]
    rw [sum_comm, Fintype.prod_ite_zero]
    simp [sum_eq_zero_iff_of_nonneg fun l hl => nonneg _ (prod_ne_zero_iff.1 zero l hl)]
  simp only [power, ← size_pow]
  refine size_le_of_isSimulatedBy F (.of_eq (fun t near => ?_) fun _ _ _ _ _ => id)
  choose s support same using near
  have kept (q) : total (s q) = total w ∧ ∑ i, total w i = 0 := by
    grind [Function.mem_support.1 (support q)]
  have passes : total t = total w := funext fun i =>
    (sum_congr rfl fun l _ => knows i (same (p i) l)).trans (congrFun (kept _).1 i)
  simp [passes, (kept 0).2]

end Gaussian.Layout
