import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.TensorEvaluation
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.RegularAtPlace
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.TruncatedExpansions

noncomputable section
namespace PadicSections
namespace G
namespace RegularFormPowers
open PadicSections.B PadicSections.O PadicSections.V TensorProduct MvPowerSeries PadicSections.G.RegularFormTensorAction PadicSections.G.DifferentialsRegularAtPlace PadicSections.G.TruncatedSeriesEntries

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem phi_pow {V : HPlace k F} {τ : F} {φ : F →ₐ[k] LaurentSeries k} (hφ : IsLaurentExpansionAt V τ φ)
    (i : ℕ) : φ (τ ^ i) = HahnSeries.single (i : ℤ) 1 := by
  rw [map_pow, hφ.2.1, LaurentSeriesX, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]

theorem phi_zpow {V : HPlace k F} {τ : F} {φ : F →ₐ[k] LaurentSeries k} (hφ : IsLaurentExpansionAt V τ φ)
    (m : ℤ) : φ (τ ^ m) = HahnSeries.single m 1 := by
  rw [map_zpow₀, hφ.2.1, LaurentSeriesX, hahnSeries_single_one_zpow]

theorem laurent_coeff_algebraMap_mul (φ : F →ₐ[k] LaurentSeries k) (c : k) (x : F) (n : ℤ) :
    (φ (algebraMap k F c * x)).coeff n = c * (φ x).coeff n := by
  rw [map_mul, AlgHom.commutes]
  simp [HahnSeries.algebraMap_apply']

theorem coeff_of_ser {V : HPlace k F} {τ : F} {φ : F →ₐ[k] LaurentSeries k}
    (hφ : IsLaurentExpansionAt V τ φ) {f : F} {α : ℕ → k} (h : IsSer V τ f α) :
    (∀ m : ℤ, m < 0 → (φ f).coeff m = 0) ∧ ∀ m : ℕ, (φ f).coeff (m : ℤ) = α m := by
  constructor
  · intro m hm
    have h0 := h 0
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero] at h0
    exact (hφ.2.2 f).1 h0 m hm
  · intro m
    have h1 := h (m + 1)
    rw [← zpow_natCast, valuation_le_zpow_iff_coeff_eq_zero hφ] at h1
    have h2 := h1 m (by push_cast; omega)
    rw [map_sub, map_sum, HahnSeries.coeff_sub, HahnSeries.coeff_sum, sub_eq_zero] at h2
    rw [h2, Finset.sum_eq_single m]
    · rw [laurent_coeff_algebraMap_mul, phi_pow hφ, HahnSeries.coeff_single_same, mul_one]
    · intro i _ hi
      rw [laurent_coeff_algebraMap_mul, phi_pow hφ, HahnSeries.coeff_single_of_ne (by exact_mod_cast (Ne.symm hi)),
        mul_zero]
    · intro hm; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self m)) hm

variable {g : ℕ} (I : Ideal (MvPowerSeries (Fin g) k))

theorem hcm (Φ : LaurentSeries k) (b n : ℤ) :
    (Φ * HahnSeries.single b 1).coeff n = Φ.coeff (n - b) := by
  have := HahnSeries.coeff_mul_single_add (x := Φ) (r := (1 : k)) (a := n - b) (b := b)
  rwa [sub_add_cancel, mul_one] at this

theorem w_mem (p : ℕ) (hp : 0 < p) (N K : ℕ) (hI : VariablesIdeal₂ k g ^ (N + 1) ≤ I) (hK : N + 1 ≤ K)
    {ι : Type} [Fintype ι] (j : Fin g) (σ : ι → MvPowerSeries (Fin g) k ⧸ I) (gb : ι → F)
    (α : ι → ℕ → k) {V : HPlace k F} {τ : F} {φ : F →ₐ[k] LaurentSeries k}
    (hφ : IsLaurentExpansionAt V τ φ) (hser : ∀ r, IsSer V τ (τ ^ p * gb r) (α r))
    (H : ∀ s : Fin p, Ideal.Quotient.mk I (CoordinateSeriesVector (k := k) (g := g) (p := p) (j, s)) =
      ∑ r, σ r * Ideal.Quotient.mk I (HPsEnt p j s (α r))) :
    (1 - ∑ r, σ r ⊗ₜ[k] gb r) * ∑ i ∈ Finset.range K,
      (Ideal.Quotient.mk I (X j) ⊗ₜ[k] (τ ^ (-(p : ℤ)))) ^ i ∈ Tsub V.ring := by
  set x := Ideal.Quotient.mk I (X j : MvPowerSeries (Fin g) k)
  have hτ0 : τ ≠ 0 := ne_zero_of_isUniformizer₂ hφ.1
  have hT : ∀ i : ℕ, (τ ^ (-(p : ℤ))) ^ i = τ ^ (-((p : ℤ) * (i : ℤ))) := by
    intro i; rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
  have hgT : ∀ (r : ι) (i : ℕ), gb r * τ ^ (-((p : ℤ) * (i : ℤ))) =
      (τ ^ p * gb r) * τ ^ (-(p : ℤ) * ((i : ℤ) + 1)) := by
    intro r i
    rw [← zpow_natCast τ p, mul_comm (τ ^ (p : ℤ)) (gb r), mul_assoc, ← zpow_add₀ hτ0]
    congr 2; ring
  have hexp : (1 - ∑ r, σ r ⊗ₜ[k] gb r) * ∑ i ∈ Finset.range K, (x ⊗ₜ[k] (τ ^ (-(p : ℤ)))) ^ i =
      ∑ i ∈ Finset.range K, (x ^ i) ⊗ₜ[k] (τ ^ (-((p : ℤ) * (i : ℤ)))) -
        ∑ r, ∑ i ∈ Finset.range K,
          (σ r * x ^ i) ⊗ₜ[k] ((τ ^ p * gb r) * τ ^ (-(p : ℤ) * ((i : ℤ) + 1))) := by
    simp only [sub_mul, one_mul, Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_pow,
      hT, Algebra.TensorProduct.tmul_mul_tmul, hgT]
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
  rw [hexp]
  refine mem_Tsub.2 fun l => mem_ring.2 ((hφ.2.2 _).2 fun n hn => ?_)
  have hE := congrArg l (E_zero I p hp N K hI hK j σ α (fun r m => (φ (τ ^ p * gb r)).coeff m)
    (fun r => (coeff_of_ser hφ (hser r)).1) (fun r => (coeff_of_ser hφ (hser r)).2) H n hn)
  rw [map_zero] at hE
  have hA : ∀ i : ℕ, (φ (l (x ^ i) • τ ^ (-((p : ℤ) * (i : ℤ))))).coeff n =
      if n = -((p : ℤ) * (i : ℤ)) then l (x ^ i) else 0 := by
    intro i
    rw [Algebra.smul_def, laurent_coeff_algebraMap_mul, phi_zpow hφ, HahnSeries.coeff_single]
    split_ifs <;> simp
  have hB : ∀ (r : ι) (i : ℕ),
      (φ (l (σ r * x ^ i) • ((τ ^ p * gb r) * τ ^ (-(p : ℤ) * ((i : ℤ) + 1))))).coeff n =
        l (σ r * x ^ i) * (φ (τ ^ p * gb r)).coeff (n + (p : ℤ) * ((i : ℤ) + 1)) := by
    intro r i
    rw [Algebra.smul_def, laurent_coeff_algebraMap_mul, map_mul φ (τ ^ p * gb r), phi_zpow hφ, hcm]
    congr 2; ring
  simp only [map_sub, map_sum, ev_tmul, HahnSeries.coeff_sub, HahnSeries.coeff_sum, hA, hB]
  simp only [map_sub, map_sum, LinearMap.map_smul, smul_eq_mul, apply_ite (⇑l), map_zero] at hE
  refine Eq.trans ?_ hE
  congr 1
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => by ring

end RegularFormPowers
end G
end PadicSections
