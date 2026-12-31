import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSymplectic.RadialOperator
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.SymplecticWeylMoments

open AddMonoidAlgebra Finset MeasureTheory

variable {n : ℕ}

def ee (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

def chr (θ : Fin n → ℝ) : Multiplicative (Fin n → ℤ) →* ℂ where
  toFun μ := Complex.exp (2 * Real.pi * Complex.I * ∑ j, ((Multiplicative.toAdd μ j : ℤ) : ℂ) * θ j)
  map_one' := by simp
  map_mul' μ ν := by
    rw [← Complex.exp_add]; congr 1
    simp only [toAdd_mul, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]; ring

def ev (θ : Fin n → ℝ) : Lr n →ₐ[ℂ] ℂ := AddMonoidAlgebra.lift ℂ ℂ (Fin n → ℤ) (chr θ)

lemma ev_single (θ : Fin n → ℝ) (μ : Fin n → ℤ) (c : ℂ) :
    ev θ (single μ c) = c * Complex.exp (2 * Real.pi * Complex.I * ∑ j, ((μ j : ℤ) : ℂ) * θ j) := by
  rw [ev, lift_single, smul_eq_mul]; rfl

lemma ev_mon (θ : Fin n → ℝ) (μ : Fin n → ℤ) :
    ev θ (mon μ) = ∏ j, Complex.exp (2 * Real.pi * Complex.I * (((μ j : ℤ) : ℂ) * θ j)) := by
  rw [mon, ev_single, one_mul, Finset.mul_sum, Complex.exp_sum]

lemma ev_variablePow_eq_zpow (θ : Fin n → ℝ) (i : Fin n) (k : ℤ) : ev θ (xp i k) = ee (θ i) ^ k := by
  rw [xp, ev_mon, Finset.prod_eq_single i]
  · rw [Pi.single_eq_same, ee, ← Complex.exp_int_mul]; congr 1; ring
  · intro b _ hb; rw [Pi.single_eq_of_ne hb]; simp
  · simp

def box (n : ℕ) : Set (Fin n → ℝ) := Set.pi Set.univ fun _ => Set.Ioc (0 : ℝ) 1

lemma integral_box_prod (f : Fin n → ℝ → ℂ) :
    ∫ θ in box n, ∏ i, f i (θ i) = ∏ i, ∫ t in Set.Ioc (0 : ℝ) 1, f i t := by
  rw [box, MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod f

lemma integral_e (k : ℤ) : ∫ t in Set.Ioc (0 : ℝ) 1, Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) * t)) =
    if k = 0 then 1 else 0 := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  split_ifs with hk
  · subst hk; simp
  · have hc : (2 * Real.pi * Complex.I * k : ℂ) ≠ 0 := by
      have : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      simp [Real.pi_ne_zero, Complex.I_ne_zero, this]
    have e : ∀ t : ℝ, Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) * t)) =
        Complex.exp ((2 * Real.pi * Complex.I * k) * t) := fun t => by ring_nf
    simp only [e]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp ((2 * Real.pi * Complex.I * k) * ((1 : ℝ) : ℂ)) = 1 := by
      rw [Complex.ofReal_one, mul_one, show (2 * Real.pi * Complex.I * k : ℂ) = k * (2 * Real.pi * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [h1]; simp

def TorusPairing (u v : Lr n) : ℂ := ∫ θ in box n, ev θ u * (starRingEnd ℂ) (ev θ v)

lemma torusPairing_mon_mon (μ ν : Fin n → ℤ) : TorusPairing (mon μ) (mon ν) = if μ = ν then 1 else 0 := by
  have e : ∀ θ : Fin n → ℝ, ev θ (mon μ) * (starRingEnd ℂ) (ev θ (mon ν)) =
      ∏ j, Complex.exp (2 * Real.pi * Complex.I * ((((μ j - ν j : ℤ)) : ℂ) * θ j)) := by
    intro θ
    rw [ev_mon, ev_mon, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Complex.exp_conj, ← Complex.exp_add]; congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast, map_ofNat]; push_cast; ring
  simp only [TorusPairing, e]
  rw [integral_box_prod (fun j t => Complex.exp (2 * Real.pi * Complex.I * ((((μ j - ν j : ℤ)) : ℂ) * t)))]
  simp only [integral_e]
  split_ifs with h
  · subst h; simp
  · obtain ⟨j, hj⟩ : ∃ j, μ j ≠ ν j := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (mem_univ j) (by rw [if_neg (sub_ne_zero.2 hj)])

end ArtinGaloisProofs.SymplecticWeylMoments
