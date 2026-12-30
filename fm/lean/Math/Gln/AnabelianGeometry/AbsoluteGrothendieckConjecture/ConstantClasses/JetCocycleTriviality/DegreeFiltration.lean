import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.StepStatements

namespace AbsoluteGrothendieck.ConstantClassPlane.JetCocycleTriviality
open Matrix PowerSeries
noncomputable section
attribute [-instance] PowerSeries.algebraPowerSeries MvPowerSeries.algebraMvPowerSeries

variable {K : Type} [NontriviallyNormedField K] [CharZero K] {k R : ℕ}

theorem degreeVanishing_mul_left (g : IteratedPowerSeries K) {f : IteratedPowerSeries K} (hf : Deg k f) : Deg k (g * f) := by
  intro i j hij
  unfold co
  rw [coeff_mul, map_sum]
  refine Finset.sum_eq_zero fun a ha => ?_
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun b hb => ?_
  have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
  have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hb
  have := hf a.2 b.2 (by omega)
  unfold co at this
  rw [this, mul_zero]

theorem degreeVanishing_add {f g : IteratedPowerSeries K} (hf : Deg k f) (hg : Deg k g) : Deg k (f + g) := by
  intro i j hij
  have h1 := hf i j hij
  have h2 := hg i j hij
  unfold co at *
  rw [map_add, map_add, h1, h2, add_zero]

theorem degreeVanishing_zero : Deg k (0 : IteratedPowerSeries K) := fun i j _ => by simp [co]

theorem Deg_mulVec (U : Matrix (Fin R) (Fin R) (IteratedPowerSeries K)) {v : Fin R → IteratedPowerSeries K} (hv : ∀ r, Deg k (v r)) (r : Fin R) :
    Deg k ((U *ᵥ v) r) := by
  show Deg k (∑ r', U r r' * v r')
  exact Finset.sum_induction _ (Deg k) (fun _ _ => degreeVanishing_add) degreeVanishing_zero fun _ _ => degreeVanishing_mul_left _ (hv _)

theorem deg_Ep {f : IteratedPowerSeries K} (hf : Deg k f) : Deg k (PlaneEulerOperator f) := by
  intro i j hij
  have h1 := hf i j hij
  unfold co PlaneEulerOperator at *
  cases i with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul, coeff_derivative, show ((n : K⟦X⟧) + 1) = C ((n : K) + 1) by simp, coeff_mul_C, h1,
      zero_mul]

theorem degreeVanishing_coeffMapRescale (σ : K →+* K) (c : K) {f : IteratedPowerSeries K} (hf : Deg k f) : Deg k (coeffMapRescale σ c f) := by
  intro i j hij
  have h1 := hf i j hij
  unfold co coeffMapRescale at *
  rw [RingHom.comp_apply, coeff_rescale, ← map_pow, coeff_C_mul, coeff_map, coeff_map, h1, map_zero, mul_zero]

theorem coeffMapRescale_smul (σ : K →+* K) (c : K) (a : K⟦X⟧) (f : IteratedPowerSeries K) :
    coeffMapRescale σ c (a • f) = PowerSeries.map σ a • coeffMapRescale σ c f := by
  refine PowerSeries.ext fun i => ?_
  simp only [coeffMapRescale, RingHom.comp_apply, coeff_rescale, coeff_map, map_smul, smul_eq_mul, map_mul]
  ring

def degreeVanishingSubmodule (K : Type) [NontriviallyNormedField K] [CharZero K] (k R : ℕ) : Submodule K⟦X⟧ (Fin R → IteratedPowerSeries K) where
  carrier := {u | ∀ r, Deg k (u r)}
  zero_mem' := fun _ => degreeVanishing_zero
  add_mem' := fun hu hv r => degreeVanishing_add (hu r) (hv r)
  smul_mem' := fun a u hu r => by
    rw [Pi.smul_apply, smul_eq_C_mul]; exact degreeVanishing_mul_left _ (hu r)

def thetaLinearMap (T : Matrix (Fin R) (Fin R) (IteratedPowerSeries K)) : (Fin R → IteratedPowerSeries K) →ₗ[K⟦X⟧] (Fin R → IteratedPowerSeries K) where
  toFun := ThP T
  map_add' u v := by
    funext r
    simp only [ThP, PlaneEulerOperator, Pi.add_apply, mulVec_add, map_add, mul_add]; ring
  map_smul' a u := by
    funext r
    simp only [ThP, PlaneEulerOperator, Pi.smul_apply, mulVec_smul, Derivation.map_smul, mul_smul_comm, smul_add, RingHom.id_apply]

def twistedSemilinearMap (σ : K →+* K) (c : K) (t : IteratedPowerSeries K) (U : Matrix (Fin R) (Fin R) (IteratedPowerSeries K)) :
    (Fin R → IteratedPowerSeries K) →ₛₗ[PowerSeries.map σ] (Fin R → IteratedPowerSeries K) where
  toFun v := t • (U *ᵥ fun r => coeffMapRescale σ c (v r))
  map_add' u v := by
    rw [← smul_add, ← mulVec_add]
    congr 2
    funext r
    simp
  map_smul' a u := by
    have h : (fun r => coeffMapRescale σ c ((a • u) r)) = PowerSeries.map σ a • fun r => coeffMapRescale σ c (u r) :=
      funext fun r => coeffMapRescale_smul σ c a (u r)
    rw [h, mulVec_smul, smul_comm]

theorem degreeVanishingSubmodule_le_comap_theta (T : Matrix (Fin R) (Fin R) (IteratedPowerSeries K)) : degreeVanishingSubmodule K k R ≤ (degreeVanishingSubmodule K k R).comap (thetaLinearMap T) :=
  fun _ hu r => degreeVanishing_add (deg_Ep (hu r)) (Deg_mulVec T hu r)

theorem degreeVanishingSubmodule_le_comap_twisted (σ : K →+* K) (c : K) (t : IteratedPowerSeries K) (U : Matrix (Fin R) (Fin R) (IteratedPowerSeries K)) :
    degreeVanishingSubmodule K k R ≤ (degreeVanishingSubmodule K k R).comap (twistedSemilinearMap σ c t U) :=
  fun _ hu r => degreeVanishing_mul_left t (Deg_mulVec U (fun r' => degreeVanishing_coeffMapRescale σ c (hu r')) r)

end
end AbsoluteGrothendieck.ConstantClassPlane.JetCocycleTriviality
