import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSymplectic.TorusPairingSymmetry
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.SymplecticWeylMoments

open AddMonoidAlgebra Finset MeasureTheory

variable {n : ℕ}

lemma ee_zpow_eq_exp (t : ℝ) (k : ℤ) : ee t ^ k = Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) * t)) := by
  rw [ee, ← Complex.exp_int_mul]; congr 1; ring

lemma continuous_ee_zpow (k : ℤ) : Continuous fun t : ℝ => ee t ^ k := by
  simp only [ee_zpow_eq_exp]; fun_prop

lemma integrableOn_Ioc {f : ℝ → ℂ} (hf : Continuous f) : IntegrableOn f (Set.Ioc (0 : ℝ) 1) :=
  (hf.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self

lemma Jab (a b : ℤ) (ha : 0 < a) (hb : 0 < b) :
    ∫ t in Set.Ioc (0 : ℝ) 1, (ee t ^ a - ee t ^ (-a)) * (starRingEnd ℂ) (ee t ^ b - ee t ^ (-b)) =
      if a = b then 2 else 0 := by
  have hc : ∀ (k : ℤ) (t : ℝ), (starRingEnd ℂ) (ee t ^ k) = ee t ^ (-k) := by
    intro k t; rw [ee_zpow_eq_exp, ee_zpow_eq_exp, ← Complex.exp_conj]; congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast, map_ofNat]; push_cast; ring
  have e : ∀ t : ℝ, (ee t ^ a - ee t ^ (-a)) * (starRingEnd ℂ) (ee t ^ b - ee t ^ (-b)) =
      (ee t ^ (a - b) + ee t ^ (b - a)) - (ee t ^ (a + b) + ee t ^ (-a - b)) := by
    intro t
    have h0 : ee t ≠ 0 := Complex.exp_ne_zero _
    rw [map_sub, hc, hc, neg_neg]
    simp only [sub_mul, mul_sub, ← zpow_add₀ h0]
    rw [show a + -b = a - b by ring, show -a + -b = -a - b by ring, show -a + b = b - a by ring]; ring
  simp only [e]
  have hi : ∀ k : ℤ, IntegrableOn (fun t : ℝ => ee t ^ k) (Set.Ioc (0 : ℝ) 1) := fun k => integrableOn_Ioc (continuous_ee_zpow k)
  rw [integral_sub (f := fun t => ee t ^ (a - b) + ee t ^ (b - a)) (g := fun t => ee t ^ (a + b) + ee t ^ (-a - b))
    ((hi _).add (hi _)) ((hi _).add (hi _)),
    integral_add (f := fun t => ee t ^ (a - b)) (g := fun t => ee t ^ (b - a)) (hi _) (hi _),
    integral_add (f := fun t => ee t ^ (a + b)) (g := fun t => ee t ^ (-a - b)) (hi _) (hi _)]
  simp only [ee_zpow_eq_exp, integral_e]
  rw [if_neg (by omega : a + b ≠ 0), if_neg (by omega : -a - b ≠ 0)]
  by_cases h : a = b
  · subst h; simp; norm_num
  · rw [if_neg (sub_ne_zero.2 h), if_neg (sub_ne_zero.2 (Ne.symm h)), if_neg h]; ring

lemma evaluation_property (θ : Fin n → ℝ) (i : Fin n) (k : ℤ) : ev θ (aa i k) = ee (θ i) ^ k - ee (θ i) ^ (-k) := by
  rw [aa, map_sub, ev_variablePow_eq_zpow, ev_variablePow_eq_zpow]

lemma ev_symplecticWeylDenominator_eq_sum_perm (θ : Fin n → ℝ) : ev θ (SymplecticWeylDenominator : Lr n) =
    ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∏ i, (ee (θ i) ^ ((n : ℤ) - σ i) - ee (θ i) ^ (-((n : ℤ) - σ i))) := by
  rw [SymplecticWeylDenominator, AlgHom.map_det, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, evaluation_property]

lemma prod_J (σ τ : Equiv.Perm (Fin n)) :
    ∏ i : Fin n, (if (n : ℤ) - σ i = (n : ℤ) - τ i then (2 : ℂ) else 0) = if σ = τ then 2 ^ n else 0 := by
  split_ifs with h
  · subst h; simp
  · obtain ⟨i, hi⟩ : ∃ i, σ i ≠ τ i := by
      by_contra hc; push Not at hc; exact h (Equiv.ext hc)
    refine Finset.prod_eq_zero (mem_univ i) ?_
    rw [if_neg]; intro h'; apply hi; ext; omega

theorem integral_normSq_symplecticWeylDenominator : ∫ θ in box n, ev θ (SymplecticWeylDenominator : Lr n) * (starRingEnd ℂ) (ev θ SymplecticWeylDenominator) = 2 ^ n * n.factorial := by
  set f : Equiv.Perm (Fin n) → Fin n → ℝ → ℂ := fun σ i t => ee t ^ ((n : ℤ) - σ i) - ee t ^ (-((n : ℤ) - σ i)) with hf
  have hcf : ∀ σ i, Continuous (f σ i) := fun σ i => (continuous_ee_zpow _).sub (continuous_ee_zpow _)
  have e1 : ∀ θ : Fin n → ℝ, ev θ (SymplecticWeylDenominator : Lr n) * (starRingEnd ℂ) (ev θ SymplecticWeylDenominator) =
      ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ∏ i, (f σ i (θ i) * (starRingEnd ℂ) (f τ i (θ i))) := by
    intro θ
    rw [ev_symplecticWeylDenominator_eq_sum_perm, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    rw [map_mul, map_prod, map_intCast, Finset.prod_mul_distrib]
    simp only [hf]; ring
  have hint : ∀ σ τ : Equiv.Perm (Fin n), IntegrableOn (fun θ : Fin n → ℝ =>
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        ∏ i, (f σ i (θ i) * (starRingEnd ℂ) (f τ i (θ i)))) (box n) := by
    intro σ τ
    refine integrableOn_box (continuous_const.mul (continuous_finsetProd _ fun i _ => ?_))
    exact ((hcf σ i).comp (continuous_apply i)).mul (Complex.continuous_conj.comp ((hcf τ i).comp (continuous_apply i)))
  simp only [e1]
  rw [integral_finsetSum _ fun σ _ => integrable_finsetSum _ fun τ _ => hint σ τ]
  rw [Finset.sum_congr rfl fun σ _ => integral_finsetSum _ fun τ _ => hint σ τ]
  have e2 : ∀ σ τ : Equiv.Perm (Fin n), ∫ θ in box n, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
      ∏ i, (f σ i (θ i) * (starRingEnd ℂ) (f τ i (θ i))) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) * (if σ = τ then 2 ^ n else 0) := by
    intro σ τ
    rw [integral_const_mul, integral_box_prod (fun i t => f σ i t * (starRingEnd ℂ) (f τ i t)), ← prod_J]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    exact Jab _ _ (by have := (σ i).isLt; omega) (by have := (τ i).isLt; omega)
  simp only [e2, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_congr rfl fun σ _ => by rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
    Int.cast_one, one_mul]]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]; ring

end ArtinGaloisProofs.SymplecticWeylMoments
