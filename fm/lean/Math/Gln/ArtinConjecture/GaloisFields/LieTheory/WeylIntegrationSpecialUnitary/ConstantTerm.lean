import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSpecialUnitary.Eigenvalues
import Gln.ArtinConjecture.GaloisFields.Statements.RelativeTraceFormula.WeylIntegration
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open MeasureTheory Complex
noncomputable section
namespace ArtinGaloisProofs.SpecialUnitaryWeylMoments

theorem int_exp (k : ℤ) : ∫ θ in Set.Ioc (0:ℝ) 1, exp (2 * Real.pi * I * k * θ) = if k = 0 then 1 else 0 := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  split_ifs with hk
  · subst hk; simp
  · have hc : (2 * Real.pi * I * k : ℂ) ≠ 0 := by
      have : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [hpi, this, I_ne_zero]
    rw [integral_exp_mul_complex hc]
    have : exp (2 * Real.pi * I * k * 1) = 1 := by
      rw [mul_one, show (2 * Real.pi * I * k : ℂ) = k * (2 * Real.pi * I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [mul_one] at this; simp [this]

theorem int_mono (m : ℕ) (k : Fin m → ℤ) :
    ∫ θ in Set.pi Set.univ (fun _ : Fin m => Set.Ioc (0:ℝ) 1), ∏ i, exp (2 * Real.pi * I * k i * θ i) =
      if k = 0 then 1 else 0 := by
  rw [volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun i (θ : ℝ) => exp (2 * Real.pi * I * k i * θ))]
  simp only [int_exp, Finset.prod_boole]
  congr 1; simp [funext_iff]

def expTwoPiIUnit (r : ℝ) : ℂˣ := Units.mk0 (exp (2 * Real.pi * I * r)) (Complex.exp_ne_zero _)
def uu {n : ℕ} (θ : Fin (2 * n) → ℝ) : Fin (2 * n + 1) → ℂˣ := Fin.snoc (fun i => expTwoPiIUnit (θ i)) (∏ i, expTwoPiIUnit (θ i))⁻¹

theorem prod_uu_eq_one {n : ℕ} (θ : Fin (2 * n) → ℝ) : ∏ j, uu θ j = 1 := by
  rw [Fin.prod_univ_castSucc]; simp [uu, Fin.snoc_castSucc, Fin.snoc_last]

theorem specialTorusPoint_val_eq_snocInvProd {n : ℕ} (θ : Fin (2 * n) → ℝ) :
    (fun j => (uu θ j : ℂ)) = ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (fun i => exp (2 * Real.pi * I * θ i)) := by
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [uu, ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd, Fin.snoc_last, expTwoPiIUnit]
  · simp [uu, ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd, Fin.snoc_castSucc, expTwoPiIUnit]

theorem evalL_specialTorusPoint_monomial {n : ℕ} (θ : Fin (2 * n) → ℝ) (w : Fin (2 * n + 1) → ℤ) :
    evalL (uu θ) (mo w) = ∏ i : Fin (2 * n), exp (2 * Real.pi * I * ((w i.castSucc - w (Fin.last _) : ℤ) : ℂ) * θ i) := by
  rw [evalL_laurentMonomial, Fin.prod_univ_castSucc]
  simp only [uu, Fin.snoc_castSucc, Fin.snoc_last, inv_zpow', ← Finset.prod_zpow, Units.val_mul, Units.coe_prod]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Units.val_mul, ← zpow_add, Units.val_zpow_eq_zpow_val]
  simp only [expTwoPiIUnit, Units.val_mk0]
  rw [← Complex.exp_int_mul]; congr 1; push_cast; ring

def SpecialTorusConstantTerm {n : ℕ} (f : LL (2 * n + 1)) : ℂ :=
  ∑ w ∈ f.coeff.support, if (∀ i : Fin (2 * n), w i.castSucc = w (Fin.last _)) then f.coeff w else 0

theorem evalL_expand {N : ℕ} (u : Fin N → ℂˣ) (f : LL N) : evalL u f = ∑ w ∈ f.coeff.support, f.coeff w * evalL u (mo w) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  simp [Finsupp.sum, map_sum, mo, evalL, AddMonoidAlgebra.lift_single, smul_eq_mul]

theorem cont_mono {n : ℕ} (w : Fin (2 * n + 1) → ℤ) : Continuous fun θ : Fin (2 * n) → ℝ => evalL (uu θ) (mo w) := by
  simp only [evalL_specialTorusPoint_monomial]
  exact continuous_finset_prod _ fun i _ => Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply i)))

theorem torusMean_evalL {n : ℕ} (f : LL (2 * n + 1)) :
    ∫ θ in Set.pi Set.univ (fun _ : Fin (2 * n) => Set.Ioc (0:ℝ) 1), evalL (uu θ) f = SpecialTorusConstantTerm f := by
  have hx : ∀ θ : Fin (2 * n) → ℝ, evalL (uu θ) f = ∑ w ∈ f.coeff.support, f.coeff w * evalL (uu θ) (mo w) :=
    fun θ => evalL_expand _ _
  simp only [hx]
  rw [integral_finset_sum]
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [integral_const_mul]
    simp only [evalL_specialTorusPoint_monomial]
    rw [int_mono (2 * n) (fun i => w i.castSucc - w (Fin.last _))]
    split_ifs with h1 h2 h2
    · simp
    · exfalso; apply h2; intro i; have := congrFun h1 i; simp at this; omega
    · exfalso; apply h1; ext i; simp [h2 i]
    · simp
  · intro w _
    refine Integrable.const_mul ?_ _
    refine IntegrableOn.mono_set ?_ (Set.pi_mono fun _ _ => Set.Ioc_subset_Icc_self)
    exact (cont_mono w).continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)

section ct
variable {n : ℕ}
abbrev IsConstantWeight (w : Fin (2 * n + 1) → ℤ) : Prop := ∀ i : Fin (2 * n), w i.castSucc = w (Fin.last _)

theorem specialTorusConstantTerm_eq_sum_coeff (f : LL (2 * n + 1)) : SpecialTorusConstantTerm f = f.coeff.sum fun w c => if IsConstantWeight w then c else 0 := rfl
theorem constantTerm_add (f g : LL (2 * n + 1)) : SpecialTorusConstantTerm (f + g) = SpecialTorusConstantTerm f + SpecialTorusConstantTerm g := by
  simp only [specialTorusConstantTerm_eq_sum_coeff, AddMonoidAlgebra.coeff_add]
  rw [Finsupp.sum_add_index'] <;> intros <;> split_ifs <;> simp
theorem constantTerm_single₂ (w : Fin (2 * n + 1) → ℤ) (c : ℂ) : SpecialTorusConstantTerm (AddMonoidAlgebra.single w c) = if IsConstantWeight w then c else 0 := by
  rw [specialTorusConstantTerm_eq_sum_coeff, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]; split_ifs <;> rfl
theorem constantTerm_sum₂ {ι : Type} (s : Finset ι) (f : ι → LL (2 * n + 1)) : SpecialTorusConstantTerm (∑ i ∈ s, f i) = ∑ i ∈ s, SpecialTorusConstantTerm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [specialTorusConstantTerm_eq_sum_coeff]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, constantTerm_add, ih]
theorem constantTerm_smul (c : ℂ) (f : LL (2 * n + 1)) : SpecialTorusConstantTerm (c • f) = c * SpecialTorusConstantTerm f := by
  simp only [specialTorusConstantTerm_eq_sum_coeff, AddMonoidAlgebra.coeff_smul]
  rw [Finsupp.sum_smul_index, Finsupp.mul_sum]
  · refine Finset.sum_congr rfl fun w _ => ?_; simp only; split_ifs <;> simp
  · intro i; split_ifs <;> rfl

theorem isConstantWeight_iff (w : Fin (2 * n + 1) → ℤ) : IsConstantWeight w ↔ ∃ j, w = cst j := by
  constructor
  · intro h; refine ⟨w (Fin.last _), funext fun a => ?_⟩
    refine Fin.lastCases rfl (fun i => h i) a
  · rintro ⟨j, rfl⟩ i; rfl
end ct

section reflect
variable {N : ℕ}
def iota (N : ℕ) : LL N →ₐ[ℂ] LL N := AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ negAddMonoidHom

theorem iota_laurentMonomial (v : Fin N → ℤ) : iota N (mo v) = mo (-v) := by
  simp [iota, mo, AddMonoidAlgebra.mapDomain_single]

theorem iota_laurentVandermonde : iota N (LaurentVandermonde N) = ∑ σ : Equiv.Perm (Fin N), ((σ.sign : ℤ) : ℂ) • mo (-vs σ) := by
  rw [Av_eq_sum_sign_smul_mo, map_sum]; refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_smul, show (fun a => ((σ.symm a : ℕ) : ℤ)) = vs σ from rfl, iota_laurentMonomial]

theorem star_evalL_laurentVandermonde (u : Fin N → ℂˣ) (hu : ∀ i, star (u i : ℂ) = ((u i)⁻¹ : ℂˣ)) :
    star (evalL u (LaurentVandermonde N)) = evalL u (iota N (LaurentVandermonde N)) := by
  rw [iota_laurentVandermonde, Av_eq_sum_sign_smul_mo, map_sum, map_sum, star_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_smul, map_smul, show (fun a => ((σ.symm a : ℕ) : ℤ)) = vs σ from rfl, evalL_laurentMonomial, evalL_laurentMonomial, smul_eq_mul,
    smul_eq_mul, star_mul']
  congr 1
  · simp
  · simp only [Units.coe_prod, star_prod, Units.val_zpow_eq_zpow_val, star_zpow₀, hu, Pi.neg_apply, zpow_neg,
      Units.val_inv_eq_inv_val, inv_zpow']
end reflect
end ArtinGaloisProofs.SpecialUnitaryWeylMoments
