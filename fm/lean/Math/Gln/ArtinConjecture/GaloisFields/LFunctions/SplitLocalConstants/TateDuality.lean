import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.BrauerInduction
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.Statement
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.GaloisSide

open scoped NumberField Classical Topology WithZeroTopology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField Filter MeasureTheory WithZero
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.SplitTateLocalConstantDuality
open ClassFieldsTheory.H
variable {x : Pt} {ψ : AddChar x.K Circle} {dx : Measure x.K} {χ : x.Kˣ →* ℂˣ}

theorem psiInv (g : GoodPsi x ψ) : GoodPsi x ψ⁻¹ :=
  ⟨by
    have : (⇑ψ⁻¹ : x.K → Circle) = fun y => ψ (-y) := funext fun y => AddChar.inv_apply ψ y
    rw [this]; exact g.1.comp continuous_neg,
   fun h => g.2 (inv_eq_one.1 h)⟩

theorem nPsiInv (ψ : AddChar x.K Circle) : nPsi x ψ⁻¹ = nPsi x ψ := by
  unfold nPsi
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq, AddChar.inv_apply]
  exact ⟨fun h y hy => by simpa using h (-y) (by rwa [Valuation.map_neg]),
    fun h y hy => h (-y) (by rwa [Valuation.map_neg])⟩

theorem sdInv (ψ : AddChar x.K Circle) : WeilDeligneTheory.sd x ψ⁻¹ = WeilDeligneTheory.sd x ψ := by
  unfold WeilDeligneTheory.sd
  rw [nPsiInv]

theorem phiVal (χ : x.Kˣ →* ℂˣ) (a : x.Kˣ) : phi χ ((a⁻¹ * a : x.Kˣ) : x.K) = 1 := by
  simp [phi_one]

theorem gauss [dx.IsAddHaarMeasure] (g : GoodPsi x ψ) (hχ : Continuous χ) :
    tate x χ ψ dx * tate x χ⁻¹ ψ⁻¹ dx =
      (x.q : ℂ) ^ ((cond x χ : ℤ) + nPsi x ψ) * ((x.q : ℂ) ^ nPsi x ψ * ((dx.real x.O : ℝ) : ℂ) ^ 2) := by
  have q := q_ne x
  obtain ⟨γ, hγ⟩ := ClassFieldsTheory.H.ex_val x (-(cond x χ + nPsi x ψ))
  replace hγ := completion_ord_eq_iff.2 hγ
  have hi : Continuous ⇑χ⁻¹ := hχ.inv
  have g' := psiInv g
  have hγ' : od γ = cond x χ⁻¹ + nPsi x ψ⁻¹ := by rw [cond_inv, nPsiInv, hγ]
  have L1 : HasSupportAndPeriodLevel ((cond x χ : ℤ) + 1 + |od γ|) (phi χ) := (hasSupportAndPeriodLevel_characterTestFunction hχ).mono (by have := abs_nonneg (od γ); omega)
  have L2 : HasSupportAndPeriodLevel ((cond x χ : ℤ) + 1 + |od γ|) (fun y : x.K => phi χ⁻¹ (γ * y)) := by
    have := (hasSupportAndPeriodLevel_characterTestFunction hi).scale γ
    rwa [cond_inv] at this
  generalize hm : (cond x χ : ℤ) + 1 + |od γ| = m at L1 L2
  have m0 : 0 ≤ m := by have := abs_nonneg (od γ); omega
  set M := max m (nPsi x ψ + m) with hM
  have key := fourierInversion_fubini (dx := dx) g L1.int M (1 : x.K)
  have F : ∀ z : x.K, ∫ y, phi χ y * ψ (z * (y - 1)) ∂dx =
      ((x.q : ℂ) ^ (-od γ) * (χ γ : ℂ)⁻¹ * tate x χ ψ dx) * (phi χ⁻¹ (γ * z) * (ψ⁻¹ z : ℂ)) := fun z => by
    have e : ∀ y, phi χ y * (ψ (z * (y - 1)) : ℂ) = phi χ y * ψ (y * z) * (ψ⁻¹ z : ℂ) := fun y => by
      rw [show z * (y - 1) = y * z + -z by ring, AddChar.map_add_eq_mul, Circle.coe_mul, AddChar.inv_apply]
      ring
    simp only [e, integral_mul_const, phi_hat g hχ hγ z]
    ring
  have S : ∀ z : x.K, ClassFieldsTheory.H.ind M z * (phi χ⁻¹ (γ * z) * (ψ⁻¹ z : ℂ)) = phi χ⁻¹ (γ * z) * (ψ⁻¹ z : ℂ) := fun z => by
    by_cases h : phi χ⁻¹ (γ * z) = 0
    · simp [h]
    · have := (L2.2 z h).trans (exp_le_exp.2 (le_max_left m (nPsi x ψ + m)))
      rw [ClassFieldsTheory.H.ind, if_pos this, one_mul]
  have R : ∀ y : x.K, phi χ y * ClassFieldsTheory.H.ind (nPsi x ψ - M) (y - 1) = ClassFieldsTheory.H.ind (nPsi x ψ - M) (y - 1) := fun y => by
    unfold ClassFieldsTheory.H.ind; split_ifs with hy
    · have := L1.1 1 (y - 1) (hy.trans (exp_le_exp.2 (by have := le_max_right m (nPsi x ψ + m); omega)))
      rw [add_sub_cancel, phi_one] at this
      rw [this, mul_one]
    · simp
  have H2 : ∫ z, phi χ⁻¹ (γ * z) * (ψ⁻¹ z : ℂ) ∂dx = (χ γ : ℂ) * tate x χ⁻¹ ψ⁻¹ dx := by
    have e := int_mul (dx := dx) γ fun z : x.K => phi χ⁻¹ z * (ψ⁻¹ (z * (γ⁻¹ : x.Kˣ)) : ℂ)
    have e2 : ∀ z : x.K, (γ : x.K) * z * ((γ⁻¹ : x.Kˣ) : x.K) = z := fun z => by
      rw [mul_comm (γ : x.K) z, mul_assoc, Units.mul_inv, mul_one]
    simp only [e2] at e
    have i2 : (χ⁻¹)⁻¹ = χ := MonoidHom.ext fun a => by simp
    rw [e, phi_hat g' hi hγ', i2, Units.mul_inv, phi_one, mul_one, MonoidHom.inv_apply, Units.val_inv_eq_inv_val,
      inv_inv, ← mul_assoc, ← mul_assoc, ← zpow_add₀ q]
    simp
  rw [show (fun z : x.K => ClassFieldsTheory.H.ind M z * ∫ y, phi χ y * ψ (z * (y - 1)) ∂dx) = fun z : x.K =>
      ((x.q : ℂ) ^ (-od γ) * (χ γ : ℂ)⁻¹ * tate x χ ψ dx) * (phi χ⁻¹ (γ * z) * (ψ⁻¹ z : ℂ)) from
    funext fun z => by rw [F, mul_left_comm, S], integral_const_mul, H2] at key
  simp only [R, int_ind, integral_sub_right_eq_self (ClassFieldsTheory.H.ind (nPsi x ψ - M))] at key
  have hc : (χ γ : ℂ) ≠ 0 := Units.ne_zero _
  rw [show (cond x χ : ℤ) + nPsi x ψ = od γ from hγ.symm]
  rw [zpow_sub₀ q, zpow_neg] at key
  have := zpow_ne_zero (od γ) q
  have := zpow_ne_zero M q
  field_simp at key ⊢
  linear_combination key

theorem tateDual [dx.IsAddHaarMeasure] (g : GoodPsi x ψ) (hχ : Continuous χ) :
    tate x χ ψ dx * tate x (χ⁻¹ * E.om x 1) ψ⁻¹ dx = (x.q : ℂ) ^ nPsi x ψ * ((dx.real x.O : ℝ) : ℂ) ^ 2 := by
  rw [E.tate_mul_normQuasicharacter, cond_inv, nPsiInv, Complex.cpow_one, ← mul_assoc, gauss g hχ]
  push_cast
  rw [zpow_neg]
  have := zpow_ne_zero ((cond x χ : ℤ) + nPsi x ψ) (q_ne x)
  field_simp

end ArtinGaloisProofs.SplitTateLocalConstantDuality
