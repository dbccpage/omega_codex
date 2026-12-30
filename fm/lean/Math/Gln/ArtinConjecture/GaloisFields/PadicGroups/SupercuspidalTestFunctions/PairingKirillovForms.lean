import Gln.ArtinConjecture.GaloisFields.PadicGroups.SupercuspidalTestFunctions.PeriodMatrixCoefficient
import Gln.ArtinConjecture.GaloisFields.PadicGroups.SupercuspidalTestFunctions.IntegralsModuloCentre
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SupercuspidalFixedPlace
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.G1 WhittakerFunctionals LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal
set_option linter.unusedSectionVars false
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} {Q : QS G}
  {m n : ℕ} {σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)} {W₁ W₂ u₁ u₂ : Q.x.G (m + 1) → ℂ}

theorem unipotentMatrix_eq_unipotentChart_val (b : ArtinGalois.EllipticWhittakerLocal.QL.Tri n → Q.x.K) : Q.uT b = (uM b).val := by
  rw [unipotentChart_val₂]
  ext i j
  by_cases e : i = j
  · subst e; simp [QS.uT, nM]
  · by_cases l : i < j <;> simp [QS.uT, nM, e, l]

theorem genericChar_eq_char_superdiagonalSum (b : ArtinGalois.EllipticWhittakerLocal.QL.Tri n → Q.x.K) : Q.splitUnipotentCharacter b = (Q.D.ψ (supA (uM b).val) : ℂ) := by
  unfold QS.splitUnipotentCharacter
  congr 2
  rw [sup_eq, ← Fintype.sum_prod_type']
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun p hp => ?_) fun p => ?_
  · rw [if_neg]
    exact fun e => hp ⟨⟨p, Fin.lt_def.2 (by omega)⟩, rfl⟩
  · by_cases e : p.1.1.val + 1 = p.1.2.val
    · rw [if_pos e, if_pos e, unipotentChart_val₂, Matrix.add_apply, one_apply_ne p.2.ne, zero_add]
      simp [nM, show p.1.1 < p.1.2 from p.2]
    · rw [if_neg e, if_neg e]

theorem haarModCentre_eq_cut (f : Matrix (Fin n) (Fin n) Q.x.K → ℂ) : Q.haarIntegralModCenter f = Z Q.D (cut f) := by
  classical
  refine congrArg (LocalCorrespondence.iwasawaIntegral₂ Q.D) (funext fun g => ?_)
  have e : ∀ b, InCentralPeriodShell (uM b * g) ↔ InCentralPeriodShell g := fun b => (sd_mul (by rw [unipotentChart_val₂, det_one_add_strictUpper₂, norm_one])).1
  by_cases h : InCentralPeriodShell g
  · rw [if_pos (show _ ∧ _ from h)]
    simp only [cut, e, if_pos h, Units.val_mul, unipotentMatrix_eq_unipotentChart_val]
  · rw [if_neg (show ¬ (_ ∧ _) from h)]
    simp [cut, e, h]

theorem two_mul_dv_ne_zero (Q : QS G) : (2 : Q.x.K) * Q.dv ≠ 0 := fun h => Q.Dy.ne <| AddChar.ext _ _ fun a => by
  show Q.Dy.ψ a = (1 : AddChar Q.y.K Circle) a
  rw [Q.psiF, show (2 : Q.x.K) * algebraMap k Q.x.K G.δ = 0 from h, zero_mul, AddChar.map_zero_eq_one,
    AddChar.one_apply]

theorem integral_pi_splitQuotientMeasure (Q : QS G) (n : ℕ) : ∃ ρ : ℂ, ρ ≠ 0 ∧ ∀ f : (ArtinGalois.EllipticWhittakerLocal.QL.Tri n → Q.x.K) → ℂ,
    ∫ b, f b ∂(Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri n => Q.splitQuotientMeasure) =
      ρ * ∫ b, f b ∂(Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri n => Q.D.dx) := by
  have := Q.D.haar
  set t := ‖(2 : Q.x.K) * Q.dv‖ ^ (-(1 / 2 : ℝ)) with ht
  have t0 : 0 < t := Real.rpow_pos_of_pos (norm_pos_iff.2 (two_mul_dv_ne_zero Q)) _
  have : Q.splitQuotientMeasure.IsAddHaarMeasure := by
    rw [QS.splitQuotientMeasure, ← ht]
    exact Measure.IsAddHaarMeasure.smul Q.D.dx (ENNReal.ofReal_pos.2 t0).ne' ENNReal.ofReal_ne_top
  refine ⟨((t ^ Fintype.card (ArtinGalois.EllipticWhittakerLocal.QL.Tri n) : ℝ) : ℂ), by exact_mod_cast (pow_pos t0 _).ne', fun f => ?_⟩
  have e : (Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri n => Q.splitQuotientMeasure) =
      ENNReal.ofReal (t ^ Fintype.card (ArtinGalois.EllipticWhittakerLocal.QL.Tri n)) • Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri n => Q.D.dx :=
    Measure.pi_eq fun s _ => by
      rw [QS.splitQuotientMeasure, ← ht]
      simp [Measure.pi_pi, Finset.prod_mul_distrib, ENNReal.ofReal_pow t0.le]
  rw [e, integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg t0.le _), Complex.real_smul]

theorem phi_lc (hD : Q.Dist σ₁ σ₂) (h1 : u₁ ∈ σ₁.Wh Q.D.ψ) (h2 : u₂ ∈ σ₂.Wh Q.D.ψ⁻¹) :
    IsLocallyConstant fun g : Q.x.G (m + 1) => Q.SplitTestFunctionOfWhittaker u₁ u₂ g.val := by
  obtain ⟨M, hM⟩ := test_lr hD h1 h2
  refine lc_right ((principalCongruenceSubgroupGL_open M).mem_nhds (one_mem (PrincipalCongruenceSubgroupGL Q.x.v (Fin (m + 1)) M))) fun g a ha => ?_
  simpa using hM g 1 a (one_mem _) ha

theorem inv_addChar_apply_eq_conj (ψ : AddChar Q.x.K Circle) (a : Q.x.K) : ((ψ⁻¹ a : Circle) : ℂ) = conj (ψ a : ℂ) := by
  rw [AddChar.inv_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

variable {ρ : ℂ}

theorem wp (hρ : ∀ f : (ArtinGalois.EllipticWhittakerLocal.QL.Tri (m + 1) → Q.x.K) → ℂ,
      ∫ b, f b ∂(Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri (m + 1) => Q.splitQuotientMeasure) =
        ρ * ∫ b, f b ∂(Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri (m + 1) => Q.D.dx))
    {Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ} (hl : IsLocallyConstant fun g : Q.x.G (m + 1) => Φ g.val)
    (hW : ∀ g₁ g₂, Q.SplitWhittakerOfTestFunction Φ g₁ g₂ = W₁ g₁ * W₂ g₂) (ρ0 : ρ ≠ 0) (g₁ g₂ : Q.x.G (m + 1)) :
    (∫ b, Φ (g₁⁻¹ * (uM b)⁻¹ * g₂).val * conj (Q.D.ψ (supA (uM b).val) : ℂ)
        ∂(Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri (m + 1) => Q.D.dx)) = ρ⁻¹ * (W₁ g₁ * W₂ g₂) ∧
      (∫ b, Φ (g₁⁻¹ * uM b * g₂).val * (Q.D.ψ (supA (uM b).val) : ℂ)
        ∂(Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri (m + 1) => Q.D.dx)) = ρ⁻¹ * (W₁ g₁ * W₂ g₂) := by
  have e := hW g₁ g₂
  rw [QS.SplitWhittakerOfTestFunction, hρ] at e
  simp only [unipotentMatrix_eq_unipotentChart_val, genericChar_eq_char_superdiagonalSum, ← Matrix.coe_units_inv, ← Units.val_mul] at e
  have a := (eq_inv_mul_iff_mul_eq₀ ρ0).2 e
  refine ⟨a, ?_⟩
  have hs : Continuous fun u : Q.x.G (m + 1) => (Q.D.ψ (supA u.val) : ℂ) :=
    continuous_subtype_val.comp (Q.D.cont.comp (continuous_superdiagonalSum.comp Units.continuous_val))
  have := inv_pi Q.D (f := fun u => Φ (g₁⁻¹ * u * g₂).val * (Q.D.ψ (supA u.val) : ℂ))
    ((hl.continuous.comp ((continuous_const_mul g₁⁻¹).mul continuous_const)).mul hs)
  rw [← this, ← a]
  refine integral_congr_ae (.of_forall fun b => ?_)
  beta_reduce
  rw [superdiagonalSum_inv (uniT_uM b), AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

theorem unipotentQuotientIntegral_const_mul_eq (a : ℂ) (f : Q.x.G n → ℂ) : LocalCorrespondence.iwasawaIntegral₂ Q.D (fun g => a * f g) = a * LocalCorrespondence.iwasawaIntegral₂ Q.D f := by
  obtain ⟨c, -, hc⟩ := LocalCorrespondence.jacquet_piatetski_shapiro_shalika_first_property Q.x Q.D n
  rw [hc, hc, intN_mul, mul_left_comm]

theorem inner₁ {C : ℂ} (C0 : C ≠ 0) (hC : ∀ F : Q.x.G (m + 1) → ℂ, Continuous F → HasCompactSupport F →
      Z Q.D F = C * ∫ g, F g ∂hG Q.x (m + 1))
    {Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ} (hl : IsLocallyConstant fun g : Q.x.G (m + 1) => Φ g.val)
    (hs : HasCompactSupport (cut Φ))
    (hw : ∀ g₁ g₂ : Q.x.G (m + 1), ∫ b, Φ (g₁⁻¹ * uM b * g₂).val * (Q.D.ψ (supA (uM b).val) : ℂ)
        ∂(Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri (m + 1) => Q.D.dx) = ρ⁻¹ * (W₁ g₁ * W₂ g₂))
    (h2 : u₂ ∈ σ₂.Wh Q.D.ψ⁻¹) (hd : ∀ h : Q.x.G m, W₁ (dG h) ≠ 0 → ‖h.val.det‖ = 1) :
    ∃ a : ℂ, ∀ h : Q.x.G m, ∫ g, cut Φ g * conj (u₂ (dG h * g)) ∂hG Q.x (m + 1) = a * W₁ (dG h) := by
  classical
  refine ⟨C⁻¹ * LocalCorrespondence.iwasawaIntegral₂ Q.D fun g => if InCentralPeriodShell g then conj (u₂ g) * (ρ⁻¹ * W₂ g) else 0, fun h => ?_⟩
  have hc : Continuous fun g => cut Φ ((dG h)⁻¹ * g) * conj (u₂ g) :=
    ((cut_lc hl).continuous.comp (continuous_const_mul _)).mul (Complex.continuous_conj.comp (isLocallyConstant_of_mem_whittakerModel h2).continuous)
  have hcs : HasCompactSupport fun g => cut Φ ((dG h)⁻¹ * g) * conj (u₂ g) :=
    (hs.comp_homeomorph (Homeomorph.mulLeft (dG h)⁻¹)).mul_right
  rw [← integral_mul_left_eq_self (μ := hG Q.x (m + 1)) (fun g => cut Φ g * conj (u₂ (dG h * g))) (dG h)⁻¹]
  simp only [mul_inv_cancel_left]
  rw [mul_assoc C⁻¹, eq_inv_mul_iff_mul_eq₀ C0, ← hC _ hc hcs, Z, mul_comm _ (W₁ (dG h)), ← unipotentQuotientIntegral_const_mul_eq]
  refine congrArg (LocalCorrespondence.iwasawaIntegral₂ Q.D) (funext fun g => ?_)
  have e : ∀ b, cut Φ ((dG h)⁻¹ * (uM b * g)) * conj (u₂ (uM b * g)) = (if InCentralPeriodShell ((dG h)⁻¹ * g) then conj (u₂ g) else 0) *
      (Φ ((dG h)⁻¹ * uM b * g).val * (Q.D.ψ (supA (uM b).val) : ℂ)) := fun b => by
    have : InCentralPeriodShell ((dG h)⁻¹ * (uM b * g)) ↔ InCentralPeriodShell ((dG h)⁻¹ * g) := by
      simp [InCentralPeriodShell, det_mul, unipotentChart_val₂, det_one_add_strictUpper₂]
    rw [cut, if_congr this rfl rfl, whittaker_unitriangular_mul₂ h2 (uniT_uM b), inv_addChar_apply_eq_conj, map_mul, Complex.conj_conj]
    simp only [← mul_assoc]
    split_ifs <;> ring
  simp only [e, integral_const_mul, hw]
  by_cases hh : W₁ (dG h) = 0
  · simp [hh]
  · simp only [(sd_mul (d := (dG h)⁻¹) (g := g) (by
      rw [Matrix.coe_units_inv, det_nonsing_inv, Ring.inverse_eq_inv', norm_inv, det_dG_eq_det, hd h hh, inv_one])).1]
    split_ifs <;> ring

theorem inner₂ {C : ℂ} (C0 : C ≠ 0) (hC : ∀ F : Q.x.G (m + 1) → ℂ, Continuous F → HasCompactSupport F →
      Z Q.D F = C * ∫ g, F g ∂hG Q.x (m + 1))
    {Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ} (hl : IsLocallyConstant fun g : Q.x.G (m + 1) => Φ g.val)
    (hs : HasCompactSupport (cut Φ))
    (hw : ∀ g₁ g₂ : Q.x.G (m + 1), ∫ b, Φ (g₁⁻¹ * (uM b)⁻¹ * g₂).val * conj (Q.D.ψ (supA (uM b).val) : ℂ)
        ∂(Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri (m + 1) => Q.D.dx) = ρ⁻¹ * (W₁ g₁ * W₂ g₂))
    (h1 : u₁ ∈ σ₁.Wh Q.D.ψ) (hd : ∀ h : Q.x.G m, W₂ (dG h) ≠ 0 → ‖h.val.det‖ = 1) :
    ∃ a : ℂ, ∀ h : Q.x.G m, ∫ g, cut Φ g⁻¹ * conj (u₁ (dG h * g)) ∂hG Q.x (m + 1) = a * W₂ (dG h) := by
  classical
  refine ⟨C⁻¹ * LocalCorrespondence.iwasawaIntegral₂ Q.D fun g => if InCentralPeriodShell g⁻¹ then conj (u₁ g) * (ρ⁻¹ * W₁ g) else 0, fun h => ?_⟩
  have hc : Continuous fun g => cut Φ (g⁻¹ * dG h) * conj (u₁ g) :=
    ((cut_lc hl).continuous.comp (continuous_inv.mul continuous_const)).mul
      (Complex.continuous_conj.comp (isLocallyConstant_of_mem_whittakerModel h1).continuous)
  have hcs : HasCompactSupport fun g => cut Φ (g⁻¹ * dG h) * conj (u₁ g) :=
    (hs.comp_homeomorph ((Homeomorph.inv (Q.x.G (m + 1))).trans (Homeomorph.mulRight (dG h)))).mul_right
  rw [← integral_mul_left_eq_self (μ := hG Q.x (m + 1)) (fun g => cut Φ g⁻¹ * conj (u₁ (dG h * g))) (dG h)⁻¹]
  simp only [_root_.mul_inv_rev, inv_inv, mul_inv_cancel_left]
  rw [mul_assoc C⁻¹, eq_inv_mul_iff_mul_eq₀ C0, ← hC _ hc hcs, Z, mul_comm _ (W₂ (dG h)), ← unipotentQuotientIntegral_const_mul_eq]
  refine congrArg (LocalCorrespondence.iwasawaIntegral₂ Q.D) (funext fun g => ?_)
  have e : ∀ b, cut Φ ((uM b * g)⁻¹ * dG h) * conj (u₁ (uM b * g)) = (if InCentralPeriodShell (g⁻¹ * dG h) then conj (u₁ g) else 0) *
      (Φ (g⁻¹ * (uM b)⁻¹ * dG h).val * conj (Q.D.ψ (supA (uM b).val) : ℂ)) := fun b => by
    have : InCentralPeriodShell ((uM b * g)⁻¹ * dG h) ↔ InCentralPeriodShell (g⁻¹ * dG h) := by
      simp [InCentralPeriodShell, det_mul, unipotentChart_val₂, det_one_add_strictUpper₂, Matrix.coe_units_inv, det_nonsing_inv]
    rw [cut, if_congr this rfl rfl, whittaker_unitriangular_mul₂ h1 (uniT_uM b), map_mul]
    simp only [_root_.mul_inv_rev]
    split_ifs <;> ring
  simp only [e, integral_const_mul, hw]
  by_cases hh : W₂ (dG h) = 0
  · simp [hh]
  · simp only [(sd_mul (d := dG h) (g := g⁻¹) (by rw [det_dG_eq_det, hd h hh])).2]
    split_ifs <;> ring

end ArtinGaloisProofs.SupercuspidalFixedPlace
