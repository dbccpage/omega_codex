import Gln.ArtinConjecture.GaloisFields.PadicGroups.SupercuspidalTestFunctions.PairingSplits
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitSchurOrthogonality
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.G1 WhittakerFunctionals LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.SupercuspidalFixedPlace
set_option linter.unusedSectionVars false
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} {Q : QS G}
  {m n : ℕ} {σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)} {W₁ W₂ u₁ u₂ : Q.x.G (m + 1) → ℂ} {ρ : ℂ}

open scoped Classical in
theorem inner₁' {C : ℂ} (C0 : C ≠ 0) (hC : ∀ F : Q.x.G (m + 1) → ℂ, Continuous F → HasCompactSupport F →
      Z Q.D F = C * ∫ g, F g ∂hG Q.x (m + 1))
    {Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ} (hl : IsLocallyConstant fun g : Q.x.G (m + 1) => Φ g.val)
    (hs : HasCompactSupport (cut Φ))
    (hw : ∀ g₁ g₂ : Q.x.G (m + 1), ∫ b, Φ (g₁⁻¹ * uM b * g₂).val * (Q.D.ψ (supA (uM b).val) : ℂ)
        ∂(Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri (m + 1) => Q.D.dx) = ρ⁻¹ * (W₁ g₁ * W₂ g₂))
    (h2 : u₂ ∈ σ₂.Wh Q.D.ψ⁻¹)
    (hsh : ∀ d : Q.x.G (m + 1), LocalCorrespondence.iwasawaIntegral₂ Q.D (fun g => if InCentralPeriodShell (d * g) then conj (u₂ g) * W₂ g else 0) =
      LocalCorrespondence.iwasawaIntegral₂ Q.D (fun g => if InCentralPeriodShell g then conj (u₂ g) * W₂ g else 0)) (h : Q.x.G m) :
    ∫ g, cut Φ g * conj (u₂ (dG h * g)) ∂hG Q.x (m + 1) =
      C⁻¹ * (ρ⁻¹ * LocalCorrespondence.iwasawaIntegral₂ Q.D (fun g => if InCentralPeriodShell g then conj (u₂ g) * W₂ g else 0)) * W₁ (dG h) := by
  have hc : Continuous fun g => cut Φ ((dG h)⁻¹ * g) * conj (u₂ g) :=
    ((cut_lc hl).continuous.comp (continuous_const_mul _)).mul (Complex.continuous_conj.comp (isLocallyConstant_of_mem_whittakerModel h2).continuous)
  have hcs : HasCompactSupport fun g => cut Φ ((dG h)⁻¹ * g) * conj (u₂ g) :=
    (hs.comp_homeomorph (Homeomorph.mulLeft (dG h)⁻¹)).mul_right
  rw [← integral_mul_left_eq_self (μ := hG Q.x (m + 1)) (fun g => cut Φ g * conj (u₂ (dG h * g))) (dG h)⁻¹]
  simp only [mul_inv_cancel_left]
  rw [mul_assoc C⁻¹, eq_inv_mul_iff_mul_eq₀ C0, ← hC _ hc hcs, Z, ← hsh (dG h)⁻¹,
    mul_comm (ρ⁻¹ * _) (W₁ (dG h)), ← mul_assoc, ← unipotentQuotientIntegral_const_mul_eq]
  refine congrArg (LocalCorrespondence.iwasawaIntegral₂ Q.D) (funext fun g => ?_)
  have e : ∀ b, cut Φ ((dG h)⁻¹ * (uM b * g)) * conj (u₂ (uM b * g)) = (if InCentralPeriodShell ((dG h)⁻¹ * g) then conj (u₂ g) else 0) *
      (Φ ((dG h)⁻¹ * uM b * g).val * (Q.D.ψ (supA (uM b).val) : ℂ)) := fun b => by
    have : InCentralPeriodShell ((dG h)⁻¹ * (uM b * g)) ↔ InCentralPeriodShell ((dG h)⁻¹ * g) := by
      simp [InCentralPeriodShell, det_mul, unipotentChart_val₂, det_one_add_strictUpper₂]
    rw [cut, if_congr this rfl rfl, whittaker_unitriangular_mul₂ h2 (uniT_uM b), inv_addChar_apply_eq_conj, map_mul, Complex.conj_conj]
    simp only [← mul_assoc]
    split_ifs <;> ring
  simp only [e, integral_const_mul, hw]
  split_ifs <;> ring

open scoped Classical in
theorem inner₂' {C : ℂ} (C0 : C ≠ 0) (hC : ∀ F : Q.x.G (m + 1) → ℂ, Continuous F → HasCompactSupport F →
      Z Q.D F = C * ∫ g, F g ∂hG Q.x (m + 1))
    {Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ} (hl : IsLocallyConstant fun g : Q.x.G (m + 1) => Φ g.val)
    (hs : HasCompactSupport (cut Φ))
    (hw : ∀ g₁ g₂ : Q.x.G (m + 1), ∫ b, Φ (g₁⁻¹ * (uM b)⁻¹ * g₂).val * conj (Q.D.ψ (supA (uM b).val) : ℂ)
        ∂(Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri (m + 1) => Q.D.dx) = ρ⁻¹ * (W₁ g₁ * W₂ g₂))
    (h1 : u₁ ∈ σ₁.Wh Q.D.ψ)
    (hsh : ∀ d : Q.x.G (m + 1), LocalCorrespondence.iwasawaIntegral₂ Q.D (fun g => if InCentralPeriodShell (g⁻¹ * d) then conj (u₁ g) * W₁ g else 0) =
      LocalCorrespondence.iwasawaIntegral₂ Q.D (fun g => if InCentralPeriodShell g⁻¹ then conj (u₁ g) * W₁ g else 0)) (h : Q.x.G m) :
    ∫ g, cut Φ g⁻¹ * conj (u₁ (dG h * g)) ∂hG Q.x (m + 1) =
      C⁻¹ * (ρ⁻¹ * LocalCorrespondence.iwasawaIntegral₂ Q.D (fun g => if InCentralPeriodShell g⁻¹ then conj (u₁ g) * W₁ g else 0)) * W₂ (dG h) := by
  have hc : Continuous fun g => cut Φ (g⁻¹ * dG h) * conj (u₁ g) :=
    ((cut_lc hl).continuous.comp (continuous_inv.mul continuous_const)).mul
      (Complex.continuous_conj.comp (isLocallyConstant_of_mem_whittakerModel h1).continuous)
  have hcs : HasCompactSupport fun g => cut Φ (g⁻¹ * dG h) * conj (u₁ g) :=
    (hs.comp_homeomorph ((Homeomorph.inv (Q.x.G (m + 1))).trans (Homeomorph.mulRight (dG h)))).mul_right
  rw [← integral_mul_left_eq_self (μ := hG Q.x (m + 1)) (fun g => cut Φ g⁻¹ * conj (u₁ (dG h * g))) (dG h)⁻¹]
  simp only [_root_.mul_inv_rev, inv_inv, mul_inv_cancel_left]
  rw [mul_assoc C⁻¹, eq_inv_mul_iff_mul_eq₀ C0, ← hC _ hc hcs, Z, ← hsh (dG h),
    mul_comm (ρ⁻¹ * _) (W₂ (dG h)), ← mul_assoc, ← unipotentQuotientIntegral_const_mul_eq]
  refine congrArg (LocalCorrespondence.iwasawaIntegral₂ Q.D) (funext fun g => ?_)
  have e : ∀ b, cut Φ ((uM b * g)⁻¹ * dG h) * conj (u₁ (uM b * g)) = (if InCentralPeriodShell (g⁻¹ * dG h) then conj (u₁ g) else 0) *
      (Φ (g⁻¹ * (uM b)⁻¹ * dG h).val * conj (Q.D.ψ (supA (uM b).val) : ℂ)) := fun b => by
    have : InCentralPeriodShell ((uM b * g)⁻¹ * dG h) ↔ InCentralPeriodShell (g⁻¹ * dG h) := by
      simp [InCentralPeriodShell, det_mul, unipotentChart_val₂, det_one_add_strictUpper₂, Matrix.coe_units_inv, det_nonsing_inv]
    rw [cut, if_congr this rfl rfl, whittaker_unitriangular_mul₂ h1 (uniT_uM b), map_mul]
    simp only [_root_.mul_inv_rev]
    split_ifs <;> ring
  simp only [e, integral_const_mul, hw]
  split_ifs <;> ring

end ArtinGaloisProofs.SplitSchurOrthogonality
