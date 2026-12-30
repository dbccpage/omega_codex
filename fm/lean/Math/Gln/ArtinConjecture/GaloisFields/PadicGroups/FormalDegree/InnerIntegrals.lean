import Gln.ArtinConjecture.GaloisFields.PadicGroups.FormalDegree.KirillovVectors
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.DeepPlaceOrthogonality
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.G1 WhittakerFunctionals LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.SupercuspidalFixedPlace
set_option linter.unusedSectionVars false
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} {Q : QS G}
  {m : ℕ} {σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)} {W₁ W₂ u₁ u₂ : Q.x.G (m + 1) → ℂ} {ρ : ℂ} {C : ℂ}
  {Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ}

theorem whittaker_mul_scalar_eq_centralChar {x : LocalCorrespondence.LF} {n : ℕ} {σ : LocalCorrespondence.Irr x n} {ω : x.Kˣ →* ℂˣ} (hω : σ.IsCentralCharacter ω) {ψ : AddChar x.K Circle}
    {W : x.G n → ℂ} (h : W ∈ σ.Wh ψ) (g : x.G n) (z : x.Kˣ) : W (g * RamanujanSelberg.blockScalarDiagonal n z) = (ω z : ℂ) * W g := by
  obtain ⟨Λ, a, -, rfl⟩ := h
  have h1 : σ.π (RamanujanSelberg.blockScalarDiagonal n z) a = (ω z : ℂ) • a := hω z a
  simp only [map_mul, Module.End.mul_apply, h1, map_smul, smul_eq_mul]

theorem at₁ (C0 : C ≠ 0) (hC : ∀ F : Q.x.G (m + 1) → ℂ, Continuous F → HasCompactSupport F →
      Z Q.D F = C * ∫ g, F g ∂hG Q.x (m + 1))
    (hl : IsLocallyConstant fun g : Q.x.G (m + 1) => Φ g.val) (hs : HasCompactSupport (cut Φ))
    (hw : ∀ g₁ g₂ : Q.x.G (m + 1), ∫ b, Φ (g₁⁻¹ * uM b * g₂).val * (Q.D.ψ (supA (uM b).val) : ℂ)
        ∂(Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri (m + 1) => Q.D.dx) = ρ⁻¹ * (W₁ g₁ * W₂ g₂))
    (h2 : u₂ ∈ σ₂.Wh Q.D.ψ⁻¹) :
    ∃ a : ℂ, ∀ d : Q.x.G (m + 1), (W₁ d ≠ 0 → ‖d.val.det‖ = 1) →
      ∫ g, cut Φ g * conj (u₂ (d * g)) ∂hG Q.x (m + 1) = a * W₁ d := by
  classical
  refine ⟨C⁻¹ * LocalCorrespondence.iwasawaIntegral₂ Q.D fun g => if InCentralPeriodShell g then conj (u₂ g) * (ρ⁻¹ * W₂ g) else 0, fun d hd => ?_⟩
  have hc : Continuous fun g => cut Φ (d⁻¹ * g) * conj (u₂ g) :=
    ((cut_lc hl).continuous.comp (continuous_const_mul _)).mul (Complex.continuous_conj.comp (isLocallyConstant_of_mem_whittakerModel h2).continuous)
  have hcs : HasCompactSupport fun g => cut Φ (d⁻¹ * g) * conj (u₂ g) :=
    (hs.comp_homeomorph (Homeomorph.mulLeft d⁻¹)).mul_right
  rw [← integral_mul_left_eq_self (μ := hG Q.x (m + 1)) (fun g => cut Φ g * conj (u₂ (d * g))) d⁻¹]
  simp only [mul_inv_cancel_left]
  rw [mul_assoc C⁻¹, eq_inv_mul_iff_mul_eq₀ C0, ← hC _ hc hcs, Z, mul_comm _ (W₁ d), ← unipotentQuotientIntegral_const_mul_eq]
  refine congrArg (LocalCorrespondence.iwasawaIntegral₂ Q.D) (funext fun g => ?_)
  have e : ∀ b, cut Φ (d⁻¹ * (uM b * g)) * conj (u₂ (uM b * g)) = (if InCentralPeriodShell (d⁻¹ * g) then conj (u₂ g) else 0) *
      (Φ (d⁻¹ * uM b * g).val * (Q.D.ψ (supA (uM b).val) : ℂ)) := fun b => by
    have : InCentralPeriodShell (d⁻¹ * (uM b * g)) ↔ InCentralPeriodShell (d⁻¹ * g) := by
      simp [InCentralPeriodShell, det_mul, unipotentChart_val₂, det_one_add_strictUpper₂]
    rw [cut, if_congr this rfl rfl, whittaker_unitriangular_mul₂ h2 (uniT_uM b), inv_addChar_apply_eq_conj, map_mul, Complex.conj_conj]
    simp only [← mul_assoc]
    split_ifs <;> ring
  simp only [e, integral_const_mul, hw]
  by_cases hh : W₁ d = 0
  · simp [hh]
  · simp only [(sd_mul (d := d⁻¹) (g := g) (by
      rw [Matrix.coe_units_inv, det_nonsing_inv, Ring.inverse_eq_inv', norm_inv, hd hh, inv_one])).1]
    split_ifs <;> ring

theorem at₂ (C0 : C ≠ 0) (hC : ∀ F : Q.x.G (m + 1) → ℂ, Continuous F → HasCompactSupport F →
      Z Q.D F = C * ∫ g, F g ∂hG Q.x (m + 1))
    (hl : IsLocallyConstant fun g : Q.x.G (m + 1) => Φ g.val) (hs : HasCompactSupport (cut Φ))
    (hw : ∀ g₁ g₂ : Q.x.G (m + 1), ∫ b, Φ (g₁⁻¹ * (uM b)⁻¹ * g₂).val * conj (Q.D.ψ (supA (uM b).val) : ℂ)
        ∂(Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri (m + 1) => Q.D.dx) = ρ⁻¹ * (W₁ g₁ * W₂ g₂))
    (h1 : u₁ ∈ σ₁.Wh Q.D.ψ) :
    ∃ a : ℂ, ∀ d : Q.x.G (m + 1), (W₂ d ≠ 0 → ‖d.val.det‖ = 1) →
      ∫ g, cut Φ g⁻¹ * conj (u₁ (d * g)) ∂hG Q.x (m + 1) = a * W₂ d := by
  classical
  refine ⟨C⁻¹ * LocalCorrespondence.iwasawaIntegral₂ Q.D fun g => if InCentralPeriodShell g⁻¹ then conj (u₁ g) * (ρ⁻¹ * W₁ g) else 0, fun d hd => ?_⟩
  have hc : Continuous fun g => cut Φ (g⁻¹ * d) * conj (u₁ g) :=
    ((cut_lc hl).continuous.comp (continuous_inv.mul continuous_const)).mul
      (Complex.continuous_conj.comp (isLocallyConstant_of_mem_whittakerModel h1).continuous)
  have hcs : HasCompactSupport fun g => cut Φ (g⁻¹ * d) * conj (u₁ g) :=
    (hs.comp_homeomorph ((Homeomorph.inv (Q.x.G (m + 1))).trans (Homeomorph.mulRight d))).mul_right
  rw [← integral_mul_left_eq_self (μ := hG Q.x (m + 1)) (fun g => cut Φ g⁻¹ * conj (u₁ (d * g))) d⁻¹]
  simp only [_root_.mul_inv_rev, inv_inv, mul_inv_cancel_left]
  rw [mul_assoc C⁻¹, eq_inv_mul_iff_mul_eq₀ C0, ← hC _ hc hcs, Z, mul_comm _ (W₂ d), ← unipotentQuotientIntegral_const_mul_eq]
  refine congrArg (LocalCorrespondence.iwasawaIntegral₂ Q.D) (funext fun g => ?_)
  have e : ∀ b, cut Φ ((uM b * g)⁻¹ * d) * conj (u₁ (uM b * g)) = (if InCentralPeriodShell (g⁻¹ * d) then conj (u₁ g) else 0) *
      (Φ (g⁻¹ * (uM b)⁻¹ * d).val * conj (Q.D.ψ (supA (uM b).val) : ℂ)) := fun b => by
    have : InCentralPeriodShell ((uM b * g)⁻¹ * d) ↔ InCentralPeriodShell (g⁻¹ * d) := by
      simp [InCentralPeriodShell, det_mul, unipotentChart_val₂, det_one_add_strictUpper₂, Matrix.coe_units_inv, det_nonsing_inv]
    rw [cut, if_congr this rfl rfl, whittaker_unitriangular_mul₂ h1 (uniT_uM b), map_mul]
    simp only [_root_.mul_inv_rev]
    split_ifs <;> ring
  simp only [e, integral_const_mul, hw]
  by_cases hh : W₂ d = 0
  · simp [hh]
  · simp only [(sd_mul (d := d) (g := g⁻¹) (hd hh)).2]
    split_ifs <;> ring

theorem move {σ τ : LocalCorrespondence.Irr Q.x (m + 1)} {ω ω' : Q.x.Kˣ →* ℂˣ} (hω : σ.IsCentralCharacter ω) (hω' : τ.IsCentralCharacter ω')
    (hp : ∀ z, (ω z : ℂ) * (ω' z : ℂ) = 1) {ψ ψ' : AddChar Q.x.K Circle} {W u : Q.x.G (m + 1) → ℂ}
    (hW : W ∈ σ.Wh ψ) (hu : u ∈ τ.Wh ψ') (D : LocalCorrespondence.Ms Q.x) {H : Q.x.G (m + 1) → ℂ} {a : ℂ}
    (hd : ∀ g, W g ≠ 0 → ∃ j : ℤ, ‖g.val.det‖ = (Q.x.q : ℝ) ^ (((m + 1 : ℕ) : ℤ) * j))
    (ha : ∀ d : Q.x.G (m + 1), (W d ≠ 0 → ‖d.val.det‖ = 1) →
      ∫ g, H g * conj (u (d * g)) ∂hG Q.x (m + 1) = a * W d) (e : Q.x.G (m + 1)) :
    ∫ g, H g * conj (u (e * g)) ∂hG Q.x (m + 1) = a * WeightedFunction D ω' W e := by
  set z := normalisingUniformiserPower D (m + 1) ‖e.val.det‖ with hz
  set d := e * RamanujanSelberg.blockScalarDiagonal (m + 1) z⁻¹ with hd'
  have hed : e = d * RamanujanSelberg.blockScalarDiagonal (m + 1) z := by
    rw [hd', mul_assoc, ← ArtinGaloisProofs.a5_e1b.scalarMatrix_map_mul, inv_mul_cancel, ArtinGaloisProofs.a5_e1b.scalarMatrix_map_one, mul_one]
  have hWd : W d = (ω z⁻¹ : ℂ) * W e := whittaker_mul_scalar_eq_centralChar hω hW e z⁻¹
  have h1 : ∫ g, H g * conj (u (e * g)) ∂hG Q.x (m + 1) =
      conj (ω' z : ℂ) * ∫ g, H g * conj (u (d * g)) ∂hG Q.x (m + 1) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun g => ?_)
    beta_reduce
    rw [hed, mul_assoc, ArtinGaloisProofs.a5_e1b.scalarMatrix_mul_eq_mul, ← mul_assoc, whittaker_mul_scalar_eq_centralChar hω' hu, map_mul]
    ring
  rw [h1, ha d fun h0 => ?_, hWd, WeightedFunction, wt, ← hz, ← Complex.mul_conj, map_inv, Units.val_inv_eq_inv_val,
    inv_eq_of_mul_eq_one_right (hp z)]
  · ring
  · have hn := norm_zz_pow_eq D (m + 1) (hd e (right_ne_zero_of_mul (hWd ▸ h0)))
    rw [← hz] at hn
    have hz0 : ‖(z : Q.x.K)‖ ^ (m + 1) ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 z.ne_zero)
    rw [hd', Units.val_mul, det_mul, norm_mul, ArtinGaloisProofs.a5_e1b.scalarMatrix_val_eq_smul, det_smul, det_one, mul_one,
      Fintype.card_fin, norm_pow, Units.val_inv_eq_inv_val, norm_inv, inv_pow, ← hn, mul_inv_cancel₀ hz0]

end ArtinGaloisProofs.DeepPlaceOrthogonality
