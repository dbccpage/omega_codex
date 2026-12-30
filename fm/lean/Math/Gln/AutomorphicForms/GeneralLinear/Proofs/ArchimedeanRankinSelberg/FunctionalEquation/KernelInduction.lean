import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.FunctionalEquation.ScalarMultiples

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.FunctionalEquationScaling
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

theorem detUnit_mul {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (x y : GL (Fin n) 𝕜) : dt (x * y) = dt x * dt y := by simp [dt]
theorem dinv {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (x : GL (Fin n) 𝕜) : dt x⁻¹ = (dt x)⁻¹ := by simp [dt]
theorem modulus_unit_inv {𝕜 : Type} [RCLike 𝕜] (t : 𝕜ˣ) : md (t⁻¹).val = (md t.val)⁻¹ := by simp [md]

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanWhittakerIntegrals.UnitsConvolutionRules → ArchimedeanWhittakerIntegrals.St_gi → ArchimedeanWhittakerIntegrals.MatrixSchwartzFourierInversion → OpenCellBlockIdentities → GroupIntegralOpenCellFormula → St_sl → WeakEquationOfAtOne → DiagonalBlockModerateGrowth → ArchimedeanRankinSelberg.St_two → WeakEquationParabolicInduction := by
  intro hch hcv hgi hfm hcalg higc hsl htl hlg2 htwo 𝕜 _ _ _ μ hμ i l φ P₁ Q₁ P₂ Q₂ hP₁ hQ₁ hP₂ hQ₂ hLG hinv h1 h2
  have hkL := (hcv 𝕜 μ hμ.1 P₁ P₂ hP₁ hP₂).2.1
  have hkR := (hcv 𝕜 μ hμ.1 Q₁ Q₂ hQ₁ hQ₂).2.1
  refine htl 𝕜 μ hμ.1 (i + l) _ _ φ fun a Ψ => ?_
  set kL := cvU μ P₁ P₂ with hkLd
  set kR := cvU μ Q₁ Q₂ with hkRd
  have dhi : ∀ u : Fin i → Fin l → 𝕜, dt (hi u) = 1 := fun u => ((hcalg 𝕜 i l u 0).2 1 1).2.2.2.2
  have dlo : ∀ v : Fin l → Fin i → 𝕜, dt (lo v) = 1 := fun v => ((hcalg 𝕜 i l 0 v).2 1 1).2.2.2.1
  have dbl : ∀ (m₁ : GL (Fin i) 𝕜) (m₂ : GL (Fin l) 𝕜), dt (bl m₁ m₂) = dt m₁ * dt m₂ := fun m₁ m₂ => ((hcalg 𝕜 i l 0 0).2 m₁ m₂).2.2.1
  let G : GL (Fin (i + l)) 𝕜 → ℂ := fun x => φ x * kL (a * dt x) * ((md (dt x).val ^ ((((i + l : ℕ) : ℝ) - 1) / 2) : ℝ) : ℂ)
  let G' : GL (Fin (i + l)) 𝕜 → ℂ := fun z => φ z * kR (a * dt z) * ((md (dt z).val ^ (-(((i + l : ℕ) : ℝ) + 1) / 2) : ℝ) : ℂ)
  have hGi : ∀ u g, G (hi u * g) = G g := fun u g => by simp only [G, hinv, detUnit_mul, dhi, one_mul]
  have hGi' : ∀ u g, G' (hi u * g) = G' g := fun u g => by simp only [G', hinv, detUnit_mul, dhi, one_mul]
  have eL : (fun x : GL (Fin (i + l)) 𝕜 => Ψ x.val * φ (1 * (MonoidHom.id _) x) * kL (a * dt x) * ((md (dt x).val ^ ((((i + l : ℕ) : ℝ) - 1) / 2) : ℝ) : ℂ)) = fun x => Ψ x.val * G x := by
    funext x; simp only [G, one_mul, MonoidHom.id_apply]; ring
  have hG'y : ∀ y : GL (Fin (i + l)) 𝕜, G' y⁻¹ = φ y⁻¹ * kR (a / dt y) * ((md (dt y).val ^ ((((i + l : ℕ) : ℝ) + 1) / 2) : ℝ) : ℂ) := by
    intro y
    simp only [G', dinv, modulus_unit_inv, div_eq_mul_inv]
    rw [Real.inv_rpow (modulus_unit_pos _).le, ← Real.rpow_neg (modulus_unit_pos _).le]
    congr 3; ring
  have eR : (fun y : GL (Fin (i + l)) 𝕜 => MatrixFourierTransform₂ μ Ψ y.val * φ (1 * (MonoidHom.id _) y⁻¹) * kR (a / dt y) * ((md (dt y).val ^ ((((i + l : ℕ) : ℝ) + 1) / 2) : ℝ) : ℂ)) = fun y => MatrixFourierTransform₂ μ Ψ y.val * G' y⁻¹ := by
    funext y; rw [hG'y]; simp only [one_mul, MonoidHom.id_apply]; ring
  have KDa : ∀ k : 𝕜ˣ → ℂ, IsRapidDecayAtZeroAndInfinity k → IsRapidDecayAtZeroAndInfinity fun t => k (a * t) := fun k hk => ((hch 𝕜).2.2.2.2.2.2.2 k hk).2.2.1 a
  have cL1 : IGc μ fun x : GL (Fin (i + l)) 𝕜 => Ψ x.val * G x := by
    obtain ⟨σ, -, -, -, H⟩ := hgi 𝕜 μ hμ.1 (i + l) _ (MonoidHom.id _) φ hLG ((((i + l : ℕ) : ℝ) - 1) / 2) Ψ 1
    have := (H _ (KDa kL hkL)).1
    rwa [eL] at this
  have cR1 : IGc μ fun y : GL (Fin (i + l)) 𝕜 => MatrixFourierTransform₂ μ Ψ y.val * G' y⁻¹ := by
    obtain ⟨Ψ', hΨ', -⟩ := hfm 𝕜 μ hμ (i + l) Ψ
    obtain ⟨σ, -, -, -, H⟩ := hgi 𝕜 μ hμ.1 (i + l) _ (MonoidHom.id _) φ hLG ((((i + l : ℕ) : ℝ) + 1) / 2) Ψ' 1
    have := (H _ (KDa kR hkR)).2
    rw [← eR]
    convert this using 2 with y
    have hy : Ψ' y.val = MatrixFourierTransform₂ μ Ψ y.val := hΨ' _
    rw [hy, div_eq_mul_inv]
  unfold FEa
  rw [eL, eR, (higc 𝕜 μ hμ.1 i l (fun x => Ψ x) G hGi).1 cL1, (higc 𝕜 μ hμ.1 i l (MatrixFourierTransform₂ μ Ψ) G' hGi').2 cR1]
  congr 1; funext v
  obtain ⟨X, hX1, hX2⟩ := hsl 𝕜 μ hμ i l Ψ v
  have T := htwo 𝕜 μ hμ i l _ P₁ Q₁ P₂ Q₂ (hlg2 𝕜 i l φ (-(l : ℂ) / 2) ((i : ℂ) / 2) (lo v) hLG) hP₁ hQ₁ hP₂ hQ₂
    (fun m₂ a Ψ => functionalEquation_mul_const μ P₁ Q₁ _ _ a Ψ (h1 m₂ (lo v)))
    (fun m₁ a Ψ => by
      have := functionalEquation_mul_const μ P₂ Q₂ _ (mp m₁.val.det (-(l : ℂ) / 2)) a Ψ (h2 m₁ (lo v))
      have e : (fun m₂ : GL (Fin l) 𝕜 => φ (bl m₁ m₂ * lo v) * mp m₁.val.det (-(l : ℂ) / 2) * mp m₂.val.det ((i : ℂ) / 2)) =
          fun m₂ => φ (bl m₁ m₂ * lo v) * mp m₂.val.det ((i : ℂ) / 2) * mp m₁.val.det (-(l : ℂ) / 2) := by funext m₂; ring
      rw [e]; exact this) X a
  have c1 : ((-(l : ℝ) / 2 : ℝ) : ℂ) = -(l : ℂ) / 2 := by push_cast; ring
  have c2 : (((i : ℝ) / 2 : ℝ) : ℂ) = (i : ℂ) / 2 := by push_cast; ring
  have sideL : (fun m₁ : GL (Fin i) 𝕜 => GeneralLinearIntegral μ fun m₂ : GL (Fin l) 𝕜 => (∫ u, Ψ (cL m₁.val u v m₂.val) ∂muM μ i l) * G (bl m₁ m₂ * lo v) * (((md (dt m₁).val)⁻¹ ^ l : ℝ) : ℂ)) =
      fun m₁ => GeneralLinearIntegral μ fun m₂ => X (m₁.val, m₂.val) * (φ (bl m₁ m₂ * lo v) * mp m₁.val.det (-(l : ℂ) / 2) * mp m₂.val.det ((i : ℂ) / 2)) * kL (a * (dt m₁ * dt m₂)) *
        (((md (dt m₁).val ^ (((i : ℝ) - 1) / 2) : ℝ) : ℂ) * ((md (dt m₂).val ^ (((l : ℝ) - 1) / 2) : ℝ) : ℂ)) := by
    funext m₁; congr 1; funext m₂
    have hp := congrArg (fun r : ℝ => (r : ℂ)) (powL (md (dt m₁).val) (md (dt m₂).val) (modulus_unit_pos _) (modulus_unit_pos _) i l)
    simp only [Complex.ofReal_mul] at hp
    rw [(hX1 (m₁.val, m₂.val)).2, ← c1, ← c2, ← detUnit_val_eq_det m₁, ← detUnit_val_eq_det m₂, mpr _ (modulus_unit_pos _), mpr _ (modulus_unit_pos _)]
    simp only [G, detUnit_mul, dbl, dlo, mul_one, Units.val_mul, mdmul]
    linear_combination ((∫ u, Ψ (cL m₁.val u v m₂.val) ∂muM μ i l) * φ (bl m₁ m₂ * lo v) * kL (a * (dt m₁ * dt m₂))) * hp
  have sideR : (fun m₁ : GL (Fin i) 𝕜 => GeneralLinearIntegral μ fun m₂ : GL (Fin l) 𝕜 => (∫ u, MatrixFourierTransform₂ μ Ψ (cR m₁.val u v m₂.val) ∂muM μ i l) * G' (bl m₁⁻¹ m₂⁻¹ * lo v) * (((md (dt m₂).val)⁻¹ ^ i : ℝ) : ℂ)) =
      fun m₁ => GeneralLinearIntegral μ fun m₂ => BlockPairFourierTransform μ X (m₁.val, m₂.val) * (φ (bl m₁⁻¹ m₂⁻¹ * lo v) * mp m₁⁻¹.val.det (-(l : ℂ) / 2) * mp m₂⁻¹.val.det ((i : ℂ) / 2)) * kR (a / (dt m₁ * dt m₂)) *
        (((md (dt m₁).val ^ (((i : ℝ) + 1) / 2) : ℝ) : ℂ) * ((md (dt m₂).val ^ (((l : ℝ) + 1) / 2) : ℝ) : ℂ)) := by
    funext m₁; congr 1; funext m₂
    have hp := congrArg (fun r : ℝ => (r : ℂ)) (powR (md (dt m₁).val) (md (dt m₂).val) (modulus_unit_pos _) (modulus_unit_pos _) i l)
    simp only [Complex.ofReal_mul] at hp
    have hk : a * ((dt m₁)⁻¹ * (dt m₂)⁻¹) = a / (dt m₁ * dt m₂) := by rw [div_eq_mul_inv, mul_inv]
    rw [(hX2 (m₁.val, m₂.val)).2, ← c1, ← c2, ← detUnit_val_eq_det m₁⁻¹, ← detUnit_val_eq_det m₂⁻¹, mpr _ (modulus_unit_pos _), mpr _ (modulus_unit_pos _)]
    simp only [G', detUnit_mul, dbl, dlo, mul_one, dinv, Units.val_mul, mdmul, modulus_unit_inv, hk]
    linear_combination (BlockPairFourierTransform μ X (m₁.val, m₂.val) * φ (bl m₁⁻¹ m₂⁻¹ * lo v) * kR (a / (dt m₁ * dt m₂))) * hp
  rw [sideL, sideR]
  exact T

end GeneralLinearForms.Proofs₂.FunctionalEquationScaling
