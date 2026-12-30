import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.RowReduction.RowFubini

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.RowTensorIdentity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] {m : ℕ}

theorem eL (c : Mx (m + 1) 𝕜 → ℂ) (W k : GL (Fin (m + 1)) 𝕜 → ℂ) (x : Mx (m + 1) 𝕜) :
    ex0 (fun x => c x.val * W x * k x * (md (dt x).val ^ ((m : ℝ) / 2) : ℝ)) x / md (of x).det ^ (m + 1) =
      c x * ex0 (fun x => W x * k x * (md (dt x).val ^ ((m : ℝ) / 2 - (m + 1)) : ℝ)) x := by
  have h1 := extendByZero_div_modulus_det_pow₂ (fun x => c x.val * W x * k x) x
  have h2 := extendByZero_mul₃ c (fun x => W x * k x * (md (dt x).val ^ ((m : ℝ) / 2 - (m + 1)) : ℝ)) x
  simp only [← mul_assoc] at h2
  exact h1.trans h2

theorem eR (c : Mx (m + 1) 𝕜 → ℂ) (W k f S : GL (Fin (m + 1)) 𝕜 → ℂ) (hf : ∀ g, f g = c g.val * S g) (x : Mx (m + 1) 𝕜) :
    ex0 (fun x => W x * k x * (md (dt x).val ^ ((m : ℝ) / 2) : ℝ) * f x) x / md (of x).det ^ (m + 1) =
      c x * ex0 (fun x => W x * k x * (md (dt x).val ^ ((m : ℝ) / 2 - (m + 1)) : ℝ) * S x) x := by
  have h1 := extendByZero_div_modulus_det_pow₂ (fun x => c x.val * W x * k x * S x) x
  have h2 := extendByZero_mul₃ c (fun x => W x * k x * (md (dt x).val ^ ((m : ℝ) / 2 - (m + 1)) : ℝ) * S x) x
  have e1 : (fun x => W x * k x * (md (dt x).val ^ ((m : ℝ) / 2) : ℝ) * f x) =
      fun x => c x.val * W x * k x * S x * (md (dt x).val ^ ((m : ℝ) / 2) : ℝ) := by
    funext y; rw [hf]; ring
  have e2 : (fun x => c x.val * (W x * k x * (md (dt x).val ^ ((m : ℝ) / 2 - (m + 1)) : ℝ) * S x)) =
      fun x => c x.val * W x * k x * S x * (md (dt x).val ^ ((m : ℝ) / 2 - (m + 1)) : ℝ) := by
    funext y; ring
  rw [e1]; rw [e2] at h2
  exact h1.trans h2

theorem main : WhittakerTypeRightTranslate → St_gi → St_i2 → St_p1 → ArchimedeanRankinSelberg.SchwartzTensorProduct → SchwartzIntegralsWeakIdentity := by
  intro hwtr hgi hi2 hp1 hsten 𝕜 _ _ _ μ hμ m W kL kR hW hL hR hFE a Φ γ
  haveI := hμ.1
  obtain ⟨Z, hZ⟩ := hsten (Fin (m + 1) → 𝕜) (Fin m → Fin (m + 1) → 𝕜) Φ γ
  let Ψ : 𝓢(Mx (m + 1) 𝕜, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (Fin.consEquivL ℝ (fun _ : Fin (m + 1) => Fin (m + 1) → 𝕜)).symm Z
  have hΨ : ∀ x : Mx (m + 1) 𝕜, Ψ x = Φ (x 0) * γ (fun i => x i.succ) := fun x => hZ _
  have hf : ∀ g : GL (Fin (m + 1)) 𝕜, f2 μ Ψ g = γ (fun i => g.val i.castSucc) * RowFourierIntegral μ Φ g := by
    intro g
    unfold f2 RowFourierIntegral
    rw [← integral_const_mul]
    congr 1; funext c
    rw [hΨ]; simp only [Fin.cons_zero, Fin.cons_succ]; ring
  have key := hp1 𝕜 μ hμ m W kL kR hW hL hR hFE a Ψ
  have hLG := ((hwtr 𝕜 μ hμ.1 (m + 1) 1 W 1).1 hW).2
  obtain ⟨σ, _, _, _, hk⟩ := hgi 𝕜 μ hμ.1 (m + 1) _ (MonoidHom.id _) W hLG ((m : ℝ) / 2) Ψ 1
  have iL := (hk _ (GeneralLinearForms.Proofs₂.ArchimedeanCharacterProperties.decayKernel_comp_mul_left hL a)).1
  have iR := hi2 𝕜 μ hμ m 1 W _ ((m : ℝ) / 2) Ψ hW (GeneralLinearForms.Proofs₂.ArchimedeanCharacterProperties.decayKernel_comp_mul_left hR a)
  simp only [one_mul, MonoidHom.id_apply] at iL
  unfold GeneralLinearIntegral at key
  unfold IGc at iL iR
  have fL := funext (eL (fun y => Ψ y) W (fun x => kL (a * dt x)))
  have fR := funext (eR (fun y => γ fun i => y i.castSucc) W (fun x => kR (a * dt x)) (f2 μ Ψ) (RowFourierIntegral μ Φ) hf)
  rw [fL, fR] at key
  rw [fL] at iL
  rw [fR] at iR
  unfold muM at key iL iR ⊢
  rw [split _ m 0 _ iL, split _ m (Fin.last m) _ iR] at key
  convert key using 3 with x' x'
  · rw [← integral_const_mul]
    congr 1; funext z
    simp only [Fin.insertNth_zero', hΨ, iLa, Fin.cons_zero, Fin.cons_succ]; ring
  · rw [← integral_const_mul]
    congr 1; funext z
    simp only [Fin.insertNth_last', inductiveIdentityIntegrand, Fin.snoc_castSucc]

end GeneralLinearForms.Proofs₂.RowTensorIdentity
