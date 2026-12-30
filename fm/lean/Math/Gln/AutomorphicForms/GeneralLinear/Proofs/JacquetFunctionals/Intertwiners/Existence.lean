import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Intertwining.AnnulusIntegral

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanIntertwinerExistence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem tateZeta_const_mul_add (hz1 : ArchimedeanWhittakerIntegrals.St_z1) [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (Φ Φ' : 𝓢(𝕜, ℂ)) (a : ℂ) (x : CharacterEntry) (hx : 0 < x.2.re) :
    Z1 μ (fun t => a * Φ t + Φ' t) x = a * Z1 μ Φ x + Z1 μ Φ' x := by
  have i1 := (hz1 𝕜 μ hμ Φ).1 x hx
  have i2 := (hz1 𝕜 μ hμ Φ').1 x hx
  unfold IUc at i1 i2
  unfold Z1 UnitsIntegral
  have e : ∀ t : 𝕜, (if h : t = 0 then (0 : ℂ) else (a * Φ (Units.mk0 t h).val + Φ' (Units.mk0 t h).val) * ArchimedeanWhittaker.ch x (Units.mk0 t h)) / (md t : ℂ) =
      a * ((if h : t = 0 then (0 : ℂ) else Φ (Units.mk0 t h).val * ArchimedeanWhittaker.ch x (Units.mk0 t h)) / (md t : ℂ)) + (if h : t = 0 then (0 : ℂ) else Φ' (Units.mk0 t h).val * ArchimedeanWhittaker.ch x (Units.mk0 t h)) / (md t : ℂ) := by
    intro t
    by_cases h : t = 0
    · simp [h]
    · simp only [dif_neg h]; ring
  simp only [e]
  rw [integral_add (i1.const_mul a) i2, integral_const_mul]

theorem main : St_k1 → St_ext → St_psi → ArchimedeanWhittakerIntegrals.St_f1 → ArchimedeanWhittakerIntegrals.St_z1 → St_ell := by
  intro hk1 hext hpsi hf1 hz1 𝕜 _ _ _ μ n c p q ρ χ hSD hpq hρ
  haveI := hSD.1
  have hne : p ≠ q := fun e => by subst e; omega
  have hbp : ∀ f : GL (Fin n) 𝕜 → ℂ, Sm f → IsSmoothCompactlySupported (rankOneRadialIntegral μ p q ρ f) := fun f hf => ((hpsi 𝕜 μ n c p q ρ hSD.1 hpq hρ).1 f hf).1
  have hint : ∀ f : GL (Fin n) 𝕜 → ℂ, Sm f → ∀ t, Integrable (fun y => f (iv p q t y) * (ρ √(‖t‖ ^ 2 + ‖y‖ ^ 2) : ℂ)) μ := by
    intro f hf t
    have := (GeneralLinearForms.Proofs₂.IntertwiningAnnulusIntegral.annulusCutoff_mul_of_smooth hne (GeneralLinearForms.Proofs₂.IntertwiningAnnulusIntegral.annulusCutoff_radial (𝕜 := 𝕜) ρ hρ.1 hρ.2.1) hf).int μ t
    refine this.congr (Filter.Eventually.of_forall fun y => ?_)
    show (ρ √(‖t‖ ^ 2 + ‖y‖ ^ 2) : ℂ) * f (iv p q t y) = _
    ring
  have hlin : ∀ f f' : GL (Fin n) 𝕜 → ℂ, Sm f → Sm f' → ∀ a : ℂ, rankOneRadialIntegral μ p q ρ (a • f + f') = fun t => a * rankOneRadialIntegral μ p q ρ f t + rankOneRadialIntegral μ p q ρ f' t := by
    intro f f' hf hf' a
    funext t
    unfold rankOneRadialIntegral
    rw [← integral_const_mul, ← integral_add ((hint f hf t).const_mul a) (hint f' hf' t)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  obtain ⟨J, hJ⟩ := hext (GL (Fin n) 𝕜 → ℂ) {f | Sm f} (Ell μ p q ρ χ) (fun f hf f' hf' a => ⟨(hk1 𝕜 n f f' hf hf').2.2.1 a, by
    have hf'' : Sm f := hf
    have hf''' : Sm f' := hf'
    let Ψ : 𝓢(𝕜, ℂ) := (hbp f hf'').2.toSchwartzMap (hbp f hf'').1
    let Ψ' : 𝓢(𝕜, ℂ) := (hbp f' hf''').2.toSchwartzMap (hbp f' hf''').1
    have eΨ : ∀ t, Ψ t = rankOneRadialIntegral μ p q ρ f t := fun t => rfl
    have eΨ' : ∀ t, Ψ' t = rankOneRadialIntegral μ p q ρ f' t := fun t => rfl
    unfold Ell NormalizedTateIntegral
    rw [hlin f f' hf'' hf''' a]
    by_cases hχ : 0 < χ.2.re
    · simp only [if_pos hχ]
      have := tateZeta_const_mul_add hz1 μ hSD.1 Ψ Ψ' a χ hχ
      have e1 : Z1 μ (fun t => a * rankOneRadialIntegral μ p q ρ f t + rankOneRadialIntegral μ p q ρ f' t) χ = a * Z1 μ (rankOneRadialIntegral μ p q ρ f) χ + Z1 μ (rankOneRadialIntegral μ p q ρ f') χ := this
      rw [e1]; ring
    · simp only [if_neg hχ]
      obtain ⟨Θ, hΘ, -⟩ := hf1 𝕜 μ hSD Ψ
      obtain ⟨Θ', hΘ', -⟩ := hf1 𝕜 μ hSD Ψ'
      have hx : 0 < ((-χ.1, 1 - χ.2) : CharacterEntry).2.re := by
        show 0 < (1 - χ.2).re
        simp only [Complex.sub_re, Complex.one_re]; linarith [not_lt.mp hχ]
      have hek : ∀ y : 𝕜, Continuous fun x : 𝕜 => ek (x * y) := fun y => by
        unfold ek
        exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (RCLike.continuous_re.comp (continuous_id.mul continuous_const))))
      have hFi : ∀ (g : GL (Fin n) 𝕜 → ℂ) (hg : Sm g) (y : 𝕜), Integrable (fun x => rankOneRadialIntegral μ p q ρ g x * ek (x * y)) μ := fun g hg y =>
        ((hbp g hg).1.continuous.mul (hek y)).integrable_of_hasCompactSupport (hbp g hg).2.mul_right
      have eF : F1 μ (fun t => a * rankOneRadialIntegral μ p q ρ f t + rankOneRadialIntegral μ p q ρ f' t) = fun y => a * Θ y + Θ' y := by
        funext y
        rw [hΘ, hΘ']
        unfold F1
        rw [← integral_const_mul]
        have i1 : Integrable (fun x => a * (Ψ x * ek (x * y))) μ := (hFi f hf'' y).const_mul a
        have i2 : Integrable (fun x => Ψ' x * ek (x * y)) μ := hFi f' hf''' y
        rw [← integral_add i1 i2]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [eΨ, eΨ']; ring
      have eT : F1 μ (rankOneRadialIntegral μ p q ρ f) = fun y => Θ y := funext fun y => (hΘ y).symm
      have eT' : F1 μ (rankOneRadialIntegral μ p q ρ f') = fun y => Θ' y := funext fun y => (hΘ' y).symm
      rw [eF, eT, eT', tateZeta_const_mul_add hz1 μ hSD.1 Θ Θ' a _ hx]; ring⟩)
  exact ⟨J, fun f hf => hJ f hf⟩

end GeneralLinearForms.Proofs₂.ArchimedeanIntertwinerExistence
