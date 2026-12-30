import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.UnipotentFolding

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.HaarUnipotentUnfolding
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem uni_inv (y : GL (Fin n) 𝕜) (hy : Uni y) : Uni y⁻¹ := by
  have hT : BlockTriangular y.val id := by
    intro a b hab
    have := hy a b (le_of_lt hab)
    rw [this, if_neg (fun e => by subst e; exact lt_irrefl _ hab)]
  have : Invertible y.val := y.invertible
  have hT' : BlockTriangular (y.val)⁻¹ id := blockTriangular_inv_of_blockTriangular hT
  have hv : (y⁻¹).val = (y.val)⁻¹ := Matrix.coe_units_inv y
  intro a b hab
  rw [hv]
  by_cases h : a = b
  · subst h
    rw [if_pos rfl]
    have h1 : (y.val * (y.val)⁻¹) a a = 1 := by
      rw [Matrix.mul_inv_of_invertible]; simp
    rw [Matrix.mul_apply, Finset.sum_eq_single a] at h1
    · rw [hy a a le_rfl, if_pos rfl, one_mul] at h1; exact h1
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with h2 | h2
      · rw [hy a k (le_of_lt h2), if_neg (ne_of_gt h2), zero_mul]
      · rw [hT' h2, mul_zero]
    · simp
  · rw [if_neg h]
    exact hT' (lt_of_le_of_ne hab (Ne.symm h))

instance sc : SecondCountableTopology (GL (Fin n) 𝕜) := by
  have h1 : SecondCountableTopology (Matrix (Fin n) (Fin n) 𝕜) := inferInstanceAs (SecondCountableTopology (Fin n → Fin n → 𝕜))
  have h2 : SecondCountableTopology (Matrix (Fin n) (Fin n) 𝕜)ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.isInducing.secondCountableTopology
  exact Units.isEmbedding_embedProduct.isInducing.secondCountableTopology

instance lcM : LocallyCompactSpace (Matrix (Fin n) (Fin n) 𝕜) := inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → 𝕜))
instance t1M : T1Space (Matrix (Fin n) (Fin n) 𝕜) := inferInstanceAs (T1Space (Fin n → Fin n → 𝕜))

abbrev UnipotentEntryIndex (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem key (hnh : UnipotentCoordinatesHaarInvariant) (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (ν : Measure (GL (Fin n) 𝕜)) (hν : ν.IsHaarMeasure)
    (Θ : GL (Fin n) 𝕜 → ℝ) (hm : Measurable Θ)
    (h1 : ∀ x : GL (Fin n) 𝕜, Integrable (fun u => Θ (nN u * x)) (Measure.pi fun _ : UnipotentEntryIndex n => μ) ∧ ∫ u, Θ (nN u * x) ∂(Measure.pi fun _ : UnipotentEntryIndex n => μ) = 1)
    (h0 : ∀ x, 0 ≤ Θ x)
    (A f : GL (Fin n) 𝕜 → ℂ) (hA : ∀ y x, Uni y → A (y * x) = ek (sup 0 y) * A x) (hF : Integrable (fun x => A x * f x) ν) :
    ∫ x, A x * f x ∂ν = ∫ x, (Θ x : ℂ) * A x * ∫ u, ek (sup 0 (nN u : GL (Fin n) 𝕜)) * f (nN u * x) ∂(Measure.pi fun _ : UnipotentEntryIndex n => μ) ∂ν := by
  obtain ⟨hU, hN, hc, hinv, -⟩ := hnh 𝕜 μ hμ n
  set π : Measure (UnipotentEntryIndex n → 𝕜) := Measure.pi fun _ => μ with hπ
  have mN : Measurable (nN : (UnipotentEntryIndex n → 𝕜) → GL (Fin n) 𝕜) := hc.measurable
  set F : GL (Fin n) 𝕜 → ℂ := fun x => A x * f x with hFd
  let H : (UnipotentEntryIndex n → 𝕜) × GL (Fin n) 𝕜 → ℂ := fun p => F p.2 * (Θ (nN p.1 * p.2) : ℂ)
  have mΘ : Measurable fun p : (UnipotentEntryIndex n → 𝕜) × GL (Fin n) 𝕜 => (Θ (nN p.1 * p.2) : ℂ) :=
    Complex.measurable_ofReal.comp (hm.comp ((mN.comp measurable_fst).mul measurable_snd))
  have aH : AEStronglyMeasurable H (π.prod ν) := hF.aestronglyMeasurable.comp_snd.mul mΘ.aestronglyMeasurable
  have iH : Integrable H (π.prod ν) := by
    rw [integrable_prod_iff' aH]
    constructor
    · exact Eventually.of_forall fun x => ((h1 x).1.ofReal (𝕜 := ℂ)).const_mul (F x)
    · have : (fun x => ∫ u, ‖H (u, x)‖ ∂π) = fun x => ‖F x‖ := by
        funext x
        have e : ∀ u, ‖H (u, x)‖ = ‖F x‖ * Θ (nN u * x) := fun u => by
          simp only [H, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h0 _)]
        simp_rw [e]
        rw [integral_const_mul, (h1 x).2, mul_one]
      rw [this]; exact hF.norm
  have mS : Measurable (Function.uncurry fun (u : UnipotentEntryIndex n → 𝕜) (x : GL (Fin n) 𝕜) => (nN u)⁻¹ * x) :=
    ((mN.comp measurable_fst).inv).mul measurable_snd
  have pS : MeasurePreserving (fun p : (UnipotentEntryIndex n → 𝕜) × GL (Fin n) 𝕜 => (p.1, (nN p.1)⁻¹ * p.2)) (π.prod ν) (π.prod ν) :=
    (MeasurePreserving.id π).skew_product mS (Eventually.of_forall fun u => map_mul_left_eq_self ν _)
  have e1 : ∫ p, H p ∂π.prod ν = ∫ p, H (p.1, (nN p.1)⁻¹ * p.2) ∂π.prod ν := by
    conv_lhs => rw [← pS.map_eq]
    rw [integral_map pS.measurable.aemeasurable (by rw [pS.map_eq]; exact aH)]
  have iK : Integrable (fun p : (UnipotentEntryIndex n → 𝕜) × GL (Fin n) 𝕜 => H (p.1, (nN p.1)⁻¹ * p.2)) (π.prod ν) :=
    (pS.integrable_comp aH).2 iH
  have e2 : ∫ p, H p ∂π.prod ν = ∫ x, F x ∂ν := by
    rw [integral_prod_symm _ iH]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [H]
    have e : ∫ a, ((Θ (nN a * x) : ℝ) : ℂ) ∂π = ((∫ a, Θ (nN a * x) ∂π : ℝ) : ℂ) := integral_ofReal
    rw [integral_const_mul, e, (h1 x).2]; simp
  let ι : (UnipotentEntryIndex n → 𝕜) → (UnipotentEntryIndex n → 𝕜) := fun u => cN (nN u : GL (Fin n) 𝕜)⁻¹
  have hι : ∀ u, (nN (ι u) : GL (Fin n) 𝕜) = (nN u)⁻¹ := fun u => hN _ (uni_inv _ (hU u).1)
  have inv : Function.Involutive ι := fun u => by
    simp only [ι]; rw [hN _ (uni_inv _ (hU u).1), inv_inv, (hU u).2]
  let E : (UnipotentEntryIndex n → 𝕜) ≃ᵐ (UnipotentEntryIndex n → 𝕜) := ⟨inv.toPerm, hinv.measurable, hinv.measurable⟩
  have e3 : ∫ p, H (p.1, (nN p.1)⁻¹ * p.2) ∂π.prod ν = ∫ x, (Θ x : ℂ) * A x * ∫ u, ek (sup 0 (nN u : GL (Fin n) 𝕜)) * f (nN u * x) ∂π ∂ν := by
    rw [integral_prod_symm _ iK]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [H, hFd]
    have : ∀ u : UnipotentEntryIndex n → 𝕜, A ((nN u)⁻¹ * x) * f ((nN u)⁻¹ * x) * (Θ (nN u * ((nN u)⁻¹ * x)) : ℂ) =
        (Θ x : ℂ) * A x * ((fun v => ek (sup 0 (nN v : GL (Fin n) 𝕜)) * f (nN v * x)) (ι u)) := fun u => by
      simp only [hι u]
      rw [hA _ x (uni_inv _ (hU u).1), mul_inv_cancel_left]; ring
    simp_rw [this]
    rw [integral_const_mul]
    congr 1
    exact hinv.integral_comp E.measurableEmbedding (fun v => ek (sup 0 (nN v : GL (Fin n) 𝕜)) * f (nN v * x))
  rw [← e3, ← e1, e2]

theorem main : UnipotentCoordinatesHaarInvariant → St_hg → ArchimedeanWhittakerIntegrals.St_th → St_fold := by
  intro hnh hhg hth 𝕜 _ _ _ μ hμ n A f f' hA hI hI' hP
  obtain ⟨ν, hν, -, -, hG⟩ := hhg 𝕜 μ hμ n
  obtain ⟨Θ, hm, h0, h1⟩ := hth 𝕜 μ hμ n
  rw [(hG _).2, (hG _).2, key hnh μ hμ ν hν Θ hm h1 h0 A f hA ((hG _).1.1 hI), key hnh μ hμ ν hν Θ hm h1 h0 A f' hA ((hG _).1.1 hI')]
  simp_rw [hP]

end GeneralLinearForms.Proofs₂.HaarUnipotentUnfolding
