import Gln.ArtinConjecture.GaloisFields.LFunctions.DiagramShift.ShearBound
set_option autoImplicit false
open MeasureTheory Complex Filter Set
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IdlePieceShift
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

section theta
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (M : Set B.Form) {m r n : ℕ}

def alphaOf (d : Dg m r n) (θ : d.s → ℝ) : Fin m → ℂ := fun a => match d.g a with
  | none => 0 | some l => if h : l ∈ d.s then ((3 * c.y : ℝ) : ℂ) + θ ⟨l, h⟩ * I else 0
def preOf (e₂ : ℝ) (d : Dg m r n) (θ : d.s → ℝ) : ℂ :=
  ∏ l : d.s, ((W.T i ^ e₂ : ℝ) : ℂ) ^ (((3 * c.y : ℝ) : ℂ) + θ l * I) * ArtinGalois.MeanValueIntermediateSteps.kc (((3 * c.y : ℝ) : ℂ) + θ l * I)
def SOf (e₁ : ℝ) (a₀ : B.P → ℂ) (med : Fin n → B.P → ℂ) (lg : Fin r → B.P → ℂ) (d : Dg m r n) (x : Fin m → ℝ)
    (θ : d.s → ℝ) : ℂ :=
  ∑ᶠ (κ : Fin m → Kind B) (_ : (∀ a, IsAdmissibleKind W c i M (κ a)) ∧ ∑ a, kindRank (κ a) ≤ c.R),
    ∫ t in Set.univ.pi fun a => rng W c i (κ a),
      diagramIntegrand W c i e₁ a₀ med lg d (fun a => (κ a, (pt W i M (κ a) (t a)).2 + x a)) (alphaOf c d θ)

lemma termAt_eq (e₁ e₂ : ℝ) (a₀ : B.P → ℂ) (med : Fin n → B.P → ℂ) (lg : Fin r → B.P → ℂ) (d : Dg m r n)
    (x : Fin m → ℝ) :
    ArtinGalois.MeanValueIntermediateSteps.termAt W c i e₁ e₂ M a₀ med lg d (fun _ => 3 * c.y) x =
      ((2 * Real.pi : ℂ) ^ (m + d.s.card))⁻¹ * ∫ θ, preOf W c i e₂ d θ * SOf W c i M e₁ a₀ med lg d x θ := rfl

lemma alphaOf_spec (d : Dg m r n) (hv : d.Valid) (θ : d.s → ℝ) (b : Fin m) :
    (d.g b = none → alphaOf c d θ b = 0) ∧ ∀ l, d.g b = some l → (alphaOf c d θ b).re = 3 * c.y := by
  refine ⟨fun h => by simp [alphaOf, h], fun l h => ?_⟩
  have hl : l ∈ d.s := hv.1 b l h
  simp [alphaOf, h, hl]

end theta
section analytic
lemma diff_le {ι : Type} [MeasurableSpace ι] (μ : Measure ι) (c₀ : ℂ) (pre f₀ f₁ : ι → ℂ) (C D : ℝ)
    (hpre : Integrable pre μ) (h₀ : AEStronglyMeasurable f₀ μ) (h₁ : AEStronglyMeasurable f₁ μ)
    (hb₀ : ∀ θ, ‖f₀ θ‖ ≤ C) (hb₁ : ∀ θ, ‖f₁ θ‖ ≤ C) (hD : ∀ θ, ‖f₀ θ - f₁ θ‖ ≤ D) :
    ‖c₀ * ∫ θ, pre θ * f₀ θ ∂μ - c₀ * ∫ θ, pre θ * f₁ θ ∂μ‖ ≤ ‖c₀‖ * ((∫ θ, ‖pre θ‖ ∂μ) * D) := by
  have i₀ : Integrable (fun θ => pre θ * f₀ θ) μ := hpre.mul_bdd h₀ (Eventually.of_forall hb₀)
  have i₁ : Integrable (fun θ => pre θ * f₁ θ) μ := hpre.mul_bdd h₁ (Eventually.of_forall hb₁)
  rw [← mul_sub, ← integral_sub i₀ i₁, norm_mul]
  gcongr
  calc ‖∫ θ, (pre θ * f₀ θ - pre θ * f₁ θ) ∂μ‖ ≤ ∫ θ, ‖pre θ * f₀ θ - pre θ * f₁ θ‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ θ, ‖pre θ‖ * D ∂μ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun θ => norm_nonneg _)
          (hpre.norm.mul_const D) (Eventually.of_forall fun θ => ?_)
        simp only
        rw [← mul_sub, norm_mul]
        exact mul_le_mul_of_nonneg_left (hD θ) (norm_nonneg _)
    _ = (∫ θ, ‖pre θ‖ ∂μ) * D := integral_mul_const D _

lemma continuous_integrable_kc_vertical_line (hKc : ArtinGalois.MeanValueIntermediateSteps.KernelTransformProperties) (σ : ℝ) (hσ : 0 < σ) :
    Continuous (fun θ : ℝ => ArtinGalois.MeanValueIntermediateSteps.kc ((σ : ℂ) + θ * I)) ∧ Integrable (fun θ : ℝ => ArtinGalois.MeanValueIntermediateSteps.kc ((σ : ℂ) + θ * I)) := by
  have hline : Continuous (fun θ : ℝ => (σ : ℂ) + θ * I) := by fun_prop
  have hne : ∀ θ : ℝ, (σ : ℂ) + θ * I ≠ 0 := fun θ h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hc : Continuous (fun θ : ℝ => ArtinGalois.MeanValueIntermediateSteps.kc ((σ : ℂ) + θ * I)) := by
    unfold ArtinGalois.MeanValueIntermediateSteps.kc
    exact (hKc.2.1.continuous.comp hline).div hline hne
  refine ⟨hc, ?_⟩
  obtain ⟨K, hK⟩ := hKc.2.2.2 2 σ
  have hint : Integrable (fun θ : ℝ => (1 + ‖θ‖) ^ (-(2 : ℝ))) :=
    integrable_one_add_norm (by simp)
  refine (hint.const_mul (|K| / σ)).mono' hc.aestronglyMeasurable (Eventually.of_forall fun θ => ?_)
  have hre : ((σ : ℂ) + θ * I).re = σ := by simp
  have h1 := hK ((σ : ℂ) + θ * I) (by rw [hre, abs_of_pos hσ])
  have hn1 : σ ≤ ‖(σ : ℂ) + θ * I‖ := by
    have := Complex.abs_re_le_norm ((σ : ℂ) + θ * I); rw [hre, abs_of_pos hσ] at this; exact this
  have hn2 : ‖θ‖ ≤ ‖(σ : ℂ) + θ * I‖ := by
    have := Complex.abs_im_le_norm ((σ : ℂ) + θ * I); simpa using this
  have hpos : 0 < ‖(σ : ℂ) + θ * I‖ := lt_of_lt_of_le hσ hn1
  have h2 : (1 + ‖(σ : ℂ) + θ * I‖) ^ (-(2 : ℝ)) ≤ (1 + ‖θ‖) ^ (-(2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  have h3 : 0 ≤ (1 + ‖(σ : ℂ) + θ * I‖) ^ (-(2 : ℝ)) := by positivity
  unfold ArtinGalois.MeanValueIntermediateSteps.kc
  rw [norm_div, norm_neg, div_le_iff₀ hpos]
  calc ‖ArtinGalois.AW.hat (fun ν => ((deriv ArtinGalois.AW.η₀ ν : ℝ) : ℂ)) ((σ : ℂ) + θ * I)‖ ≤ K * (1 + ‖(σ : ℂ) + θ * I‖) ^ (-((2 : ℕ) : ℝ)) := h1
    _ ≤ |K| * (1 + ‖θ‖) ^ (-(2 : ℝ)) := by
        push_cast
        exact mul_le_mul (le_abs_self K) h2 h3 (abs_nonneg K)
    _ = |K| / σ * (1 + ‖θ‖) ^ (-(2 : ℝ)) * σ := by field_simp
    _ ≤ |K| / σ * (1 + ‖θ‖) ^ (-(2 : ℝ)) * ‖(σ : ℂ) + θ * I‖ := by gcongr
end analytic

section pre
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) {m r n : ℕ}

lemma pre_facts (hKc : ArtinGalois.MeanValueIntermediateSteps.KernelTransformProperties) (e₂ : ℝ) (hT : 0 < W.T i) (hy : 0 < c.y) (d : Dg m r n) :
    Integrable (preOf W c i e₂ d) ∧ ∫ θ, ‖preOf W c i e₂ d θ‖ =
      ((W.T i ^ e₂) ^ (3 * c.y) * ∫ θ : ℝ, ‖ArtinGalois.MeanValueIntermediateSteps.kc (((3 * c.y : ℝ) : ℂ) + θ * I)‖) ^ Fintype.card d.s := by
  have hσ : 0 < 3 * c.y := by linarith
  have hq : 0 < W.T i ^ e₂ := Real.rpow_pos_of_pos hT e₂
  obtain ⟨hkc, hki⟩ := continuous_integrable_kc_vertical_line hKc (3 * c.y) hσ
  set g : ℝ → ℂ := fun t => ((W.T i ^ e₂ : ℝ) : ℂ) ^ (((3 * c.y : ℝ) : ℂ) + t * I) *
    ArtinGalois.MeanValueIntermediateSteps.kc (((3 * c.y : ℝ) : ℂ) + t * I) with hg
  have hpow : Continuous (fun t : ℝ => ((W.T i ^ e₂ : ℝ) : ℂ) ^ (((3 * c.y : ℝ) : ℂ) + t * I)) :=
    (by fun_prop : Continuous fun t : ℝ => ((3 * c.y : ℝ) : ℂ) + t * I).const_cpow
      (Or.inl (by exact_mod_cast hq.ne'))
  have hpn : ∀ t : ℝ, ‖((W.T i ^ e₂ : ℝ) : ℂ) ^ (((3 * c.y : ℝ) : ℂ) + t * I)‖ = (W.T i ^ e₂) ^ (3 * c.y) := by
    intro t; rw [norm_cpow_eq_rpow_re_of_pos hq]; simp
  have hgi : Integrable g := hki.bdd_mul hpow.aestronglyMeasurable
    (Eventually.of_forall fun t => (hpn t).le)
  have hpre : preOf W c i e₂ d = fun θ => ∏ l, g (θ l) := rfl
  refine ⟨?_, ?_⟩
  · rw [hpre]; exact Integrable.fintype_prod (f := fun _ => g) (μ := fun _ => volume) fun _ => hgi
  · have e1 : (fun θ : d.s → ℝ => ‖preOf W c i e₂ d θ‖) = fun θ => ∏ l, ‖g (θ l)‖ := by
      funext θ; rw [hpre]; exact norm_prod _ _
    rw [e1, integral_fintype_prod_volume_eq_pow (fun t => ‖g t‖)]
    congr 1
    have e2 : (fun t => ‖g t‖) = fun t : ℝ => (W.T i ^ e₂) ^ (3 * c.y) * ‖ArtinGalois.MeanValueIntermediateSteps.kc (((3 * c.y : ℝ) : ℂ) + t * I)‖ := by
      funext t; rw [hg]; simp only; rw [norm_mul, hpn]
    rw [e2, integral_const_mul]
end pre

end ArtinGaloisProofs.IdlePieceShift
