import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.TriangularIntegrals.MeasurePushforward

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TriangularChangeOfVariables
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.RowReductionRightSide

variable {𝕜 : Type} [RCLike 𝕜] {r : ℕ}

def zc' {c₂ c₃ : ℕ} (e₂ : c₂ = c₃ + 1) (t : 𝕜) (Y' : Fin r → Fin c₂ → 𝕜) : Fin r → 𝕜 := fun a => t * Y' a ⟨c₃, by omega⟩
def yy' {c₁ c₂ c₃ : ℕ} (e₁ : c₁ = c₃) (e₂ : c₂ = c₃ + 1) (y : Fin c₁ → 𝕜) (Y' : Fin r → Fin c₂ → 𝕜) : Fin (r + 1) → Fin c₃ → 𝕜 := fun a j =>
  if h0 : a.val = 0 then y ⟨j.val, by have := j.isLt; omega⟩
  else Y' ⟨a.val - 1, by have := a.isLt; omega⟩ ⟨j.val, by have := j.isLt; omega⟩ + Y' ⟨a.val - 1, by have := a.isLt; omega⟩ ⟨c₃, by omega⟩ * y ⟨j.val, by have := j.isLt; omega⟩

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem V0 (hsc : St_sc) (hv2 : St_v2) (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (r c : ℕ) (F : Tgt 𝕜 r c → ℂ)
    (hF : Integrable F ((Measure.pi fun _ : Tri (r + 1) => μ).prod (muM μ (r + 1) c))) :
    Integrable (fun q : Src 𝕜 r c => F (PushforwardCoordinateMap q) * (md q.1.1 ^ r : ℝ)) ((μ.prod (Measure.pi fun _ : Fin c => μ)).prod ((Measure.pi fun _ : Tri r => μ).prod (muM μ r (c + 1)))) ∧
    ∫ q : Src 𝕜 r c, F (PushforwardCoordinateMap q) * (md q.1.1 ^ r : ℝ) ∂(μ.prod (Measure.pi fun _ : Fin c => μ)).prod ((Measure.pi fun _ : Tri r => μ).prod (muM μ r (c + 1))) =
      ∫ p, F p ∂(Measure.pi fun _ : Tri (r + 1) => μ).prod (muM μ (r + 1) c) := by
  obtain ⟨mΦ, hmap⟩ := G0 hsc hv2 μ hμ r c
  have cmd : Continuous (md : 𝕜 → ℝ) := by unfold md; exact continuous_norm.pow _
  set ν := (μ.prod (Measure.pi fun _ : Fin c => μ)).prod ((Measure.pi fun _ : Tri r => μ).prod (muM μ r (c + 1))) with hν
  have mρ : Measurable fun q : Src 𝕜 r c => ENNReal.ofReal (md q.1.1 ^ r) :=
    ENNReal.measurable_ofReal.comp ((cmd.measurable.comp (measurable_fst.comp measurable_fst)).pow_const _)
  have lt : ∀ᵐ q ∂ν, ENNReal.ofReal (md q.1.1 ^ r) < ∞ := Eventually.of_forall fun q => ENNReal.ofReal_lt_top
  have aF : AEStronglyMeasurable F (Measure.map PushforwardCoordinateMap (ν.withDensity fun q => ENNReal.ofReal (md q.1.1 ^ r))) := by rw [hmap]; exact hF.aestronglyMeasurable
  have s1 : ∫ p, F p ∂(Measure.pi fun _ : Tri (r + 1) => μ).prod (muM μ (r + 1) c) = ∫ q, F (PushforwardCoordinateMap q) ∂(ν.withDensity fun q => ENNReal.ofReal (md q.1.1 ^ r)) := by
    rw [← hmap, integral_map mΦ.aemeasurable aF]
  have i1 : Integrable (fun q => F (PushforwardCoordinateMap q)) (ν.withDensity fun q => ENNReal.ofReal (md q.1.1 ^ r)) := by
    have : Integrable F (Measure.map PushforwardCoordinateMap (ν.withDensity fun q => ENNReal.ofReal (md q.1.1 ^ r))) := by rw [hmap]; exact hF
    exact (integrable_map_measure aF mΦ.aemeasurable).1 this
  have i2 := (integrable_withDensity_iff_integrable_smul' mρ lt).1 i1
  have s2 := integral_withDensity_eq_integral_toReal_smul mρ lt (fun q => F (PushforwardCoordinateMap q))
  have tr : ∀ q : Src 𝕜 r c, (ENNReal.ofReal (md q.1.1 ^ r)).toReal • F (PushforwardCoordinateMap q) = F (PushforwardCoordinateMap q) * (md q.1.1 ^ r : ℝ) := fun q => by
    have p0 : 0 ≤ md q.1.1 ^ r := by unfold md; positivity
    rw [ENNReal.toReal_ofReal p0, Complex.real_smul, mul_comm]
  simp_rw [tr] at i2 s2
  exact ⟨i2, by rw [s1, s2]⟩

theorem V1 (hsc : St_sc) (hv2 : St_v2) (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (r c₁ c₂ c₃ : ℕ) (e₁ : c₁ = c₃) (e₂ : c₂ = c₃ + 1) (F : Tgt 𝕜 r c₃ → ℂ)
    (hF : Integrable F ((Measure.pi fun _ : Tri (r + 1) => μ).prod (muM μ (r + 1) c₃))) :
    Integrable (fun q : (𝕜 × (Fin c₁ → 𝕜)) × (Tri r → 𝕜) × (Fin r → Fin c₂ → 𝕜) => F (jt q.1.1 (zc' e₂ q.1.1 q.2.2) q.2.1, yy' e₁ e₂ q.1.2 q.2.2) * (md q.1.1 ^ r : ℝ))
      ((μ.prod (Measure.pi fun _ : Fin c₁ => μ)).prod ((Measure.pi fun _ : Tri r => μ).prod (muM μ r c₂))) ∧
    ∫ q : (𝕜 × (Fin c₁ → 𝕜)) × (Tri r → 𝕜) × (Fin r → Fin c₂ → 𝕜), F (jt q.1.1 (zc' e₂ q.1.1 q.2.2) q.2.1, yy' e₁ e₂ q.1.2 q.2.2) * (md q.1.1 ^ r : ℝ)
      ∂(μ.prod (Measure.pi fun _ : Fin c₁ => μ)).prod ((Measure.pi fun _ : Tri r => μ).prod (muM μ r c₂)) = ∫ p, F p ∂(Measure.pi fun _ : Tri (r + 1) => μ).prod (muM μ (r + 1) c₃) := by
  subst e₁ e₂
  have e : ∀ q : Src 𝕜 r c₁, (jt q.1.1 (zc' rfl q.1.1 q.2.2) q.2.1, yy' rfl rfl q.1.2 q.2.2) = PushforwardCoordinateMap q := fun q => by
    unfold PushforwardCoordinateMap
    congr 1
    funext a j
    refine Fin.cases ?_ (fun i => ?_) a
    · simp [yy']
    · simp only [yy', Fin.cons_succ]
      rw [dif_neg (by simp)]
      rfl
  simp_rw [e]
  exact V0 hsc hv2 μ hμ r c₁ F hF

theorem main : St_sc → St_v2 → St_v4 := by
  intro hsc hv2 𝕜 _ _ _ μ hμ n r h F hF
  have e₁ : n - 2 - r = n - (r + 1) - 1 := by omega
  have e₂ : n - r - 1 = n - (r + 1) - 1 + 1 := by omega
  have ez : ∀ (t : 𝕜) (Y' : Fin r → Fin (n - r - 1) → 𝕜), zc h t Y' = zc' e₂ t Y' := fun t Y' => by
    funext a; unfold zc zc'; congr 2
  have ey : ∀ (y : Fin (n - 2 - r) → 𝕜) (Y' : Fin r → Fin (n - r - 1) → 𝕜), yy h y Y' = yy' e₁ e₂ y Y' := fun y Y' => by
    funext a j; unfold yy yy'
    split_ifs with h0
    · rfl
    · congr 3
  simp_rw [ez, ey]
  exact V1 hsc hv2 μ hμ r _ _ _ e₁ e₂ F hF

end GeneralLinearForms.Proofs₂.TriangularChangeOfVariables
