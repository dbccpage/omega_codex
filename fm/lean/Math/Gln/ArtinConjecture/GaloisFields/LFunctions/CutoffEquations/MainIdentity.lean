import Gln.ArtinConjecture.GaloisFields.LFunctions.CutoffEquations.ExponentialSums
import Gln.ArtinConjecture.GaloisFields.LFunctions.CutoffEquations.CutoffOfProduct
import Gln.ArtinConjecture.GaloisFields.LFunctions.CutoffEquations.CompactSupport
import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.Factorization
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex
open scoped Classical ContDiff
noncomputable section
namespace ArtinGaloisProofs.FirstCutoffEquation
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)

theorem exp_neg_add_add_mul (a b d : ℝ) (v : ℂ) : exp (-(((a + b + d : ℝ) : ℂ) * v)) =
    exp (-(a * v)) * exp (-(b * v)) * exp (-(d * v)) := by
  rw [← exp_add, ← exp_add]; congr 1; push_cast; ring


theorem wA (hL : 1 ≤ lX W i) (l : ℝ) (hl : 0 ≤ l) :
    ηP W i (aa B) l * ηP W i (3 * aa B + 3) l = ηP W i (aa B) l := by
  have ha0 : (0 : ℝ) ≤ aa B := Nat.cast_nonneg _
  by_cases h : l < aa B * lX W i + 1
  · rw [ηP_one W i (3 * aa B + 3) l hl (by nlinarith), mul_one]
  · rw [ηP_hi W i _ l (by linarith)]; simp

theorem wB (hL : 4 ≤ lX W i) (ρ l l' : ℝ) (hρ : -(2 * aa B + 5 / 2) * lX W i ≤ ρ) (hl : 0 ≤ l) (hl' : 0 ≤ l') :
    ηP W i (aa B) (ρ + l + l') * ((ηlo W i (l + ρ) + ηhi W i (l + ρ)) * ηP W i (3 * aa B + 3) l') =
      ηP W i (aa B) (l + l' + ρ) := by
  have ha0 : (0 : ℝ) ≤ aa B := Nat.cast_nonneg _
  have haL : 0 ≤ (aa B : ℝ) * lX W i := mul_nonneg ha0 (by linarith)
  rw [show l + l' + ρ = ρ + l + l' by ring]
  by_cases h1 : ρ + l + l' ≤ -1
  · rw [ηP_lo W i _ _ h1]; simp
  by_cases h2 : aa B * lX W i + 1 ≤ ρ + l + l'
  · rw [ηP_hi W i _ _ h2]; simp
  push Not at h1 h2
  rw [ηlo_add_hi W i _ (by nlinarith) (by nlinarith), ηP_one W i _ l' hl' (by nlinarith)]
  ring

theorem main_id (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) (e₂ e₄ : ℝ) (vdm : Bool) {h : ℕ}
    (ψ : Fin h → Option B.Form) (η : Fin h → ℝ → ℂ) (j : ℤ) (z : W.Pt i)
    (hL : 4 ≤ lX W i) (s : Finset ℝ) (R : ℝ → ℂ)
    (hs : ∀ ρ ∈ s, -(2 * aa B + 5 / 2) * lX W i ≤ ρ ∧ ρ ≤ -(aa B + 1 / 2) * lX W i)
    (hQ : ∀ ζ : ℝ → ℂ, ContDiff ℝ ∞ ζ → HasCompactSupport ζ → ∀ u : ℂ, u.re = σ W →
      CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ ζ u z + ζ 0 * ss W.S vdm _ ψ η j =
        ∑ ρ ∈ s, R ρ * exp (-(ρ * u)) * act W i (fun ν => ζ (ν + ρ)) (V0 W c i e₂) u z)
    (u : ℂ) (hu : u.re = σ W) :
    ss W.S vdm _ ψ η j * CutoffExpSeriesValue W c i e₂ (aa B) u z + op (ηP W i (aa B)) (fun v =>
      (CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ (ηlo W i) v z + CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ (ηhi W i) v z) *
        CutoffExpSeriesValue W c i e₂ (3 * aa B + 3) v z) u =
    ∑ ρ ∈ s, R ρ * exp (-(ρ * u)) *
      act W i (fun ν => ηP W i (aa B) (ν + ρ)) (V0 W c i e₂ * BiasedQuadraticExpSeries W c i e₂) u z := by
  set L := lX W i with hLdef
  have ha0 : (0 : ℝ) ≤ aa B := Nat.cast_nonneg _
  have haL : 0 ≤ (aa B : ℝ) * L := mul_nonneg ha0 (by linarith)
  set Λ : ℝ := (4 * aa B + 4) * L with hΛ
  obtain ⟨-, hfin, -, hlen, -, -⟩ := hM _ hB
  set S := (hfin (Real.exp Λ)).2.toFinset with hSdef
  have hS : ∀ μ, μ ∈ S ↔ (len μ : ℝ) ≤ Real.exp Λ := fun μ => by simp [hSdef]
  have hS' : ∀ μ, (len μ : ℝ) ≤ Real.exp Λ → μ ∈ S := fun μ h => (hS μ).2 h
  have hl0 : ∀ μ : B.P →₀ ℕ, 0 ≤ Real.log (len μ) := fun μ =>
    Real.log_nonneg (by exact_mod_cast (hlen μ 0).2.1)
  have hPW : ∀ x : ℝ, x * L + 1 ≤ Λ → ∀ v, CutoffExpSeriesValue W c i e₂ x v z = ∑ μ ∈ S, ηP W i x (Real.log (len μ)) *
      mono W.φ μ * exp (-(Real.log (len μ) * v)) * MvPowerSeries.coeff μ (BiasedQuadraticExpSeries W c i e₂) z :=
    fun x hx v => act_eq_sum W i hM hB _ Λ (fun ν hν => ηP_hi W i x ν (by linarith)) S hS' _ v z
  have hAct : ∀ (ζ : ℝ → ℂ) (ρ : ℝ), (∀ ν, Λ < ν → ζ (ν + ρ) = 0) → ∀ v,
      act W i (fun ν => ζ (ν + ρ)) (V0 W c i e₂) v z = ∑ μ ∈ S, ζ (Real.log (len μ) + ρ) *
        mono W.φ μ * exp (-(Real.log (len μ) * v)) * MvPowerSeries.coeff μ (V0 W c i e₂) z :=
    fun ζ ρ hz v => act_eq_sum W i hM hB _ Λ hz S hS' _ v z
  have hlo_z : ∀ ρ ∈ s, ∀ ν, Λ < ν → ηlo W i (ν + ρ) = 0 := fun ρ hρ ν hν =>
    ηlo_hi W i _ (by have := hs ρ hρ; nlinarith)
  have hhi_z : ∀ ρ ∈ s, ∀ ν, Λ < ν → ηhi W i (ν + ρ) = 0 := fun ρ hρ ν hν =>
    ηhi_hi W i _ (by have := hs ρ hρ; nlinarith)
  have h01 : ηlo W i 0 + ηhi W i 0 = 1 := ηlo_add_hi W i 0 (by nlinarith) (by nlinarith)
  have hQv : ∀ v : ℂ, v.re = σ W →
      CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ (ηlo W i) v z + CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ (ηhi W i) v z =
        -1 * ss W.S vdm _ ψ η j + ∑ ρ ∈ s, R ρ * exp (-(ρ * v)) * ∑ μ ∈ S,
          (ηlo W i (Real.log (len μ) + ρ) + ηhi W i (Real.log (len μ) + ρ)) *
          mono W.φ μ * exp (-(Real.log (len μ) * v)) * MvPowerSeries.coeff μ (V0 W c i e₂) z := by
    intro v hv
    have e1 := hQ _ (ηlo_smooth W i) (ηlo_cpt W i) v hv
    have e2 := hQ _ (ηhi_smooth W i) (ηhi_cpt W i) v hv
    have e1' : CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ (ηlo W i) v z = -(ηlo W i 0 * ss W.S vdm _ ψ η j) +
        ∑ ρ ∈ s, R ρ * exp (-(ρ * v)) * act W i (fun ν => ηlo W i (ν + ρ)) (V0 W c i e₂) v z := by
      rw [← e1]; ring
    have e2' : CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ (ηhi W i) v z = -(ηhi W i 0 * ss W.S vdm _ ψ η j) +
        ∑ ρ ∈ s, R ρ * exp (-(ρ * v)) * act W i (fun ν => ηhi W i (ν + ρ)) (V0 W c i e₂) v z := by
      rw [← e2]; ring
    rw [e1', e2']
    have h3 : -(ηlo W i 0 * ss W.S vdm _ ψ η j) + -(ηhi W i 0 * ss W.S vdm _ ψ η j) = -1 * ss W.S vdm _ ψ η j := by
      rw [← h01]; ring
    rw [add_add_add_comm, h3, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    rw [hAct _ ρ (hlo_z ρ hρ) v, hAct _ ρ (hhi_z ρ hρ) v, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun μ _ => ?_
    ring
  have h3a : ((3 * aa B + 3 : ℝ)) * L + 1 ≤ Λ := by nlinarith
  have haa : ((aa B : ℝ)) * L + 1 ≤ Λ := by nlinarith
  have hF : ∀ v : ℂ, v.re = σ W →
      (CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ (ηlo W i) v z + CenteredKernelCutoff W c i vdm ψ η j e₂ e₄ (ηhi W i) v z) *
        CutoffExpSeriesValue W c i e₂ (3 * aa B + 3) v z =
      ∑ μ' ∈ S, (-1 * ss W.S vdm _ ψ η j * (ηP W i (3 * aa B + 3) (Real.log (len μ')) * mono W.φ μ' *
          MvPowerSeries.coeff μ' (BiasedQuadraticExpSeries W c i e₂) z)) * exp (-(Real.log (len μ') * v)) +
      ∑ k ∈ s ×ˢ (S ×ˢ S), (R k.1 * ((ηlo W i (Real.log (len k.2.1) + k.1) + ηhi W i (Real.log (len k.2.1) + k.1)) *
          mono W.φ k.2.1 * MvPowerSeries.coeff k.2.1 (V0 W c i e₂) z) *
          (ηP W i (3 * aa B + 3) (Real.log (len k.2.2)) * mono W.φ k.2.2 *
            MvPowerSeries.coeff k.2.2 (BiasedQuadraticExpSeries W c i e₂) z)) *
        exp (-(((k.1 + Real.log (len k.2.1) + Real.log (len k.2.2) : ℝ) : ℂ) * v)) := by
    intro v hv
    rw [hQv v hv, hPW _ h3a v, add_mul]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ' _ => ?_
      ring
    · rw [Finset.sum_mul, Finset.sum_product]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.sum_product]
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun μ' _ => ?_
      rw [exp_neg_add_add_mul]
      ring
  rw [op_expSum2 _ (ηP_smooth W i _) (ηP_cpt W i _) (σ W) _ _ _ _ _ _ _ hF u hu]
  have hPWa := hPW _ haa u
  have hfirst : ss W.S vdm _ ψ η j * CutoffExpSeriesValue W c i e₂ (aa B) u z +
      ∑ μ' ∈ S, ηP W i (aa B) (Real.log (len μ')) * (-1 * ss W.S vdm _ ψ η j *
        (ηP W i (3 * aa B + 3) (Real.log (len μ')) * mono W.φ μ' *
          MvPowerSeries.coeff μ' (BiasedQuadraticExpSeries W c i e₂) z)) * exp (-(Real.log (len μ') * u)) = 0 := by
    rw [hPWa, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun μ _ => ?_
    have := wA W i (by linarith) (Real.log (len μ)) (hl0 μ)
    linear_combination (-(ss W.S vdm _ ψ η j * mono W.φ μ * exp (-(Real.log (len μ) * u)) *
      MvPowerSeries.coeff μ (BiasedQuadraticExpSeries W c i e₂) z)) * this
  rw [← add_assoc, hfirst, zero_add, Finset.sum_product]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  rw [act_mul W i hM hB _ Λ (fun ν hν => ηP_hi W i _ _ (by have := hs ρ hρ; nlinarith)) S hS, Finset.sum_product,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ' _ => ?_
  dsimp only
  have := wB W i hL ρ (Real.log (len μ)) (Real.log (len μ')) (hs ρ hρ).1 (hl0 μ) (hl0 μ')
  rw [exp_neg_add_add_mul, ← this]
  ring

end ArtinGaloisProofs.FirstCutoffEquation
