import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.CutoffOperators
import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.SeriesProperties
set_option autoImplicit false
open MeasureTheory Complex
noncomputable section
namespace ArtinGaloisProofs.FirstCutoffEquation
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies

variable {B : Base} (W : TowerWithFamilies B) (i : W.Fam)

theorem len_cpow (μ : B.P →₀ ℕ) (hμ : 1 ≤ len μ) (u : ℂ) :
    ((len μ : ℕ) : ℂ) ^ (-u) = exp (-(Real.log (len μ) * u)) := by
  have h0 : ((len μ : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show len μ ≠ 0 by omega)
  rw [cpow_def_of_ne_zero h0, ← Complex.natCast_log]
  ring_nf

theorem act_eq_sum (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) (η : ℝ → ℂ) (Λ : ℝ)
    (hη : ∀ ν, Λ < ν → η ν = 0) (S : Finset (B.P →₀ ℕ)) (hS : ∀ μ, (len μ : ℝ) ≤ Real.exp Λ → μ ∈ S)
    (Φ : MvPowerSeries B.P (W.Pt i → ℂ)) (u : ℂ) (z : W.Pt i) :
    ArtinGalois.A9.act W i η Φ u z = ∑ μ ∈ S, η (Real.log (len μ)) * mono W.φ μ *
      exp (-(Real.log (len μ) * u)) * MvPowerSeries.coeff μ Φ z := by
  obtain ⟨-, -, -, hlen, hsh, -⟩ := hM _ hB
  simp only [ArtinGalois.A9.act]
  rw [finsum_eq_sum_of_support_subset (s := S)]
  · rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, hsh, len_cpow μ (hlen μ 0).2.1]
    ring
  · intro μ hμ
    simp only [Function.mem_support] at hμ
    by_contra hn
    apply hμ
    have h1 : Real.exp Λ < len μ := by
      by_contra h2; exact hn (hS μ (not_lt.mp h2))
    have hpos : (0 : ℝ) < len μ := lt_of_lt_of_le (Real.exp_pos Λ) h1.le
    have h2 : Λ < Real.log (len μ) := by
      rw [Real.lt_log_iff_exp_lt hpos]; exact h1
    rw [hη _ h2]; simp

theorem lin_add {R : Type} [CommRing R] [Algebra ℂ R] (l l' : B.P → R) :
    (lin (l + l') : MvPowerSeries B.P R) = lin l + lin l' := by
  ext μ
  rw [map_add]
  show lin (l + l') μ = lin l μ + lin l' μ
  simp only [lin, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp

theorem lin_zero {R : Type} [CommRing R] [Algebra ℂ R] (l : B.P → R) :
    (lin l : MvPowerSeries B.P R) 0 = 0 := by
  simp [lin]

theorem quad_zero {R : Type} [CommRing R] [Algebra ℂ R] :
    (quad : MvPowerSeries B.P R) 0 = 0 := by
  simp [quad]

theorem coeff0_lin {R : Type} [CommRing R] [Algebra ℂ R] (l : B.P → R) :
    MvPowerSeries.coeff 0 (lin l : MvPowerSeries B.P R) = 0 := by
  show lin l 0 = 0
  simp [lin]

theorem coeff0_quad {R : Type} [CommRing R] [Algebra ℂ R] :
    MvPowerSeries.coeff 0 (quad : MvPowerSeries B.P R) = 0 := by
  show (quad : MvPowerSeries B.P R) 0 = 0
  simp [quad]

theorem V0_mul_Ws_eq_mexp_lin (hX : ArtinGalois.MeanValueSeriesProperties.FormalExponentialProperties) (c : Consts) (e₂ : ℝ) :
    ArtinGalois.LabelledConfigurationBounds.V0 W c i e₂ * ArtinGalois.A9.BiasedQuadraticExpSeries W c i e₂ =
      powerSeriesExp (lin fun p (z : W.Pt i) => W.tracePowerAtPrime i p z.2 / (Real.sqrt (deg p) : ℂ)) := by
  have hm := (hX B.toPlaces (W.Pt i → ℂ)).1
  simp only [ArtinGalois.LabelledConfigurationBounds.V0, ArtinGalois.A9.BiasedQuadraticExpSeries, QuadraticExpSeries]
  rw [← hm]
  · congr 1
    have : (fun p (z : W.Pt i) => W.tracePowerAtPrime i p z.2 / (Real.sqrt (deg p) : ℂ)) =
        (fun p (z : W.Pt i) => W.x i p z.2 - ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p z) +
          (fun p (z : W.Pt i) => mu p / (Real.sqrt (deg p) : ℂ) + ArtinGalois.LabelledConfigurationBounds.β W c i e₂ p z) := by
      funext p z
      simp only [Pi.add_apply, TowerWithFamilies.x]
      ring
    rw [this, lin_add]
    abel
  · show (lin _ : MvPowerSeries B.P (W.Pt i → ℂ)) 0 - (1 / 2 : ℂ) • (quad : MvPowerSeries B.P (W.Pt i → ℂ)) 0 = 0
    rw [lin_zero, quad_zero]; simp
  · show (lin _ : MvPowerSeries B.P (W.Pt i → ℂ)) 0 + (1 / 2 : ℂ) • (quad : MvPowerSeries B.P (W.Pt i → ℂ)) 0 = 0
    rw [lin_zero, quad_zero]; simp

end ArtinGaloisProofs.FirstCutoffEquation
