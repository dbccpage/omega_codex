import Gln.ArtinConjecture.GaloisFields.RealGroups.GindikinIntegral.KernelEntries
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.GindikinIntegralSplit
open ArtinGalois.Z

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def GindikinFactorAtEmbedding (x : X.H) (s : ℂ) (a b : X.δ) (σ : X.Φ) (y : Fin N → Fin N → ℝ) : ℂ :=
  (((hm y).det.re / (hm (x σ)).det.re : ℝ) : ℂ) ^ s * cexp (-(hm y * (hm (x σ))⁻¹).trace) *
    (I ^ (N * (N - 1) / 2) * ((hm (x σ)).det ^ N)⁻¹) *
    ((hm y * (hm (x σ))⁻¹).det ^ (-(N : ℤ)) * tE (X.ξ σ) (hm y * (hm (x σ))⁻¹)⁻¹ (a σ) (b σ))

theorem det_re_pos {n : ℕ} {y : Fin n → Fin n → ℝ} (h : (hm y).PosDef) : 0 < (hm y).det.re :=
  (Complex.pos_iff.1 h.det_pos).1

theorem integrand_eq (hD : HermitianTangentDet) (x x' : X.H) (hx : x ∈ X.cone) (hx' : x' ∈ X.cone) (s : ℂ) (a b : X.δ) :
    ((X.detProduct₂ x' / X.detProduct₂ x : ℝ) : ℂ) ^ s * cexp (-∑ σ, (X.u x x' 1 σ).trace) *
      (Matrix.of fun i j : X.ι => X.du x x' 1 (0, X.e i) j.1 j.2.1 j.2.2).det * X.Q x x' 1 a b =
    (∏ σ : X.Φ, GindikinFactorAtEmbedding X x s a b σ (x' σ)) *
      ∏ σ ∈ Finset.univ.filter (fun σ => σ ∉ X.Φ), (1 : Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ) (a σ) (b σ) := by
  rw [det_du_eq_prod_det, Q_entry]
  have h1 : X.detProduct₂ x' / X.detProduct₂ x = ∏ σ : X.Φ, (hm (x' σ)).det.re / (hm (x σ)).det.re := by
    unfold Setup.detProduct₂; rw [Finset.prod_div_distrib]
  have h2 : ((X.detProduct₂ x' / X.detProduct₂ x : ℝ) : ℂ) ^ s =
      ∏ σ : X.Φ, (((hm (x' σ)).det.re / (hm (x σ)).det.re : ℝ) : ℂ) ^ s := by
    rw [h1, cpow_prod]
    intro σ; exact div_nonneg (det_re_pos (hx' σ)).le (det_re_pos (hx σ)).le
  have h3 : cexp (-∑ σ, (X.u x x' 1 σ).trace) = ∏ σ : X.Φ, cexp (-(hm (x' σ) * (hm (x σ))⁻¹).trace) := by
    rw [← Finset.sum_neg_distrib, Complex.exp_sum]; simp only [u_one]
  have h4 : ∏ σ : X.Φ, (Matrix.of fun p q : Fin N × Fin N => (hm (eR p) * (hm (x σ))⁻¹) q.1 q.2).det =
      ∏ σ : X.Φ, (I ^ (N * (N - 1) / 2) * ((hm (x σ)).det ^ N)⁻¹) :=
    Finset.prod_congr rfl fun σ _ => hD N (x σ) (hx σ)
  rw [h2, h3, h4]
  simp only [GindikinFactorAtEmbedding, Finset.prod_mul_distrib]
  ring

theorem gindikinIntegral_of_hermitianTangentDet (hD : HermitianTangentDet) (hS : Sig) : ArtinGalois.Z.SchurLemmaGindikinIntegral := by
  unfold ArtinGalois.Z.SchurLemmaGindikinIntegral
  intro hKZ K _ _ N X
  have key := fun σ : X.Φ => hS N X.pos (X.k σ) (X.anti σ) (X.d σ) (X.ξ σ) (X.hw σ) hKZ
  choose r hr using key
  refine ⟨∑ σ, |r σ|, fun s hs x hx a b => ?_⟩
  have hrs : ∀ σ, r σ < s.re := fun σ => lt_of_le_of_lt ((le_abs_self _).trans
    (Finset.single_le_sum (fun i _ => abs_nonneg (r i)) (Finset.mem_univ σ))) hs
  have hcone : X.cone = Set.univ.pi (fun _ : X.Φ => PosDefHermitianCone N) := by
    ext y; simp [Setup.cone, PosDefHermitianCone]
  have hmeas : MeasurableSet X.cone := hcone ▸ MeasurableSet.univ_pi (fun _ => measurableSet_posDefHermitianCone N)
  rw [setIntegral_congr_fun hmeas (fun x' hx' => integrand_eq X hD x x' hx hx' s a b), integral_mul_const, hcone,
    volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]
  have h5 : ∀ σ : X.Φ, ∫ y, GindikinFactorAtEmbedding X x s a b σ y ∂(volume.restrict (PosDefHermitianCone N)) =
      if a σ = b σ then (2 * Real.pi * I) ^ (N * (N - 1) / 2) * ∏ i, Gamma (s + ((X.k σ i : ℤ) : ℂ)) else 0 :=
    fun σ => hr σ s (hrs σ) (x σ) (hx σ) (a σ) (b σ)
  simp only [h5]
  by_cases hab : a = b
  · subst hab
    simp [Setup.gam]
  · obtain ⟨σ, hσ⟩ := Function.ne_iff.1 hab
    rw [if_neg hab]
    by_cases hm' : σ ∈ X.Φ
    · rw [Finset.prod_eq_zero (Finset.mem_univ (⟨σ, hm'⟩ : X.Φ)) (if_neg hσ), zero_mul]
    · exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ σ, hm'⟩)
        (Matrix.one_apply_ne hσ))

end ArtinGaloisProofs.GindikinIntegralSplit
