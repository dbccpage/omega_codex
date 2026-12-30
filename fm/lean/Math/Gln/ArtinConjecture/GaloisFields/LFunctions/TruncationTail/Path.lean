import Gln.ArtinConjecture.GaloisFields.LFunctions.TruncationTail.CoefficientBound
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MeanTailBound
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.AsaiFamilyMasses

variable {B : Base} (W : TowerWithFamilies B)

theorem pair_le {m m' : ℕ} (π : Fin m → B.Form) (π' : Fin m' → B.Form) (K ϑ βb βJ : ℝ) (hK : 0 ≤ K)
    (hd : ∀ a p, ‖W.dat (π a) p‖ ≤ K * (nm p : ℝ) ^ (-ϑ)) (hd' : ∀ a p, ‖W.dat (π' a) p‖ ≤ K * (nm p : ℝ) ^ (-ϑ))
    (hd'' : ∀ a p, ‖W.dat (B.star (π' a)) p‖ ≤ K * (nm p : ℝ) ^ (-ϑ))
    (hexp : -2 * ϑ - βb + βJ ≤ -1 - ϑ / 2)
    (v : Fin m → ℂ) (hv : ∀ a, βb ≤ (v a).re) (s : Fin m' → ℂ) (hs : ∀ a, |(s a).re| ≤ βJ)
    (p : B.P) (hp : 1 ≤ (nm p : ℝ)) (hbar : nm (bar p) = nm p) :
    ‖bdW W π v p‖ * ‖JdW W π' s (bar p)‖ ≤ (m * K) * (2 * m' * K) * (nm p : ℝ) ^ (-1 - ϑ / 2) := by
  have h1 := bdW_le W π v K ϑ βb hK hd hv p hp
  have hp' : 1 ≤ (nm (bar p) : ℝ) := by rw [hbar]; exact hp
  have h2 := norm_shiftDifference_le W π' s K ϑ βJ hK hd' hd'' hs (bar p) hp'
  rw [hbar] at h2
  have hn0 : (0 : ℝ) < nm p := by linarith
  have e : (nm p : ℝ) ^ (-ϑ - βb) * (nm p : ℝ) ^ (-ϑ + βJ) = (nm p : ℝ) ^ (-2 * ϑ - βb + βJ) := by
    rw [← Real.rpow_add hn0]; ring_nf
  have h3 : (nm p : ℝ) ^ (-2 * ϑ - βb + βJ) ≤ (nm p : ℝ) ^ (-1 - ϑ / 2) :=
    Real.rpow_le_rpow_of_exponent_le hp hexp
  calc ‖bdW W π v p‖ * ‖JdW W π' s (bar p)‖ ≤ (m * K * (nm p : ℝ) ^ (-ϑ - βb)) * (2 * m' * K * (nm p : ℝ) ^ (-ϑ + βJ)) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = (m * K) * (2 * m' * K) * ((nm p : ℝ) ^ (-ϑ - βb) * (nm p : ℝ) ^ (-ϑ + βJ)) := by ring
    _ ≤ (m * K) * (2 * m' * K) * (nm p : ℝ) ^ (-1 - ϑ / 2) := by rw [e]; gcongr

def sP {m' : ℕ} (σ : ℝ) (s : Fin m' → ℂ) (ζ : ℂ) : Fin m' → ℂ := fun j => s j - (1 - ζ) * σ

theorem re_sP {m' : ℕ} (σ : ℝ) (s : Fin m' → ℂ) (ζ : ℂ) (j : Fin m') :
    (sP σ s ζ j).re = (s j).re - (1 - ζ.re) * σ := by simp [sP]

theorem sP_one_eq_self {m' : ℕ} (σ : ℝ) (s : Fin m' → ℂ) : sP σ s 1 = s := by funext j; simp [sP]

theorem differentiable_sP_apply {m' : ℕ} (σ : ℝ) (s : Fin m' → ℂ) (j : Fin m') : Differentiable ℂ (fun ζ => sP σ s ζ j) := by
  unfold sP; fun_prop

theorem differentiable_sP {m' : ℕ} (σ : ℝ) (s : Fin m' → ℂ) : Differentiable ℂ (sP σ s) := by
  rw [differentiable_pi]; exact differentiable_sP_apply σ s

def pathIntegrandPoint {m m' : ℕ} (σ : ℝ) (s : Fin m' → ℂ) (v : Fin m → ℂ) (ζ : ℂ) : (Fin m' → ℂ) × (Fin (m' + m) → ℂ) :=
  (sP σ s ζ, Fin.append (-sP σ s ζ) v)

theorem differentiable_zP {m m' : ℕ} (σ : ℝ) (s : Fin m' → ℂ) (v : Fin m → ℂ) : Differentiable ℂ (pathIntegrandPoint σ s v) := by
  unfold pathIntegrandPoint
  refine Differentiable.prodMk (differentiable_sP σ s) ?_
  rw [differentiable_pi]
  intro j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [Fin.append_left, Pi.neg_apply]; exact (differentiable_sP_apply σ s j).neg
  · simp only [Fin.append_right]; exact differentiable_const _

theorem differentiable_zP_add {m m' : ℕ} (σ : ℝ) (s : Fin m' → ℂ) (ζ : ℂ) (v : Fin m → ℂ) :
    Differentiable ℂ (fun w : ℂ => pathIntegrandPoint σ s (fun a => v a + w) ζ) := by
  unfold pathIntegrandPoint
  refine Differentiable.prodMk (differentiable_const _) ?_
  rw [differentiable_pi]
  intro j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [Fin.append_left]; exact differentiable_const _
  · simp only [Fin.append_right]; fun_prop

theorem reg_zP {m m' : ℕ} (ϑ σ θ : ℝ) (hϑ : 0 < ϑ) (hθ : θ < ϑ / 8) (s : Fin m' → ℂ) (hs : ∀ j, |(s j).re - σ| ≤ θ)
    (v : Fin m → ℂ) (hv : ∀ a, 0 < (v a).re) (ζ : ℂ) (hρ : 0 ≤ ζ.re * σ) :
    Reg ϑ (ζ.re * σ) (pathIntegrandPoint σ s v ζ) := by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · simp only [pathIntegrandPoint]; rw [re_sP]
    have e : (s j).re - (1 - ζ.re) * σ - ζ.re * σ = (s j).re - σ := by ring
    rw [e]; exact lt_of_le_of_lt (hs j) hθ
  · simp only [pathIntegrandPoint]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.append_left, Pi.neg_apply, neg_re]; rw [re_sP]
      have := abs_le.1 (hs j)
      have e : -((s j).re - (1 - ζ.re) * σ) = -(s j).re + σ - ζ.re * σ := by ring
      rw [e]; linarith
    · simp only [Fin.append_right]
      have := hv j
      linarith

end ArtinGaloisProofs.MeanTailBound
