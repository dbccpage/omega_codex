import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerAverage.KirillovNonvanishing
import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.MirabolicSubgroup
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Matrix Filter Metric SymplecticTransfer
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.InertMirabolicAverage
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.SplitInversionFormula ArtinGaloisProofs.WhittakerUnipotentIntegral₂ ArtinGaloisProofs.a5x_one ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup
variable {x : LocalCorrespondence.LF} {m : ℕ}

theorem Mb_zero_mem_Pr (h : x.G m) : MirabolicElement₂ h 0 ∈ (MirabolicSet (m + 1) : Set (x.G (m + 1))) := fun i j hi => by
  have e : i = Fin.last m := Fin.ext (by simp; omega)
  subst e
  rw [mir_Mb_apply h 0 j]
  split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1.symm h2 | exact absurd h2.symm h1

theorem psi_one {n : ℕ} {P0 : Subgroup (x.G n)} {ψ0 : x.G n → ℂ}
    (hmul : ∀ p ∈ P0, ∀ q ∈ P0, ψ0 (p * q) = ψ0 p * ψ0 q) (hn : ∀ p ∈ P0, ‖ψ0 p‖ = 1) : ψ0 1 = 1 := by
  have h := hmul 1 P0.one_mem 1 P0.one_mem
  rw [mul_one] at h
  have h0 : ψ0 1 ≠ 0 := fun e => by have := hn 1 P0.one_mem; rw [e, norm_zero] at this; exact zero_ne_one this
  exact (mul_eq_left₀ h0).1 h.symm

theorem psi_inv {n : ℕ} {P0 : Subgroup (x.G n)} {ψ0 : x.G n → ℂ}
    (hmul : ∀ p ∈ P0, ∀ q ∈ P0, ψ0 (p * q) = ψ0 p * ψ0 q) (hn : ∀ p ∈ P0, ‖ψ0 p‖ = 1) (p : x.G n) (hp : p ∈ P0) :
    ψ0 p⁻¹ = (ψ0 p)⁻¹ := by
  have h := hmul p⁻¹ (P0.inv_mem hp) p hp
  rw [inv_mul_cancel, psi_one hmul hn] at h
  exact eq_inv_of_mul_eq_one_left h.symm

theorem mirabolicAverage_mem_whittaker_inv (D : LocalCorrespondence.Ms x) {n : ℕ} {σ : LocalCorrespondence.Irr x n} {W : x.G n → ℂ} (hW : W ∈ σ.Wh D.ψ⁻¹)
    (P0 : Subgroup (x.G n)) (hc : IsCompact (P0 : Set (x.G n))) (ψ0 : x.G n → ℂ) (hψc : Continuous ψ0)
    (hn : ∀ p ∈ P0, ‖ψ0 p‖ = 1) (μ0 : Measure (x.G n)) (hH : IsHaarProbabilityOnSubgroup P0 μ0) :
    characterAverageSubgroup μ0 ψ0 W ∈ σ.Wh D.ψ⁻¹ := by
  have : BorelSpace (x.G n) := ⟨rfl⟩
  obtain ⟨hprob, hnull, -, -⟩ := hH
  have hpos : ∀ z, (0 : ℝ) < max 1 ‖ψ0 z‖ := fun z => lt_of_lt_of_le one_pos (le_max_left _ _)
  set c : x.G n → ℂ := fun z => ψ0 z / ((max 1 ‖ψ0 z‖ : ℝ) : ℂ) with hc_def
  have hcc : Continuous c := hψc.div (Complex.continuous_ofReal.comp (continuous_const.max hψc.norm))
    (fun z => by exact_mod_cast (hpos z).ne')
  have hc1 : ∀ z, ‖c z‖ ≤ 1 := fun z => by
    rw [hc_def, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hpos z)]
    exact (div_le_one (hpos z)).2 (le_max_right _ _)
  have hcP : ∀ z ∈ P0, c z = ψ0 z := fun z hz => by simp [hc_def, hn z hz]
  have hmem := ArtinGaloisProofs.a5_avg.int_mem hW μ0 hc hnull continuous_id hcc hc1
  convert hmem using 1
  funext g
  refine integral_congr_ae ?_
  filter_upwards [mem_ae_iff.2 hnull] with z hz
  rw [hcP z hz]; rfl

theorem mirabolicAverage_whittaker_mul_right (D : LocalCorrespondence.Ms x) {n : ℕ} {σ : LocalCorrespondence.Irr x n} {W : x.G n → ℂ} (hW : W ∈ σ.Wh D.ψ⁻¹)
    (P0 : Subgroup (x.G n)) (ψ0 : x.G n → ℂ) (hψc : Continuous ψ0)
    (hmul : ∀ p ∈ P0, ∀ q ∈ P0, ψ0 (p * q) = ψ0 p * ψ0 q) (hn : ∀ p ∈ P0, ‖ψ0 p‖ = 1)
    (μ0 : Measure (x.G n)) (hH : IsHaarProbabilityOnSubgroup P0 μ0) (g p : x.G n) (hp : p ∈ P0) :
    characterAverageSubgroup μ0 ψ0 W (g * p) = (ψ0 p)⁻¹ * characterAverageSubgroup μ0 ψ0 W g := by
  have : BorelSpace (x.G n) := ⟨rfl⟩
  obtain ⟨hprob, hnull, hinv, -⟩ := hH
  have hWc : Continuous W := Good.cont (good_of_mem hW)
  unfold characterAverageSubgroup
  set F : x.G n → ℂ := fun q' => ψ0 (p⁻¹ * q') * W (g * q') with hF_def
  have hF : Continuous F := (hψc.comp (continuous_const.mul continuous_id)).mul (hWc.comp (continuous_const.mul continuous_id))
  have e1 : ∫ q', F q' ∂μ0 = ∫ q, F (p * q) ∂μ0 := by
    conv_lhs => rw [← hinv p hp]
    exact integral_map (continuous_const.mul continuous_id).measurable.aemeasurable hF.aestronglyMeasurable
  have e2 : ∫ q, F (p * q) ∂μ0 = ∫ q, ψ0 q * W (g * p * q) ∂μ0 := by
    congr 1; funext q; simp only [hF_def, inv_mul_cancel_left, mul_assoc]
  have e3 : ∫ q', F q' ∂μ0 = (ψ0 p)⁻¹ * ∫ q', ψ0 q' * W (g * q') ∂μ0 := by
    rw [← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [mem_ae_iff.2 hnull] with q hq
    simp only [hF_def]; rw [hmul _ (P0.inv_mem hp) _ hq, psi_inv hmul hn p hp]; ring
  rw [← e2, ← e1, e3]

theorem left_eq {n : ℕ} (D : LocalCorrespondence.Ms x) {σ : LocalCorrespondence.Irr x n} {W : x.G n → ℂ} (hW : W ∈ σ.Wh D.ψ⁻¹) :
    ∀ u ∈ (UTs n : Set (x.G n)), ∀ g, W (u * g) = (superdiagonalCharacterValue D.ψ u)⁻¹ * W g := by
  intro u hu g
  rw [Good.left (good_of_mem hW) hu g, AddChar.inv_apply', Circle.coe_inv]
  rfl

end ArtinGaloisProofs.InertMirabolicAverage
