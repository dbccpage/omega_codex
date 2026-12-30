import Gln.ArtinConjecture.GaloisFields.Parts.Part10
import Gln.ArtinConjecture.GaloisFields.LFunctions.MeanValues.BasicEstimates
set_option autoImplicit false
open MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.TraceWeightEstimate
open ArtinGalois.AW ArtinGalois.AW.Places

theorem x_mem {B : Base} (W : TowerWithFamilies B) (i : W.Fam) (p : B.P) (hp : pl p ∉ W.S) :
    (fun g => W.x i p g) ∈ W.LenK i (nm p) := by
  refine Submodule.subset_span ⟨Finsupp.single p 1, fun q hq => ?_, ?_, ?_⟩
  · rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hq
    rw [hq]; exact hp
  · unfold len; rw [Finsupp.prod_single_index (by simp), pow_one]
  · funext g
    unfold mono; rw [Finsupp.prod_single_index (by simp), pow_one]

theorem one_mem {B : Base} (W : TowerWithFamilies B) (i : W.Fam) : (fun _ => (1 : ℂ)) ∈ W.LenK i 1 := by
  refine Submodule.subset_span ⟨0, fun q hq => by simp at hq, ?_, ?_⟩
  · unfold len; simp
  · funext g; unfold mono; simp

theorem sum_mem_len {B : Base} {c : Consts} {W : TowerWithFamilies B} (hW : W.Ax c) (i : W.Fam) (F : Finset B.P) (a : B.P → ℂ)
    (L : ℝ) (hF : ∀ p ∈ F, pl p ∉ W.S ∧ (nm p : ℝ) ≤ L) :
    (fun g => ∑ p ∈ F, a p * W.x i p g) ∈ W.LenK i L := by
  have hmono := (((ArtinGalois.MeanValueTheory.basicEstimates_holds).1.2.2.1 B c W hW.pl hW.a3).2 i).1
  have : (fun g => ∑ p ∈ F, a p * W.x i p g) = ∑ p ∈ F, a p • (fun g => W.x i p g) := by
    funext g; simp [Finset.sum_apply]
  rw [this]
  exact Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _ (hmono (hF p hp).2 (x_mem W i p (hF p hp).1))


theorem mul_star_eq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [show star z = conj z from rfl, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem block_bound {B : Base} {c : Consts} {W : TowerWithFamilies B} (hW : W.Ax c) (i : W.Fam) (KE K3 θ₁ ε : ℝ)
    (hKE : 0 ≤ KE) (hK3 : 0 ≤ K3) (K0 : ℝ) (hK0 : 0 ≤ K0)
    (hEK : ∀ l : ℝ, 1 ≤ l → l ≤ W.X i ^ c.A → ∀ f ∈ W.LenK i l,
      ‖W.E i (fun z => f z.2) - ∫ g, f g ∂W.μK‖ ≤ KE * l ^ θ₁ * W.integralLpNorm 2 f)
    (hl31 : ∀ l : ℝ, 1 ≤ l → ∀ f ∈ W.LenK i l, W.integralLpNorm 2 f ≤ K3 * l ^ ε * W.integralLpNorm 1 f)
    (F : Finset B.P) (a : B.P → ℂ) (L : ℝ) (hL : 1 ≤ L) (hLX : L * L ≤ W.X i ^ c.A)
    (hF : ∀ p ∈ F, pl p ∉ W.S ∧ (nm p : ℝ) ≤ L)
    (horth : ∫ g, ‖∑ p ∈ F, a p * W.x i p g‖ ^ 2 ∂W.μK ≤ K0 * ∑ p ∈ F, ‖a p‖ ^ 2) :
    ∑ τ, W.mass i τ * ‖∑ p ∈ F, a p * W.x i p (W.ev i τ).2‖ ^ 2 ≤
      (1 + KE * K3 * (L * L) ^ (θ₁ + ε)) * (K0 * ∑ p ∈ F, ‖a p‖ ^ 2) := by
  have hP := (ArtinGalois.MeanValueTheory.basicEstimates_holds).1.2.2.1 B c W hW.pl hW.a3
  set G : W.K → ℂ := fun g => ∑ p ∈ F, a p * W.x i p g with hGdef
  have hG : G ∈ W.LenK i L := sum_mem_len hW i F a L hF
  have hsG : star G ∈ W.LenK i L := ((hP.2 i).2.2.2.1 L G hG).2.2.1
  have hf : G * star G ∈ W.LenK i (L * L) := ((hP.2 i).2.2.2.1 L G hG).2.2.2.2 L (star G) hsG
  have hfv : ∀ g, (G * star G) g = ((‖G g‖ ^ 2 : ℝ) : ℂ) := fun g => by
    rw [Pi.mul_apply, Pi.star_apply, mul_star_eq]
  have hLL : 1 ≤ L * L := by nlinarith
  have h1 := hEK (L * L) hLL hLX _ hf
  have h2 := hl31 (L * L) hLL _ hf
  have hn1 : W.integralLpNorm 1 (G * star G) = ∫ g, ‖G g‖ ^ 2 ∂W.μK := by
    unfold TowerWithFamilies.integralLpNorm
    simp only [hfv, Complex.norm_real, Real.norm_eq_abs, Real.rpow_one, div_one]
    congr 1; funext g; rw [abs_of_nonneg (by positivity)]
  have hE : W.E i (fun z => (G * star G) z.2) = ((∑ τ, W.mass i τ * ‖G (W.ev i τ).2‖ ^ 2 : ℝ) : ℂ) := by
    unfold TowerWithFamilies.E
    push_cast
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [hfv]; push_cast; ring
  have hI : ∫ g, (G * star G) g ∂W.μK = ((∫ g, ‖G g‖ ^ 2 ∂W.μK : ℝ) : ℂ) := by
    simp only [hfv]; exact integral_ofReal
  rw [hE, hI, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
  have h3 := (le_abs_self _).trans h1
  have hI0 : 0 ≤ ∫ g, ‖G g‖ ^ 2 ∂W.μK := integral_nonneg fun g => by positivity
  have hpow : 0 ≤ (L * L) ^ θ₁ := Real.rpow_nonneg (by linarith) _
  have hpow' : 0 ≤ (L * L) ^ ε := Real.rpow_nonneg (by linarith) _
  have hmul : (L * L) ^ (θ₁ + ε) = (L * L) ^ θ₁ * (L * L) ^ ε := Real.rpow_add (by linarith) _ _
  have key : ∑ τ, W.mass i τ * ‖G (W.ev i τ).2‖ ^ 2 ≤ (1 + KE * K3 * (L * L) ^ (θ₁ + ε)) * ∫ g, ‖G g‖ ^ 2 ∂W.μK := by
    rw [hn1] at h2
    have h4 : KE * (L * L) ^ θ₁ * W.integralLpNorm 2 (G * star G) ≤ KE * (L * L) ^ θ₁ * (K3 * (L * L) ^ ε * ∫ g, ‖G g‖ ^ 2 ∂W.μK) :=
      mul_le_mul_of_nonneg_left h2 (mul_nonneg hKE hpow)
    rw [hmul]
    nlinarith [h3, h4]
  refine key.trans (mul_le_mul_of_nonneg_left horth (by positivity))

end ArtinGaloisProofs.TraceWeightEstimate
