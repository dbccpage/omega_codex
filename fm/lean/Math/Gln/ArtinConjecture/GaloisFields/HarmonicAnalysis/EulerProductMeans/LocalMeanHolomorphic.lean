import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.EulerProductMeans.SchwarzLemmaHigherOrder
import Gln.ArtinConjecture.GaloisFields.LFunctions.MeanValues.MeanHolomorphy
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.FactorizationOverPlaces
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.GaussianLocalMoments

variable {B : Base} (W : TowerWithFamilies B)

theorem deg_bar (p : B.P) : deg (bar p) = deg p := by
  unfold deg bar; by_cases h : B.split p.1.1 <;> simp [h]

theorem localPart_scale_comm (v : B.V) (b : B.P → ℂ) (z : ℂ) : loc v (zs b z) = zs (loc v b) z := by
  funext p; simp only [loc, zs]; split_ifs <;> simp

theorem Vf_zs_eq_exp_mul_exp (i : W.Fam) (c : B.P → ℂ) (F : Finset B.P) (hF : ∀ p, c p ≠ 0 → p ∈ F) (z : ℂ) (g : W.K) :
    W.NormalizedExponentialFunction i (zs c z) g = exp (∑ p ∈ F, c p * z ^ deg p * W.x i p g) *
      exp (-(∑ p ∈ F, c p * c (bar p) * z ^ (2 * deg p)) / 2) := by
  unfold TowerWithFamilies.NormalizedExponentialFunction pr
  rw [tsum_eq_sum (s := F) fun p hp => by
        have : c p = 0 := by by_contra h; exact hp (hF p h)
        simp [zs, this],
      tsum_eq_sum (s := F) fun p hp => by
        have : c p = 0 := by by_contra h; exact hp (hF p h)
        simp [zs, this],
      sub_eq_add_neg, Complex.exp_add, neg_div]
  have e2 : ∑ p ∈ F, zs c z p * zs c z (bar p) = ∑ p ∈ F, c p * c (bar p) * z ^ (2 * deg p) :=
    Finset.sum_congr rfl fun p _ => by simp only [zs, deg_bar]; ring
  rw [e2]
  rfl

theorem phi_diff [∀ v, IsProbabilityMeasure (W.hμ v)] (i : W.Fam) (v : B.V) (b : B.P → ℂ) (F : Finset B.P)
    (hF : ∀ p, b p ≠ 0 → p ∈ F) : Differentiable ℂ (phi W i v b) := by
  have hF' : ∀ p, loc v b p ≠ 0 → p ∈ F := fun p hp => hF p (by
    intro h; apply hp; simp [loc, h])
  set X : F → grp W.n (B.split v) → ℂ := fun p h => W.x i p.1 (associatedPoint W v h)
  have hX : ∀ p, Measurable (X p) := fun p => (x_meas' W i p.1).comp (measurable_update _)
  have hXb : ∀ p h, ‖X p h‖ ≤ W.N + 1 := fun p h => ArtinGaloisProofs.A6Poly.x_norm W i p.1 _
  have hent := ArtinGaloisProofs.A6Mean.entire (W.hμ v) (fun _ => (1 : ℂ)) measurable_const 1 (fun _ => by simp) X hX
    (W.N + 1) hXb
  have e : phi W i v b = fun z => (∫ h, (fun _ => (1 : ℂ)) h *
      exp (∑ p : F, (fun p : F => loc v b p.1 * z ^ deg p.1) p * X p h) ∂W.hμ v) *
      exp (-(∑ p ∈ F, loc v b p * loc v b (bar p) * z ^ (2 * deg p)) / 2) := by
    funext z
    unfold phi LocalGroupFactor
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun h => ?_)
    simp only [localPart_scale_comm, Vf_zs_eq_exp_mul_exp W i (loc v b) F hF' z, one_mul, X]
    congr 2
    exact (Finset.sum_coe_sort F (fun p => loc v b p * z ^ deg p * W.x i p (associatedPoint W v h))).symm
  rw [e]
  refine (hent.comp (differentiable_pi.2 fun p => (differentiable_const _).mul (differentiable_pow _))).mul ?_
  refine (Complex.differentiable_exp.comp ?_)
  exact ((Differentiable.fun_sum fun p _ => (differentiable_const _).mul (differentiable_pow _)).neg).div_const _

end ArtinGaloisProofs.FactorizationOverPlaces
