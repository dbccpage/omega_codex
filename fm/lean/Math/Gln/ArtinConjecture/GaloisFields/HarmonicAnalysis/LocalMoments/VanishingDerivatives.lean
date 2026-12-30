import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.LocalMoments.TraceBound
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.LocalMomentDerivative
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.GaussianLocalMoments

section abstract
variable {B : Base} (W : TowerWithFamilies B)

def ScaledLocalCoefficient (v : B.V) (b : B.P → ℂ) (p : B.P) (z : ℂ) : ℂ := loc v (zs b z) p

def ScaledHalfQuadraticForm (v : B.V) (b : B.P → ℂ) (F : Finset B.P) (z : ℂ) : ℂ := -(∑ p ∈ F, ScaledLocalCoefficient v b p z * ScaledLocalCoefficient v b (bar p) z) / 2

lemma Lc_diff (v : B.V) (b : B.P → ℂ) (p : B.P) : Differentiable ℂ (ScaledLocalCoefficient v b p) := by
  unfold ScaledLocalCoefficient loc zs
  by_cases h : pl p = v
  · simp only [h, if_true]; fun_prop
  · simp only [h, if_false]; fun_prop

lemma differentiable_Qz (v : B.V) (b : B.P → ℂ) (F : Finset B.P) : Differentiable ℂ (ScaledHalfQuadraticForm v b F) := by
  unfold ScaledHalfQuadraticForm
  have := Lc_diff v b
  fun_prop

lemma Lc_off (v : B.V) (b : B.P → ℂ) (F : Finset B.P) (hF : ∀ p, b p ≠ 0 → p ∈ F) (p : B.P) (hp : p ∉ F)
    (z : ℂ) : ScaledLocalCoefficient v b p z = 0 := by
  have hb : b p = 0 := by by_contra h; exact hp (hF p h)
  unfold ScaledLocalCoefficient loc zs
  simp [hb]

lemma Lc_zero (v : B.V) (b : B.P → ℂ) (p : B.P) : ScaledLocalCoefficient v b p 0 = 0 := by
  unfold ScaledLocalCoefficient loc zs
  have : (0 : ℂ) ^ deg p = 0 := zero_pow (Nat.pos_iff_ne_zero.1 p.1.2.2.pos)
  simp [this]

lemma phi_eq (i : W.Fam) (v : B.V) (b : B.P → ℂ) (F : Finset B.P) (hF : ∀ p, b p ≠ 0 → p ∈ F) (z : ℂ) :
    phi W i v b z = ∫ h, exp (∑ p ∈ F, ScaledLocalCoefficient v b p z * W.x i p (associatedPoint W v h) + ScaledHalfQuadraticForm v b F z) ∂W.hμ v := by
  unfold phi LocalGroupFactor TowerWithFamilies.NormalizedExponentialFunction
  congr 1
  funext h
  congr 1
  have e1 : (∑' p, loc v (zs b z) p * W.x i p (associatedPoint W v h)) = ∑ p ∈ F, ScaledLocalCoefficient v b p z * W.x i p (associatedPoint W v h) :=
    tsum_eq_sum fun p hp => by
      show ScaledLocalCoefficient v b p z * _ = 0
      rw [Lc_off v b F hF p hp z, zero_mul]
  have e2 : pr (loc v (zs b z)) (loc v (zs b z)) = ∑ p ∈ F, ScaledLocalCoefficient v b p z * ScaledLocalCoefficient v b (bar p) z := by
    unfold pr
    exact tsum_eq_sum fun p hp => by
      show ScaledLocalCoefficient v b p z * _ = 0
      rw [Lc_off v b F hF p hp z, zero_mul]
  rw [e1, e2]
  unfold ScaledHalfQuadraticForm
  ring

lemma phi_zero (i : W.Fam) (v : B.V) (b : B.P → ℂ) (F : Finset B.P) (hF : ∀ p, b p ≠ 0 → p ∈ F)
    [IsProbabilityMeasure (W.hμ v)] : phi W i v b 0 = 1 := by
  rw [phi_eq W i v b F hF]
  unfold ScaledHalfQuadraticForm
  simp [Lc_zero]

theorem localMeanExpansion_of (hP : ∀ v, IsProbabilityMeasure (W.hμ v))
    (hd : ∀ (i : W.Fam) (v : B.V) (b : B.P → ℂ) (F : Finset B.P), (∀ p, b p ≠ 0 → p ∈ F) →
      ∀ j : ℕ, 1 ≤ j → j ≤ W.n → iteratedDeriv j (phi W i v b) 0 = 0) : LocalMeanExpansion W := by
  intro i v b F hF
  have := hP v
  have : BorelSpace (grp W.n (B.split v)) := ⟨rfl⟩
  have hdiff : Differentiable ℂ (phi W i v b) := by
    have e : phi W i v b =
        fun z => ∫ h, exp (∑ p ∈ F, ScaledLocalCoefficient v b p z * W.x i p (associatedPoint W v h) + ScaledHalfQuadraticForm v b F z) ∂W.hμ v :=
      funext (phi_eq W i v b F hF)
    rw [e]
    exact diff_int (W.hμ v) F (ScaledLocalCoefficient v b) (ScaledHalfQuadraticForm v b F) (fun p h => W.x i p (associatedPoint W v h)) (2 * W.n + 2)
      (Lc_diff v b) (differentiable_Qz v b F) (fun p => ((x_cont W i p).comp (continuous_gpt W v)).measurable)
      (fun p h => x_bound W i p _)
  exact bound_of_deriv _ hdiff W.n (phi_zero W i v b F hF) (hd i v b F hF)

end abstract
end ArtinGaloisProofs.LocalMomentDerivative
