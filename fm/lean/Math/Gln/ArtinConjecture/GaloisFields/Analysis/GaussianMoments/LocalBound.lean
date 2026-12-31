import Gln.ArtinConjecture.GaloisFields.Analysis.GaussianMoments.CauchySchwarzConclusion
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.GaussianLocalMoments
section abstract
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.GaussianLocalMoments
variable {B : Base} (W : TowerWithFamilies B)
def localMonomial₂ (i : W.Fam) (v : B.V) (μ : B.P →₀ ℕ) (h : grp W.n (B.split v)) : ℂ := mono (fun p => W.x i p (associatedPoint W v h)) μ
def LocalGradedOrthonormalBesselBound (c : Consts) : Prop :=
  ∃ (I : W.Fam → B.V → Type) (e : ∀ i v, I i v → grp W.n (B.split v) → ℂ) (s : ∀ i v, I i v → ℕ),
    (∀ i v k, Measurable (e i v k) ∧ ∃ C, ∀ h, ‖e i v k h‖ ≤ C) ∧
    (∀ i v k k', ∫ h, conj (e i v k h) * e i v k' h ∂W.hμ v = if k = k' then 1 else 0) ∧
    (∀ i v (μ : B.P →₀ ℕ), (∀ p ∈ μ.support, pl p = v) →
      localMonomial₂ W i v μ ∈ Submodule.span ℂ (e i v '' {k | ((B.q v ^ s i v k : ℕ) : ℝ) ≤ len μ})) ∧
    ∀ M : ℝ, ∃ K, ∀ i v, ∀ a : B.P → ℂ, (∀ p, ‖a p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) →
      ‖∫ h, LocalGroupFactor W i v a h ∂W.hμ v - 1‖ ≤ K * (B.q v : ℝ) ^ (-2 : ℝ) ∧
      ∀ x ≥ (0 : ℝ), ∀ J : Finset (I i v),
        ∑ k ∈ J, ‖∫ h, e i v k h * LocalGroupFactor W i v a h ∂W.hμ v‖ ^ 2 * (B.q v : ℝ) ^ (-2 * x * s i v k) ≤
          (1 + K * (B.q v : ℝ) ^ (-2 : ℝ)) * Real.exp (nsq (sh (loc v a) x))
def CSofLoc : Prop := ∀ (B : Base) (W : TowerWithFamilies B) (c : Consts), B.toPlaces.HasBoundedNormMultiplicity → (∀ v, IsProbabilityMeasure (W.hμ v)) →
  LocalGradedOrthonormalBesselBound W c → GaussianMomentBallBound W c
end abstract
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.PW DworkFamily.St ArtinGalois.FieldTowers NumberField
def LocalMomentBound : Prop := ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
  (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (c : Consts), ∃ N₀ : ℕ, ∀ (Tw : Tower2 k) (n : ℕ)
  (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (D : WeightMassData T Tw), BaseField k → Tw.N = 2 * n + 1 → N₀ ≤ Tw.N →
  (∀ v, IsProbabilityMeasure ((worldOfWeightMass T Tw n gc D).hμ v)) → LocalGradedOrthonormalBesselBound (worldOfWeightMass T Tw n gc D) c
def TowerCauchySchwarzOfLocalSystems : Prop := LocalMomentBound → CSofLoc → ArtinGalois.PW.PlAx → TowerCauchySchwarzBound
end ArtinGalois.GaussianLocalMoments
