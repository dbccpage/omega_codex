import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.HodgeTateConditions
import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.HodgeTateDeterminant
import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.LocalCurveDeterminants
import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.LocalCurveModel
import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.MultiplierComposition

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong
open NumberField Weights

namespace CurveWeights
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

theorem two_mul_weight_eq {δ : GaloisGroup K →ₜ* ℚ_[p]} {ι : AlgebraicClosure K →+* ℂ_[p]} {a N : ℕ}
    (ha : HasHodgeTateWeight δ ι a)
    (h : ∀ g ∈ Semilinear.decompositionGroup ι, δ g.1 ^ 2 = LocalCurve.cyclotomic p g.1 ^ N) :
    2 * a = N := by
  obtain ⟨z, hz, period⟩ := ha
  refine HasHodgeTateWeight.unique (δ := δ ^ 2) (ι := ι)
    ⟨z ^ 2, pow_ne_zero 2 hz, period.mono fun g hg => ?_⟩ ⟨1, one_ne_zero, .of_forall fun g => ?_⟩
  · rw [ContinuousMonoidHom.pow_apply, map_pow, map_pow, ← mul_pow, hg, mul_pow, pow_mul']
  · rw [ContinuousMonoidHom.pow_apply, h g.1 g.2, map_pow, map_one]
    rfl

theorem determinant_sq {X : Extension K} {v : Place K} (hX : X.IsHyperbolic) (hv : v ∈ X.curvePlaces)
    {Y : X.Level} (V : Y.Layer p) {ι : AlgebraicClosure Y.L →+* ℂ_[p]} (hι : IsOver ι v) :
    ∀ g ∈ Semilinear.decompositionGroup ι,
      determinant V.ρ g.1 ^ 2 = LocalCurve.cyclotomic p g.1 ^ V.N := by
  intro g hg
  obtain ⟨κ, rfl⟩ := Embedding.exists_factorization ι
  obtain ⟨hY, w, hw, hκ⟩ := LocalCurve.exists_curvePlace hX hv Y κ fun x hx => by simpa using hι x hx
  obtain ⟨k, _, _, M, _, φ, -, onto, hφ, -⟩ := LocalCurve.exists_surjective hY hw hκ
  obtain ⟨t, ht⟩ := Embedding.exists_restriction_of_continuous hg.1
  obtain ⟨e, he⟩ := Y.toExtension.surjective g.1
  have mem (y) : κ (Y.toExtension.proj e y) = t (κ y) := by
    rw [he]
    exact (algebraMap (PadicAlgCl p) ℂ_[p]).injective ((hg.2 y).symm.trans (ht (κ y)))
  obtain ⟨s, hs⟩ := onto ⟨(e, t), mem⟩
  obtain rfl : M.f s = e := by rw [← hφ, hs]
  rw [← he, LocalCurve.determinant_filled M V s, LocalCurve.cyclotomic_eq M.θ (M.proj_apply s)]

end CurveWeights

open CurveWeights in
theorem weightsOfLocalCurve (hodgeTate : HodgeTateOfCurve) : WeightsOfLocalCurve := by
  intro K _ _ X hX p _ odd v hv hp
  have hT (ι) (hι : Induces ι v) := hodgeTate K X hX p ι v odd hι hv
  have balanced : IsBalancedAt X p v := fun Y V ι hι => by
    obtain ⟨a, ha, -⟩ := determinantWeight _ p _ V.ρ ι (conversion.layers K X hX p v hT Y V ι hι).1
    have weight := (ha a).2 rfl
    exact ⟨a, two_mul_weight_eq weight (determinant_sq hX hv V hι), weight⟩
  exact ⟨weightsAt_of_isBalancedAt conversion determinantWeight hX hp hT balanced, balanced⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong
