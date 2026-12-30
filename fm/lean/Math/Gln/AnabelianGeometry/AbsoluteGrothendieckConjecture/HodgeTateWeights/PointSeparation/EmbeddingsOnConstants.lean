import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.PointSeparation.TranscendentalEvaluation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.PointSeparation.UniformiserExpansion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.GaloisTheory.Places

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.PointSeparation₃
open Polynomial AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CurveHodgeTateWeights.R
noncomputable section

theorem isAlgebraic_fieldRange_comp_map {F K C : Type} [Field F] [Field K] [Field C] [Algebra F K] (ψ : K →+* C) {z : K}
    (hz : IsAlgebraic F z) : IsAlgebraic (ψ.comp (algebraMap F K)).fieldRange (ψ z) := by
  obtain ⟨P, hP0, hPz⟩ := hz
  let ρ := (ψ.comp (algebraMap F K)).rangeRestrictField
  refine ⟨P.map ρ, (Polynomial.map_ne_zero_iff ρ.injective).mpr hP0, ?_⟩
  rw [aeval_def, eval₂_map]
  have e : (algebraMap (ψ.comp (algebraMap F K)).fieldRange C).comp ρ = ψ.comp (algebraMap F K) := by
    ext c; rfl
  rw [e, ← hom_eval₂, ← aeval_def, hPz, map_zero]

variable {p : ℕ} [Fact p.Prime] {X : R.Ctx p} {A : R.Arith X} (T : R.Pre0 A) {n : ℕ} (G : GaussField₂ p n)

theorem comp_algebraMap_ratFunc_eq_eval (io : T.KK →+* G.CC)
    (hio : ∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s)) {y : G.CC}
    (hx : io T.x = y) :
    (io.comp (algebraMap (RatFunc (Qb p)) T.KK)).comp (algebraMap (Qb p)[X] (RatFunc (Qb p))) =
      eval₂RingHom (constantsEmbedding G) y := by
  apply Polynomial.ringHom_ext
  · intro s
    simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C, RatFunc.algebraMap_C]
    rw [← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply, hio]
    rfl
  · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_X, RatFunc.algebraMap_X]
    exact hx

theorem comp_algebraMap_ratFunc_eq_of_same_point (io1 io2 : T.KK →+* G.CC)
    (hio1 : ∀ s : Qb p, io1 (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s))
    (hio2 : ∀ s : Qb p, io2 (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s)) {y : G.CC}
    (hx1 : io1 T.x = y) (hx2 : io2 T.x = y) :
    io1.comp (algebraMap (RatFunc (Qb p)) T.KK) = io2.comp (algebraMap (RatFunc (Qb p)) T.KK) :=
  IsLocalization.ringHom_ext (nonZeroDivisors (Qb p)[X])
    ((comp_algebraMap_ratFunc_eq_eval T G io1 hio1 hx1).trans (comp_algebraMap_ratFunc_eq_eval T G io2 hio2 hx2).symm)

theorem comp_algebraMap_eq_constantsEmbedding (io : T.KK →+* G.CC)
    (hio : ∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s)) :
    io.comp (algebraMap (Qb p) T.KK) = constantsEmbedding G := by
  ext s; exact hio s

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.PointSeparation₃
