import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.LogarithmicForms.RootsOfUnity

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.R.LogarithmicForms
open AbsoluteGrothendieck.CrossedProductTowers (algClosureRootOfUnity IsPadicPower₃ LogFormPullbackAt)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers
noncomputable section

open Polynomial
variable {k : Type} [Field k]

theorem transcendental_inv_X_sub_C₂ (α : k) : Transcendental k ((RatFunc.X - RatFunc.C α : RatFunc k)⁻¹) := by
  intro h
  have h1 : IsAlgebraic k (RatFunc.X - RatFunc.C α : RatFunc k) := by
    simpa using h.inv
  have h2 : IsAlgebraic k (RatFunc.X : RatFunc k) := by
    have := h1.add (isAlgebraic_algebraMap (R := k) (A := RatFunc k) α)
    simpa [RatFunc.algebraMap_eq_C] using this
  exact RatFunc.transcendental_X h2

def mobiusSubst₂ (α : k) : RatFunc k →ₐ[k] RatFunc k :=
  RatFunc.liftAlgHom (aeval ((RatFunc.X - RatFunc.C α : RatFunc k)⁻¹)) (by
    intro q hq
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    intro h0
    exact transcendental_inv_X_sub_C₂ α ⟨q, nonZeroDivisors.ne_zero hq, h0⟩)

theorem mobiusSubst_algebraMap (α : k) (q : k[X]) :
    mobiusSubst₂ α (algebraMap k[X] (RatFunc k) q) = aeval ((RatFunc.X - RatFunc.C α : RatFunc k)⁻¹) q := by
  unfold mobiusSubst₂
  rw [RatFunc.liftAlgHom_apply, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, map_one, div_one]

theorem mobiusSubst_X (α : k) : mobiusSubst₂ α RatFunc.X = (RatFunc.X - RatFunc.C α)⁻¹ := by
  have := mobiusSubst_algebraMap α Polynomial.X
  rw [RatFunc.algebraMap_X, aeval_X] at this
  exact this

theorem ratFunc_algHom_ext_X₂ {f g : RatFunc k →ₐ[k] RatFunc k} (h : f RatFunc.X = g RatFunc.X) : f = g := by
  have hp : ∀ q : k[X], f (algebraMap k[X] (RatFunc k) q) = g (algebraMap k[X] (RatFunc k) q) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
        map_mul, map_mul, map_pow, map_pow, h, ← RatFunc.algebraMap_eq_C, AlgHom.commutes, AlgHom.commutes]
  ext r
  rw [← RatFunc.num_div_denom r, map_div₀, map_div₀, hp, hp]

def mobiusSubstInv (α : k) : RatFunc k →ₐ[k] RatFunc k :=
  RatFunc.liftAlgHom (aeval (RatFunc.C α + RatFunc.X⁻¹ : RatFunc k)) (by
    intro q hq
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    intro h0
    have h : Transcendental k (RatFunc.C α + RatFunc.X⁻¹ : RatFunc k) := by
      intro h
      have h1 : IsAlgebraic k (RatFunc.X⁻¹ : RatFunc k) := by
        have := h.add (isAlgebraic_algebraMap (R := k) (A := RatFunc k) (-α))
        simpa [RatFunc.algebraMap_eq_C] using this
      exact RatFunc.transcendental_X (by simpa using h1.inv)
    exact h ⟨q, nonZeroDivisors.ne_zero hq, h0⟩)

theorem mobiusSubstInv_algebraMap (α : k) (q : k[X]) :
    mobiusSubstInv α (algebraMap k[X] (RatFunc k) q) = aeval (RatFunc.C α + RatFunc.X⁻¹ : RatFunc k) q := by
  unfold mobiusSubstInv
  rw [RatFunc.liftAlgHom_apply, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, map_one, div_one]

theorem mobiusSubstInv_X (α : k) : mobiusSubstInv α RatFunc.X = RatFunc.C α + RatFunc.X⁻¹ := by
  have := mobiusSubstInv_algebraMap α Polynomial.X
  rw [RatFunc.algebraMap_X, aeval_X] at this
  exact this

theorem mobiusSubst_mobiusSubstInv (α : k) (r : RatFunc k) : mobiusSubst₂ α (mobiusSubstInv α r) = r := by
  have : (mobiusSubst₂ α).comp (mobiusSubstInv α) = AlgHom.id k (RatFunc k) := by
    apply ratFunc_algHom_ext_X₂
    rw [AlgHom.comp_apply, mobiusSubstInv_X, map_add, map_inv₀, mobiusSubst_X, ← RatFunc.algebraMap_eq_C,
      AlgHom.commutes, inv_inv, RatFunc.algebraMap_eq_C]
    simp
  exact congrArg (fun f => f r) this

theorem mobiusSubst_surjective₂ (α : k) : Function.Surjective (mobiusSubst₂ α) := fun r => ⟨_, mobiusSubst_mobiusSubstInv α r⟩

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.R.LogarithmicForms
