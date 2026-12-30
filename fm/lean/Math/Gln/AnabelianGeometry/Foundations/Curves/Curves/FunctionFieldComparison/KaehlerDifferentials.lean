import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFieldTheorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannHurwitz.ChainRule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Characterisation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Derivation

namespace PadicSections
namespace K
namespace FunctionFieldComparison

open AbsoluteGrothendieck.ResiduesAndForms.C.Res

variable {k F : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

variable (k F) in
noncomputable abbrev RatFuncVariable : F := algebraMap (RatFunc k) F RatFunc.X

variable (k F) in
noncomputable def DifferentialDivDx : Ω[F⁄k] →ₗ[F] F := (dx k F).liftKaehlerDifferential

theorem differentialDivDx_D (f : F) : DifferentialDivDx k F (KaehlerDifferential.D k F f) = dx k F f :=
  Derivation.liftKaehlerDifferential_comp_D _ f

theorem dx_ratFuncVariable : dx k F (RatFuncVariable k F) = 1 := by
  rw [extendsRatFuncDeriv_dx, AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ratDeriv_X_eq_one, map_one]

theorem differentialDivDx_smul_D (f : F) : DifferentialDivDx k F (f • KaehlerDifferential.D k F (RatFuncVariable k F)) = f := by
  rw [map_smul, differentialDivDx_D, dx_ratFuncVariable, smul_eq_mul, mul_one]

theorem differentialDivDx_injective (hΩ : Module.finrank F Ω[F⁄k] = 1) : Function.Injective (DifferentialDivDx k F) := by
  have : FiniteDimensional F Ω[F⁄k] := Module.finite_of_finrank_pos (by omega)
  have hs : Function.Surjective (DifferentialDivDx k F) := fun f => ⟨_, differentialDivDx_smul_D f⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [hΩ, Module.finrank_self])).2 hs

theorem eq_differentialDivDx_smul_D (hΩ : Module.finrank F Ω[F⁄k] = 1) (ω : Ω[F⁄k]) :
    ω = DifferentialDivDx k F ω • KaehlerDifferential.D k F (RatFuncVariable k F) :=
  differentialDivDx_injective hΩ (by rw [differentialDivDx_smul_D])

theorem kaehlerD_eq_dx_smul (hΩ : Module.finrank F Ω[F⁄k] = 1) (g : F) :
    KaehlerDifferential.D k F g = dx k F g • KaehlerDifferential.D k F (RatFuncVariable k F) := by
  rw [eq_differentialDivDx_smul_D hΩ (KaehlerDifferential.D k F g), differentialDivDx_D]

theorem kaehlerD_ratFuncVariable_ne_zero : KaehlerDifferential.D k F (RatFuncVariable k F) ≠ 0 := by
  intro h
  have := congrArg (DifferentialDivDx k F) h
  rw [differentialDivDx_D, dx_ratFuncVariable, map_zero] at this
  exact one_ne_zero this

end FunctionFieldComparison
end K
end PadicSections
