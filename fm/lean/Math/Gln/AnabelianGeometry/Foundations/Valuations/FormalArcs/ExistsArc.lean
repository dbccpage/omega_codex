import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FormalArcs.IndependentPowerSeries
import Gln.AnabelianGeometry.Foundations.Valuations.FormalArcs.EtaleLiftInjective
import Gln.AnabelianGeometry.Foundations.Valuations.FormalArcs.EtaleLift

noncomputable section
open Classical

namespace PadicSections.G.FunctionFieldLanglands.SmoothArcExistence

theorem smoothAt (ka S0 : Type) [Field ka] [CommRing S0] [Algebra ka S0] [Algebra.Smooth ka S0]
    (p : Ideal S0) [p.IsPrime] : Algebra.IsSmoothAt ka p := by
  haveI : Algebra.FormallySmooth ka S0 := Algebra.Smooth.formallySmooth
  exact Algebra.FormallySmooth.comp ka S0 (Localization.AtPrime p)

theorem exists_arc (ka : Type) [Field ka] (A : Type) [CommRing A] [IsDomain A] [Algebra ka A]
    (a : A) (ha : a ≠ 0) [hsm : Algebra.Smooth ka (Localization.Away a)]
    (F : Type) [Field F] [Finite F] [Algebra ka F] (zF : A →ₐ[ka] F) (hza : zF a ≠ 0) :
    ∃ j : A →+* PowerSeries F, Function.Injective j ∧
      ∀ x, PowerSeries.constantCoeff (j x) = zF x := by
  let S0 := Localization.Away a
  haveI : IsDomain S0 := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors ha)
  let z0 : S0 →+* F := IsLocalization.Away.lift a (isUnit_iff_ne_zero.2 hza) (g := zF.toRingHom)
  have hz0 : ∀ x : A, z0 (algebraMap A S0 x) = zF x := fun x =>
    IsLocalization.Away.lift_eq a _ x
  let p : Ideal S0 := RingHom.ker z0
  haveI : p.IsPrime := RingHom.ker_isPrime z0
  haveI : Algebra.FinitePresentation ka S0 := Algebra.Smooth.finitePresentation
  haveI : Algebra.IsSmoothAt ka p := smoothAt ka S0 p
  obtain ⟨f0, hf0, m, instR, hsc, hstd⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := ka) (S := S0) (p := p)
  let S := Localization.Away f0
  let R := MvPolynomial (Fin m) ka
  have hf0' : z0 f0 ≠ 0 := hf0
  have hf00 : f0 ≠ 0 := fun h => hf0' (by rw [h, map_zero])
  haveI : IsDomain S := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hf00)
  let zS : S →+* F := IsLocalization.Away.lift f0 (isUnit_iff_ne_zero.2 hf0') (g := z0)
  have hzS : ∀ x : S0, zS (algebraMap S0 S x) = z0 x := fun x => IsLocalization.Away.lift_eq f0 _ x
  let P : StandardEtalePresentation R S := hstd.nonempty_standardEtalePresentation.some
  obtain ⟨s, hs0, hs⟩ := PadicSections.G.FunctionFieldLanglands.UncountableIndependence.exists_indep F m
  let c : Fin m → F := fun i => zS (algebraMap R S (MvPolynomial.X i))
  let φ : R →ₐ[ka] PowerSeries F := MvPolynomial.aeval fun i => PowerSeries.C (c i) + s i
  letI : Algebra R (PowerSeries F) := φ.toRingHom.toAlgebra
  have hka : ∀ b : ka, zS (algebraMap ka S b) = algebraMap ka F b := by
    intro b
    rw [IsScalarTower.algebraMap_apply ka S0 S, hzS, IsScalarTower.algebraMap_apply ka A S0, hz0]
    exact zF.commutes b
  have hz : ∀ r : R, zS (algebraMap R S r) =
      PowerSeries.constantCoeff (algebraMap R (PowerSeries F) r) := by
    intro r
    have : zS.comp (algebraMap R S) = PowerSeries.constantCoeff.comp φ.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro b
        simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          AlgHom.coe_toRingHom]
        rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, hka, φ.commutes,
          PowerSeries.algebraMap_apply, PowerSeries.constantCoeff_C]
      · intro i
        show c i = PowerSeries.constantCoeff (φ (MvPolynomial.X i))
        rw [MvPolynomial.aeval_X, map_add, hs0 i, PowerSeries.constantCoeff_C, add_zero]
    exact congrArg (fun g : R →+* F => g r) this
  obtain ⟨ψ, hψ⟩ := PadicSections.G.FunctionFieldLanglands.ArcLiftExistence.exists_lift P zS hz
  have hRinj : Function.Injective (algebraMap R (PowerSeries F)) :=
    PadicSections.G.FunctionFieldLanglands.ArcLiftInjective.shift_injective (ka := ka) m s hs c
  have hψinj : Function.Injective ψ := PadicSections.G.FunctionFieldLanglands.ArcLiftInjective.lift_injective P ψ hRinj
  have hA : Function.Injective (algebraMap A S0) :=
    IsLocalization.injective S0 (powers_le_nonZeroDivisors_of_noZeroDivisors ha)
  have hS : Function.Injective (algebraMap S0 S) :=
    IsLocalization.injective S (powers_le_nonZeroDivisors_of_noZeroDivisors hf00)
  refine ⟨ψ.toRingHom.comp ((algebraMap S0 S).comp (algebraMap A S0)), ?_, fun x => ?_⟩
  · exact hψinj.comp (hS.comp hA)
  · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    rw [hψ, hzS, hz0]

end PadicSections.G.FunctionFieldLanglands.SmoothArcExistence
