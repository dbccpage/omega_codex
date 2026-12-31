import Mathlib

noncomputable section
open Classical Polynomial

namespace PadicSections.G.FunctionFieldLanglands.ArcLiftExistence

theorem cc_eval {R S F : Type} [CommRing R] [CommRing S] [Algebra R S] [Field F]
    [Algebra R (PowerSeries F)] (z0 : S →+* F)
    (hz : ∀ r, z0 (algebraMap R S r) = PowerSeries.constantCoeff (algebraMap R (PowerSeries F) r))
    (f : R[X]) (a : PowerSeries F) (x : S) (ha : PowerSeries.constantCoeff a = z0 x) :
    PowerSeries.constantCoeff ((f.map (algebraMap R (PowerSeries F))).eval a) =
      z0 (aeval x f) := by
  rw [eval_map, hom_eval₂, aeval_def, hom_eval₂, ha]
  congr 1
  ext r
  exact (hz r).symm

theorem exists_lift {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (P : StandardEtalePresentation R S) {F : Type} [Field F] [Algebra R (PowerSeries F)]
    (z0 : S →+* F)
    (hz : ∀ r, z0 (algebraMap R S r) = PowerSeries.constantCoeff (algebraMap R (PowerSeries F) r)) :
    ∃ ψ : S →ₐ[R] PowerSeries F, ∀ y, PowerSeries.constantCoeff (ψ y) = z0 y := by
  let φ := algebraMap R (PowerSeries F)
  let I : Ideal (PowerSeries F) := Ideal.span {PowerSeries.X}
  have memI : ∀ v : PowerSeries F, v ∈ I ↔ PowerSeries.constantCoeff v = 0 := by
    intro v; rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
  have unitI : ∀ v : PowerSeries F, PowerSeries.constantCoeff v ≠ 0 → IsUnit v := by
    intro v hv
    exact PowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 hv)
  have hz0 : ∀ u : S, IsUnit u → z0 u ≠ 0 := fun u hu => (hu.map z0).ne_zero
  let a₀ : PowerSeries F := PowerSeries.C (z0 P.x)
  have ha₀ : PowerSeries.constantCoeff a₀ = z0 P.x := by simp [a₀]
  have h1 : (P.f.map φ).eval a₀ ∈ I := by
    rw [memI, cc_eval z0 hz _ _ _ ha₀, P.hasMap.1, map_zero]
  have h2 : IsUnit (Ideal.Quotient.mk I ((P.f.map φ).derivative.eval a₀)) := by
    apply IsUnit.map
    apply unitI
    rw [derivative_map, cc_eval z0 hz _ _ _ ha₀]
    exact hz0 _ P.hasMap.isUnit_derivative_f
  obtain ⟨a, ha, haa⟩ := HenselianRing.is_henselian (I := I) (P.f.map φ) (P.monic_f.map φ) a₀ h1 h2
  have hca : PowerSeries.constantCoeff a = z0 P.x := by
    rw [memI, map_sub, sub_eq_zero] at haa
    rw [haa, ha₀]
  have hmap : P.HasMap a := by
    refine ⟨?_, ?_⟩
    · rw [aeval_def, ← eval_map]; exact ha
    · apply unitI
      rw [aeval_def, ← eval_map, cc_eval z0 hz _ _ _ hca]
      exact hz0 _ P.hasMap.2
  let ψ : S →ₐ[R] PowerSeries F := (P.lift a hmap).comp P.equivRing.toAlgHom
  have hψx : ψ P.x = a := by
    simp [ψ, StandardEtalePresentation.equivRing_x]
  refine ⟨ψ, fun y => ?_⟩
  letI : Algebra R F := (z0.comp (algebraMap R S)).toAlgebra
  let f₁ : S →ₐ[R] F :=
    { (PowerSeries.constantCoeff (R := F)).comp ψ.toRingHom with
      commutes' := fun r => by
        simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
          MonoidHom.coe_coe, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          AlgHom.coe_toRingHom, AlgHom.commutes]
        exact (hz r).symm }
  let f₂ : S →ₐ[R] F := { z0 with commutes' := fun r => rfl }
  have := P.hom_ext (f₁ := f₁) (f₂ := f₂) (by
    show PowerSeries.constantCoeff (ψ P.x) = z0 P.x
    rw [hψx, hca])
  exact congrArg (fun g : S →ₐ[R] F => g y) this

end PadicSections.G.FunctionFieldLanglands.ArcLiftExistence
