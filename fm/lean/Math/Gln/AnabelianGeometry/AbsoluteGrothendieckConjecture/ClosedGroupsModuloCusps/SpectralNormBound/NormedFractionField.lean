import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.ComponentsDerivatives.FractionValuation
import Mathlib.Algebra.TrivSqZeroExt.Basic

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.Bd
open AbsoluteGrothendieck.LeafAlmostInvariantDescent.De TrivSqZeroExt

theorem bd_der {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K] (d : R →+ R)
    (hd : ∀ f g, d (f * g) = d f * g + f * d g) :
    ∃ D : K →+ K, (∀ a b, D (a * b) = D a * b + a * D b) ∧ ∀ f, D (algebraMap R K f) = algebraMap R K (d f) := by
  have h1 : d 1 = 0 := by have := hd 1 1; simpa using this
  let φ : R →+* TrivSqZeroExt K K :=
    { toFun := fun f => inl (algebraMap R K f) + inr (algebraMap R K (d f))
      map_one' := by ext <;> simp [h1]
      map_mul' := fun f g => by ext <;> simp [hd, -DualNumber.inr_eq_smul_eps]; ring
      map_zero' := by ext <;> simp
      map_add' := fun f g => by ext <;> simp [-DualNumber.inr_eq_smul_eps] }
  have hu : ∀ y : nonZeroDivisors R, IsUnit (φ y) := fun y => by
    rw [isUnit_iff_isUnit_fst]
    simp [φ]
  let ψ : K →+* TrivSqZeroExt K K := IsLocalization.lift hu
  have hψ : ∀ f, ψ (algebraMap R K f) = φ f := fun f => IsLocalization.lift_eq hu f
  have hf : ∀ a, (ψ a).fst = a := fun a => by
    have : (fstHom K K K).toRingHom.comp ψ = RingHom.id K :=
      IsLocalization.ringHom_ext (nonZeroDivisors R) (by ext f; simp [hψ, φ])
    exact DFunLike.congr_fun this a
  refine ⟨{ toFun := fun a => (ψ a).snd, map_zero' := by simp, map_add' := fun a b => by simp }, fun a b => ?_,
    fun f => by simp [hψ, φ, -DualNumber.inr_eq_smul_eps]⟩
  simp [hf]; ring

theorem bd_frac {R : Type} [CommRing R] [Nontrivial R] {ν : R → ℝ} (h : isMulUltrametricNorm ν) (d : R →+ R)
    (hd : ∀ f g, d (f * g) = d f * g + f * d g) :
    ∃ (Ψ : Type) (_ : NormedField Ψ) (_ : IsUltrametricDist Ψ) (j : R →+* Ψ) (D : Ψ →+ Ψ),
      (∀ f, ‖j f‖ = ν f) ∧ (∀ z, ∃ f g : R, g ≠ 0 ∧ z = j f / j g) ∧
      (∀ a b, D (a * b) = D a * b + a * D b) ∧ ∀ f, D (j f) = j (d f) := by
  have := noZeroDivisors_of_mulUltrametricNorm h
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  obtain ⟨D, h1, h2⟩ := bd_der (K := FractionRing R) d hd
  let e := WithAbs.equiv (fractionRingAbsoluteValue₂ h)
  refine ⟨WithAbs (fractionRingAbsoluteValue₂ h), inferInstance, ?_, e.symm.toRingHom.comp (algebraMap R _),
    (e.symm.toAddEquiv.toAddMonoidHom.comp D).comp e.toAddEquiv.toAddMonoidHom, fun f => ?_, fun z => ?_,
    fun a b => ?_, fun f => ?_⟩
  · refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ?_
    rw [WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs, fractionRingAbsoluteValue_apply,
      fractionRingAbsoluteValue_apply, fractionRingAbsoluteValue_apply, ← NNReal.coe_max]
    exact NNReal.coe_le_coe.2 ((fractionRingValuation h).map_add _ _)
  · rw [WithAbs.norm_eq_apply_ofAbs, fractionRingAbsoluteValue_apply]; exact fractionRingValuation_algebraMap h f
  · obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := R) (e z)
    refine ⟨a, b, nonZeroDivisors.ne_zero hb, e.injective ?_⟩
    simp [← hab]
  · apply e.injective; simp [h1]
  · apply e.injective; simp [h2]

end AbsoluteGrothendieck.ClosedSurfaceClasses.Bd
