import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.TemperednessStatements
import Gln.Functoriality.Statements.ArchimedeanParameters.Nonvacuity
open NumberField IsDedekindDomain Matrix Complex
open scoped Classical
noncomputable section
namespace AutomorphicRepComparison.GaloisParameterUniqueness
open AutomorphicRepresentation (Fam)
open LocalCorrespondence (lf)
theorem exGal {F Fb E : Type*} [Field F] [Field Fb] [Field E] [Algebra F Fb] [Normal F Fb] [Algebra F E]
    (ι : Fb →+* E) (h : ∀ a, ι (algebraMap F Fb a) = algebraMap F E a) (χ : E ≃ₐ[F] E) :
    ∃ g : Fb ≃ₐ[F] Fb, ∀ z, ι (g z) = χ (ι z) := by
  letI := ι.toAlgebra
  haveI : IsScalarTower F Fb E := IsScalarTower.of_algebraMap_eq fun a => (h a).symm
  exact ⟨χ.restrictNormal Fb, fun z => χ.restrictNormal_commutes Fb z⟩
def linOf {N : ℕ} (Y : GL (Fin N) ℂ) : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ) :=
  LinearEquiv.ofLinearMap Y.val.mulVecLin (Y⁻¹).val.mulVecLin
    (LinearMap.ext fun u => by simp [Matrix.mulVec_mulVec])
    (LinearMap.ext fun u => by simp [Matrix.mulVec_mulVec])
theorem exTheta {F : Type} [Field F] (τ : F →+* ℂ) :
    ∃ θ : AlgebraicClosure F →+* ℂ, θ.comp (algebraMap F _) = τ := by
  letI := τ.toAlgebra
  let j : AlgebraicClosure F →ₐ[F] ℂ := IsAlgClosed.lift
  exact ⟨j.toRingHom, RingHom.ext fun a => j.commutes a⟩
variable {F : Type} [Field F] [NumberField F] {N : ℕ}
theorem exEmb (v : RamanujanSelberg.Pl F) : ∃ ι : AlgebraicClosure F →+* (lf v).Kb,
    ∀ a : F, ι (algebraMap F _ a) = algebraMap (lf v).K _ (algebraMap F _ a) := by
  let j : AlgebraicClosure F →ₐ[F] (lf v).Kb := IsAlgClosed.lift
  exact ⟨j.toRingHom, fun a => (j.commutes a).trans (IsScalarTower.algebraMap_apply F (lf v).K (lf v).Kb a)⟩
theorem exLift (v : RamanujanSelberg.Pl F) (ι : AlgebraicClosure F →+* (lf v).Kb)
    (h : ∀ a : F, ι (algebraMap F _ a) = algebraMap (lf v).K _ (algebraMap F _ a)) (w : (lf v).W) :
    ∃ g : Gal(AlgebraicClosure F/F), ∀ z, ι (g z) = w.1.1 (ι z) :=
  exGal ι (fun a => (h a).trans (IsScalarTower.algebraMap_apply F (lf v).K (lf v).Kb a).symm) (w.1.1.restrictScalars F)
theorem galUnique : AutomorphicRepresentation.GalUnique := by
  intro F _ _ N ρ φ φ' h h'
  refine ⟨fun v => ?_, fun τ => ?_⟩
  · obtain ⟨ι, hι⟩ := exEmb v
    obtain ⟨n0, X, hX⟩ := h.1 v ι hι
    obtain ⟨n1, X', hX'⟩ := h'.1 v ι hι
    refine ⟨X' * X⁻¹, by rw [n0, n1]; simp, fun w => ?_⟩
    obtain ⟨g, hg⟩ := exLift v ι hι w
    have e := hX w g hg
    have e' := hX' w g hg
    have c : (X⁻¹).val * X.val = 1 := by simp
    have c' : X.val * (X⁻¹).val = 1 := by simp
    have e2 : (φ.fin v).ρ w = X.val * (ρ g).val * (X⁻¹).val := by
      rw [← e, mul_assoc, c', mul_one]
    calc (φ'.fin v).ρ w * (X' * X⁻¹).val = X'.val * (ρ g).val * (X⁻¹).val := by
          rw [Units.val_mul, ← mul_assoc, e']
      _ = X'.val * ((X⁻¹).val * X.val) * (ρ g).val * (X⁻¹).val := by rw [c, mul_one]
      _ = (X' * X⁻¹).val * (φ.fin v).ρ w := by rw [e2, Units.val_mul]; simp only [mul_assoc]
  · obtain ⟨θ, rfl⟩ := exTheta τ
    obtain ⟨X, hX⟩ := h.2 θ
    obtain ⟨X', hX'⟩ := h'.2 θ
    obtain ⟨d, hd, -⟩ := (ArchimedeanWeilGroup.nonVac F).2.1 θ
    refine ⟨Representation.Equiv.mk ((linOf X).symm.trans (linOf X')) fun w => ?_⟩
    refine LinearMap.ext fun u => ?_
    obtain ⟨z, rfl⟩ : ∃ z, u = linOf X z := ⟨(linOf X).symm u, by simp⟩
    have l : ∀ (Y : GL (Fin N) ℂ) z, linOf Y z = Y.val *ᵥ z := fun _ _ => rfl
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    rw [l X, hX w (d w) (hd w), ← l X, LinearEquiv.symm_apply_apply, l X', l X', hX' w (d w) (hd w)]
end AutomorphicRepComparison.GaloisParameterUniqueness
namespace AutomorphicRepComparison
theorem tGu : TGu := fun _ => GaloisParameterUniqueness.galUnique
end AutomorphicRepComparison
end
