import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctorDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ClassFunctionLimit
open ArtinAllFields _root_.ArtinAllFields.Cx

variable {p : ℕ} [Fact p.Prime]

theorem padic_hom_ext {R : Type} [CommRing R] (nil : IsNilpotent (p : R)) (φ ψ : ℤ_[p] →+* R) : φ = ψ := by
  obtain ⟨N, hN⟩ := nil
  ext z
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 (PadicInt.appr_spec N z)
  have hz : z = ((z.appr N : ℕ) : ℤ_[p]) + w * (p : ℤ_[p]) ^ N := by rw [hw]; ring
  rw [hz]
  simp only [map_add, map_mul, map_pow, map_natCast, hN, mul_zero, add_zero]

theorem exists_kroneckerClass_baseChange {K : Type} [Field K] [NumberField K] {X : Side p K} {W R : Type} [CommRing W] [Algebra ℤ_[p] W] [CommRing R] [Algebra ℤ_[p] R]
    [Algebra W R] (nil : IsNilpotent (p : R)) (κ : X.KroneckerData W) :
    ∃ κ' : X.KroneckerData R, ∀ N₁ N₂ s U, ArtinAllFields.Zeta.kernel κ' N₁ N₂ s U = algebraMap W R (ArtinAllFields.Zeta.kernel κ N₁ N₂ s U) := by
  have := Kron.exists_map κ (algebraMap W R)
  have e : (algebraMap W R).toMonoidHom.comp ((Units.coeHom W).comp ((eps p X.P W).comp princ)) = (Units.coeHom R).comp ((eps p X.P R).comp princ) := by
    ext x
    simp only [eps, MonoidHom.comp_apply, Units.coeHom_apply, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
    exact congrFun (congrArg DFunLike.coe (padic_hom_ext nil ((algebraMap W R).comp (algebraMap ℤ_[p] W)) (algebraMap ℤ_[p] R))) _
  rw [e] at this
  obtain ⟨κ', h⟩ := this
  exact ⟨κ', fun N₁ N₂ s U => h _ _ _⟩

end ArtinAllFieldsProofs.ClassFunctionLimit
