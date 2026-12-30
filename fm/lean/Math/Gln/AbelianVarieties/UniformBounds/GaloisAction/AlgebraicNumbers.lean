import Gln.AbelianVarieties.UniformBounds.GaloisLattices

set_option autoImplicit false
noncomputable section
namespace AbelianUniformBounds.P.Res
open AbelianUniformBounds Polynomial
open SiegelZilberPink.MumfordTateComplexityBound (Fld)

variable (e : AlgebraicClosure ℚ →+* ℂ)

theorem ex (σ : ℂ ≃+* ℂ) (x : AlgebraicClosure ℚ) : ∃ z, e z = σ (e x) := by
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have hp : minpoly ℚ x ≠ 0 := minpoly.ne_zero hx
  have hs : ((minpoly ℚ x).map (algebraMap ℚ (AlgebraicClosure ℚ))).Splits := IsAlgClosed.splits _
  let g : AlgebraicClosure ℚ →ₐ[ℚ] ℂ := (σ : ℂ →+* ℂ).toRatAlgHom.comp e.toRatAlgHom
  have hy : g x ∈ (minpoly ℚ x).rootSet ℂ := by
    rw [mem_rootSet]
    exact ⟨hp, by rw [aeval_algHom_apply, minpoly.aeval, map_zero]⟩
  rw [← hs.image_rootSet e.toRatAlgHom] at hy
  obtain ⟨z, -, hz⟩ := hy
  exact ⟨z, hz⟩

def f (σ : ℂ ≃+* ℂ) (x : AlgebraicClosure ℚ) : AlgebraicClosure ℚ := (ex e σ x).choose

theorem f_spec (σ : ℂ ≃+* ℂ) (x : AlgebraicClosure ℚ) : e (f e σ x) = σ (e x) := (ex e σ x).choose_spec

theorem f_eq {σ : ℂ ≃+* ℂ} {x y : AlgebraicClosure ℚ} (h : e y = σ (e x)) : f e σ x = y :=
  e.injective (by rw [f_spec, h])

def g {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {k : Fld} (hK : ∀ x : K, e x ∈ k) (σ : FixingAutomorphisms k) :
    AlgebraicClosure ℚ ≃ₐ[K] AlgebraicClosure ℚ where
  toFun := f e σ.1
  invFun := f e σ.1⁻¹
  left_inv x := f_eq e (by rw [f_spec]; exact (σ.1.symm_apply_apply _).symm)
  right_inv x := f_eq e (by rw [f_spec]; exact (σ.1.apply_symm_apply _).symm)
  map_mul' x y := f_eq e (by simp [f_spec])
  map_add' x y := f_eq e (by simp [f_spec])
  commutes' c := f_eq e ((mem_fixingSubgroup_iff (RingAut ℂ)).1 σ.2 _ (hK c)).symm

theorem g_apply {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {k : Fld} (hK : ∀ x : K, e x ∈ k) (σ : FixingAutomorphisms k)
    (x : AlgebraicClosure ℚ) : g e hK σ x = f e σ.1 x := rfl

def r {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {k : Fld} (hK : ∀ x : K, e x ∈ k) :
    FixingAutomorphisms k →* (AlgebraicClosure ℚ ≃ₐ[K] AlgebraicClosure ℚ) where
  toFun := g e hK
  map_one' := AlgEquiv.ext fun x => f_eq e (y := x) rfl
  map_mul' σ τ := AlgEquiv.ext fun x => by
    rw [AlgEquiv.mul_apply, g_apply, g_apply, g_apply]
    exact f_eq e (by rw [f_spec, f_spec]; rfl)

theorem r_spec {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {k : Fld} (hK : ∀ x : K, e x ∈ k) (σ : FixingAutomorphisms k)
    (x : AlgebraicClosure ℚ) : e (r e hK σ x) = σ.1 (e x) := f_spec e _ _

end AbelianUniformBounds.P.Res
