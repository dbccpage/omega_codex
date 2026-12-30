import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.CompactInduction.Defs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChainsExact
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits
namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Ch

variable {R : Type} [CommRing R]

section Rep
variable {H : Type} [Group H] (L : Subgroup H) (W : Rep.{0} R H)

def indRho : Representation R H (H ⧸ L → W) where
  toFun h :=
    { toFun := fun φ q => W.ρ h (φ (h⁻¹ • q))
      map_add' := fun φ ψ => funext fun q => map_add (W.ρ h) _ _
      map_smul' := fun r φ => funext fun q => map_smul (W.ρ h) _ _ }
  map_one' := LinearMap.ext fun φ => funext fun q => by simp
  map_mul' g h := LinearMap.ext fun φ => funext fun q => by simp [mul_smul]

@[simp] theorem indRho_apply (h : H) (φ : H ⧸ L → W) (q : H ⧸ L) : indRho L W h φ q = W.ρ h (φ (h⁻¹ • q)) := rfl

abbrev inducedModule₃ : Rep.{0} R H := Rep.of (indRho L W)

variable [Fintype (H ⧸ L)]

def sig : (H ⧸ L → W) →ₗ[R] W := ∑ q : H ⧸ L, LinearMap.proj q

theorem sig_apply (φ : H ⧸ L → W) : sig L W φ = ∑ q, φ q := by simp [sig]

theorem sig_eqv (h : H) (φ : H ⧸ L → W) : sig L W (indRho L W h φ) = W.ρ h (sig L W φ) := by
  rw [sig_apply, sig_apply, map_sum]
  simp only [indRho_apply]
  exact Fintype.sum_equiv (MulAction.toPerm h⁻¹) _ _ fun q => rfl

theorem sig_single (q : H ⧸ L) (w : W) : sig L W (Pi.single q w) = w := by
  rw [sig_apply]; simp

def kerRho : Representation R H (LinearMap.ker (sig L W)) where
  toFun h := (indRho L W h).restrict fun φ (m : φ ∈ LinearMap.ker (sig L W)) => by
    simp only [LinearMap.mem_ker] at m ⊢; rw [sig_eqv, m, map_zero]
  map_one' := LinearMap.ext fun φ => Subtype.ext (by simp)
  map_mul' g h := LinearMap.ext fun φ => Subtype.ext (by simp [LinearMap.restrict_apply])

abbrev inducedKernelModule : Rep.{0} R H := Rep.of (kerRho L W)

@[simp] theorem kerRho_apply (h : H) (φ : LinearMap.ker (sig L W)) : (kerRho L W h φ).1 = indRho L W h φ.1 := rfl

end Rep

abbrev restrictToSubgroupModule {N : ℕ} {K : Type} [Field K] [NumberField K] {J J' : Subgroup (GA K N)} (le : J' ≤ J) (W : Rep.{0} R J) : Rep.{0} R J' :=
  Rep.of (W.ρ.comp (Subgroup.inclusion le))

end ArtinAllFieldsProofs.NeatLevelResolution
