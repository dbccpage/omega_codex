import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityCover.GaloisCoverDefs
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityPrimePower.GeometricConjugacy

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

theorem pow_mem_geometricGroupOfSubfield {K : Type} [Field K] {p : ℕ} {σ : GK K} (hσ : σ ∈ GeometricGroupOfSubfield (constantExtensionSubfield p K)) :
    ∀ k : ℕ, σ ^ k ∈ GeometricGroupOfSubfield (constantExtensionSubfield p K)
  | 0 => fun z _ => by rw [pow_zero]; rfl
  | k + 1 => by rw [pow_succ']; exact mul_mem_geometricGroupOfSubfield hσ (pow_mem_geometricGroupOfSubfield hσ k)

theorem separableCoverHilbertNinety_holds : SeparableCoverHilbertNinety := by
  intro l p _ hp hlp ka K _ _ _ _ _ hK et het hin he N hN
  letI := characterCoverAlgebra hN.1.1
  intro σ hσ hgen z hz
  obtain ⟨hfd, hgal, hres⟩ := hN.2 hN.1.1
  haveI := hfd
  haveI := hgal
  have halg : ∀ c : constantExtensionSubfield p K, ((algebraMap (constantExtensionSubfield p K) N c : N) : Cl K) = (c : Cl K) := fun c => by
    show ((Subfield.inclusion hN.1.1 c : N) : Cl K) = (c : Cl K)
    unfold Subfield.inclusion
    rw [RingHom.codRestrict_apply]
    rfl
  let gr : N ≃+* N :=
    { toFun := fun w => ⟨σ (w : Cl K), hN.1.2.1 σ w w.2⟩
      invFun := fun w => ⟨σ.symm (w : Cl K), hN.1.2.1 σ.symm w w.2⟩
      left_inv := fun w => Subtype.ext (σ.symm_apply_apply (w : Cl K))
      right_inv := fun w => Subtype.ext (σ.apply_symm_apply (w : Cl K))
      map_mul' := fun a b => Subtype.ext (map_mul σ (a : Cl K) (b : Cl K))
      map_add' := fun a b => Subtype.ext (map_add σ (a : Cl K) (b : Cl K)) }
  have hgr : ∀ w : N, ((gr w : N) : Cl K) = σ (w : Cl K) := fun w => rfl
  let g : N ≃ₐ[constantExtensionSubfield p K] N := AlgEquiv.ofRingEquiv (f := gr) (fun c => by
    apply Subtype.ext; rw [hgr, halg]; exact hσ _ c.2)
  have hg' : ∀ w : N, ((g w : N) : Cl K) = σ (w : Cl K) := fun w => rfl
  have hgk : ∀ k : ℕ, ∀ w : N, (((g ^ k) w : N) : Cl K) = (σ ^ k) (w : Cl K) := by
    intro k
    induction k with
    | zero => intro w; simp
    | succ k ih =>
      intro w
      rw [pow_succ', AlgEquiv.mul_apply, pow_succ', AlgEquiv.mul_apply, hg', ih]
  have hgen' : ∀ τ : N ≃ₐ[constantExtensionSubfield p K] N, τ ∈ Subgroup.zpowers g := by
    intro τ
    obtain ⟨s, hs, hsτ⟩ := hres τ
    obtain ⟨k, hk⟩ := hgen s hs
    have htgeo : (σ ^ k)⁻¹ * s ∈ GeometricGroupOfSubfield (constantExtensionSubfield p K) :=
      mul_mem_geometricGroupOfSubfield (inv_mem_geometricGroupOfSubfield (pow_mem_geometricGroupOfSubfield hσ k)) hs
    have ht1 : et ((σ ^ k)⁻¹ * s) = 1 := by
      rw [map_mul, map_inv, map_pow, hk, inv_mul_cancel]
    have hfix := (hN.1.2.2.1 _ htgeo).2 ht1
    refine Subgroup.mem_zpowers_iff.2 ⟨k, ?_⟩
    rw [zpow_natCast]
    ext w
    rw [hgk, hsτ]
    have h1 := hfix (w : Cl K) w.2
    have h2 := congrArg (σ ^ k) h1
    rw [← AlgEquiv.mul_apply, mul_inv_cancel_left] at h2
    exact h2.symm
  haveI : IsCyclic (N ≃ₐ[constantExtensionSubfield p K] N) := ⟨⟨g, hgen'⟩⟩
  obtain ⟨y, hy⟩ := groupCohomology.exists_div_of_norm_eq_one hgen' hz
  have hy0 : (y : N) ≠ 0 := y.ne_zero
  refine ⟨((y : N))⁻¹, inv_ne_zero hy0, ?_⟩
  have e : z * (y : N)⁻¹ = g ((y : N)⁻¹) := by
    rw [← hy, map_inv₀, div_mul_eq_mul_div, mul_inv_cancel₀ hy0, one_div]
  have h3 := congrArg (fun w : N => (w : Cl K)) e
  simp only [MulMemClass.coe_mul] at h3
  rw [hg'] at h3
  exact h3

end FunctionFieldLFunctionRoots
end G
end PadicSections
