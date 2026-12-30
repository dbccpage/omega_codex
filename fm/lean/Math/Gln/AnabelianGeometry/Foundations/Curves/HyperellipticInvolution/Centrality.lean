import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.HyperellipticInvolution.PrimeStatement
import Gln.AnabelianGeometry.Foundations.Curves.HyperellipticInvolution.EffectiveRepresentative
import Gln.AnabelianGeometry.Foundations.Curves.HyperellipticInvolution.DegreeTwoSeparable
import Gln.AnabelianGeometry.Foundations.Curves.HyperellipticInvolution.QuadraticGaloisGroup
import Gln.AnabelianGeometry.Foundations.Curves.HyperellipticInvolution.NegationOnPicard

noncomputable section

open Classical

namespace PadicSections.G.Mv

namespace CentralHyperellipticInvolution

open B CastelnuovoDegreeLemmas

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem central {φ : F} (hmem : ∀ σ : F ≃ₐ[k] F, σ φ ∈ IntermediateField.adjoin k {φ})
    (ω₀ : F ≃ₐ[IntermediateField.adjoin k {φ}] F) (hω1 : ω₀ ≠ 1)
    (hall : ∀ τ : F ≃ₐ[IntermediateField.adjoin k {φ}] F, τ = 1 ∨ τ = ω₀) (σ : F ≃ₐ[k] F) :
    σ.trans (ω₀.restrictScalars k) = (ω₀.restrictScalars k).trans σ := by
  have hmap : (IntermediateField.adjoin k {φ}).map σ.toAlgHom ≤ IntermediateField.adjoin k {φ} := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    exact IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 (hmem σ))
  have hσK : ∀ y ∈ IntermediateField.adjoin k {φ}, σ y ∈ IntermediateField.adjoin k {φ} := fun y hy => hmap ⟨y, hy, rfl⟩
  let τ : F ≃ₐ[IntermediateField.adjoin k {φ}] F := AlgEquiv.ofRingEquiv
    (f := σ.toRingEquiv.trans (ω₀.toRingEquiv.trans σ.symm.toRingEquiv)) (fun r => by
      change σ.symm (ω₀ (σ r)) = r
      have h1 : ω₀ (σ r) = σ r := ω₀.commutes (⟨σ r, hσK r r.2⟩ : IntermediateField.adjoin k {φ})
      rw [h1]
      exact σ.symm_apply_apply r)
  have hτ : ∀ x, τ x = σ.symm (ω₀ (σ x)) := fun x => rfl
  rcases hall τ with h | h
  · exfalso
    apply hω1
    ext y
    have := DFunLike.congr_fun h (σ.symm y)
    rw [hτ, σ.apply_symm_apply] at this
    change σ.symm (ω₀ y) = σ.symm y at this
    exact σ.symm.injective this
  · ext x
    have := DFunLike.congr_fun h x
    rw [hτ] at this
    change ω₀ (σ x) = σ (ω₀ x)
    rw [← this, σ.apply_symm_apply]

theorem involutionExistsPrime_of_castelnuovo (hP : PuP) (hM : MCa) : HyperellipticInvolutionPush.HyperellipticInvolutionExistsPrime := by
  intro l _ k F _ _ _ hk hF g hg h2 D hD hL
  have : IsAlgClosed k := hk
  obtain ⟨D', hD0, hdeg, hfr⟩ := EffectiveRepresentative.eff hF hg D (by omega)
  have : FiniteDimensional k (LSp D') := (hg.1 D').1
  obtain ⟨φ, hφD, hφ⟩ := PoleDegreeBound.exists_transcendental_of_two_le_finrank_riemannRochSpace hF D' (hfr ▸ hL)
  obtain ⟨hfd, hle⟩ := PoleDegreeBound.deg_bound hF hD0 hφD hφ
  obtain ⟨-, hge⟩ := PoleDegreeBound.two_le hM hF hg (by omega) hφ
  set K := IntermediateField.adjoin k {φ}
  have h2' : Module.finrank K F = 2 := by
    rw [hdeg, hD] at hle
    omega
  have : Algebra.IsSeparable K F := SquaringSeparability.sep hM hF hg (by omega) hφ h2'
  obtain ⟨ω₀, hω1, hω2, hall, hfix0⟩ := QuadraticGalois.exists_involution_of_quadratic h2'
  have hmem : ∀ σ : F ≃ₐ[k] F, σ φ ∈ K := fun σ =>
    DivisorPushforward₂.mem_of_aut hM hF hg h2 hD0 (hdeg.trans hD) hφD hφ σ
  refine ⟨ω₀.restrictScalars k, central hmem ω₀ hω1 hall, ?_⟩
  have hfix : ∀ x : F, (ω₀.restrictScalars k) x = x ↔ x ∈ K := by
    intro x
    constructor
    · intro h
      obtain ⟨r, hr⟩ := hfix0 x h
      rw [← hr]
      exact r.2
    · intro h
      exact ω₀.commutes (⟨x, h⟩ : K)
  have hne : ω₀.restrictScalars k ≠ 1 := by
    intro h
    apply hω1
    ext x
    exact DFunLike.congr_fun h x
  have hsq : ω₀.restrictScalars k * ω₀.restrictScalars k = 1 := by
    ext x
    exact DFunLike.congr_fun hω2 x
  exact fun x hx => InvolutionNegatesClasses.neg hP hM hF l hφ _ hne hsq hfix x hx

end CentralHyperellipticInvolution

end PadicSections.G.Mv
