import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoverPairing.EigenformProjection
import Gln.AnabelianGeometry.Foundations.Curves.CoverPairing.SemilinearSurjective
import Gln.AnabelianGeometry.Foundations.Curves.CoverPairing.Part03

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

namespace CharacterProjectorCartier

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

def CharacterIsotypicProjector {Cm : Cv k Ω} {G : Type} [CommGroup G] [Fintype G] (ρ : G →* (Cm.F ≃ₐ[Ω] Cm.F)) (ψ : G →* Ωˣ) :
    Cm.F →ₗ[Ω] Cm.F :=
  ((Fintype.card G : Ω)⁻¹) • ∑ g : G, (((ψ g)⁻¹ : Ωˣ) : Ω) • (ρ g).toLinearMap

theorem isotypicProjector_apply {Cm : Cv k Ω} {G : Type} [CommGroup G] [Fintype G] (ρ : G →* (Cm.F ≃ₐ[Ω] Cm.F))
    (ψ : G →* Ωˣ) (x : Cm.F) :
    CharacterIsotypicProjector ρ ψ x = ((Fintype.card G : Ω)⁻¹) • ∑ g : G, (((ψ g)⁻¹ : Ωˣ) : Ω) • ρ g x := by
  simp [CharacterIsotypicProjector, LinearMap.sum_apply]

theorem isCharacterEigenvector_isotypicProjector {Cm : Cv k Ω} {G : Type} [CommGroup G] [Fintype G] (ρ : G →* (Cm.F ≃ₐ[Ω] Cm.F))
    (ψ : G →* Ωˣ) (x : Cm.F) : IsCharacterEigenvector ρ ψ (CharacterIsotypicProjector ρ ψ x) := by
  intro g
  rw [isotypicProjector_apply, map_smul, CharacterProjectionEigenfunction.isCharacterEigenvector_sum ρ ψ x g, smul_comm]

theorem pj_eq_self_of_eg {Cm : Cv k Ω} {G : Type} [CommGroup G] [Fintype G] (ρ : G →* (Cm.F ≃ₐ[Ω] Cm.F))
    (ψ : G →* Ωˣ) (hG : ((Fintype.card G : ℕ) : Ω) ≠ 0) (x : Cm.F) (hx : IsCharacterEigenvector ρ ψ x) : CharacterIsotypicProjector ρ ψ x = x := by
  rw [isotypicProjector_apply]
  have : ∑ g : G, (((ψ g)⁻¹ : Ωˣ) : Ω) • ρ g x = (Fintype.card G : Ω) • x := by
    have h1 : ∀ g, (((ψ g)⁻¹ : Ωˣ) : Ω) * ((ψ g : Ωˣ) : Ω) = 1 := fun g => by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hx' : ∀ g, ρ g x = ((ψ g : Ωˣ) : Ω) • x := hx
    simp_rw [hx', smul_smul, h1, one_smul]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul Ω]
  rw [this, smul_smul, inv_mul_cancel₀ hG, one_smul]

theorem isotypicProjector_mem {Cm : Cv k Ω} {G : Type} [CommGroup G] [Fintype G] (ρ : G →* (Cm.F ≃ₐ[Ω] Cm.F))
    (ψ : G →* Ωˣ) (S : Submodule Ω Cm.F) (hS : ∀ g, ∀ x ∈ S, ρ g x ∈ S) (x : Cm.F) (hx : x ∈ S) :
    CharacterIsotypicProjector ρ ψ x ∈ S := by
  rw [isotypicProjector_apply]
  exact S.smul_mem _ (S.sum_mem fun g _ => S.smul_mem _ (hS g x hx))


theorem iterate_cartier_pj_comm {Cm : Cv k Ω} (Δm : CoordinateDerivation₂ Cm) (p : ℕ) [CharP Ω p] (hp : p.Prime) {G : Type} [CommGroup G]
    [Fintype G] (ρ : G →* (Cm.F ≃ₐ[Ω] Cm.F)) (ψ : G →* Ωˣ)
    (hadd : ∀ h h' : Cm.F, Δm.CartierOperator p (h + h') = Δm.CartierOperator p h + Δm.CartierOperator p h')
    (hfp : ∀ f h : Cm.F, Δm.CartierOperator p (f ^ p * h) = f * Δm.CartierOperator p h)
    (hc : ∀ g (h : Cm.F), Δm.CartierOperator p (ρ g h) = ρ g (Δm.CartierOperator p h)) (N : ℕ) (hψN : ψ ^ (p ^ N) = ψ)
    (x : Cm.F) : (Δm.CartierOperator p)^[N] (CharacterIsotypicProjector ρ ψ x) = CharacterIsotypicProjector ρ ψ ((Δm.CartierOperator p)^[N] x) := by
  rw [isotypicProjector_apply, isotypicProjector_apply, Finset.smul_sum, Finset.smul_sum]
  rw [← CartierIterateAdditive.cartierIterateAddHom_apply Δm p hadd N, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [CartierIterateAdditive.cartierIterateAddHom_apply, smul_smul, smul_smul]
  have hμ : ((Fintype.card G : Ω)⁻¹ * (((ψ g)⁻¹ : Ωˣ) : Ω)) ^ p ^ N =
      (Fintype.card G : Ω)⁻¹ * (((ψ g)⁻¹ : Ωˣ) : Ω) := by
    rw [mul_pow, CartierIterateAdditive.frob_fix hp N _ ⟨0, Fintype.card G, Or.inr rfl⟩]
    congr 1
    rw [← Units.val_pow_eq_pow_val, inv_pow, ← MonoidHom.pow_apply, hψN]
  conv_lhs => rw [← hμ]
  rw [CartierIterateAdditive.cartier_iterate_pow_smul Δm p hfp N, CartierIterateAdditive.cartier_iterate_comm Δm p ρ hc N]

theorem ks_sum_smul_mul_eq_sum_mul {Cm : Cv k Ω} {G : Type} [CommGroup G] [Fintype G] (ρ : G →* (Cm.F ≃ₐ[Ω] Cm.F))
    (S : Submodule Ω Cm.F) (ks : Cm.F → Ω)
    (hlin : ∀ q ∈ S, ∀ q' ∈ S, ∀ a : Ω, ks (a • q + q') = a * ks q + ks q')
    (hinv : ∀ g, ∀ q ∈ S, ks (ρ g q) = ks q) (c : G →* Ωˣ) (u v : Cm.F) (hv : IsCharacterEigenvector ρ c v)
    (h1 : ∀ g, ρ g u * v ∈ S) (h2 : u * v ∈ S) (μ : G → Ω) :
    ks ((∑ g : G, μ g • ρ g u) * v) = (∑ g : G, μ g * (((c g)⁻¹ : Ωˣ) : Ω)) * ks (u * v) := by
  rw [Finset.sum_mul]
  simp_rw [smul_mul_assoc]
  rw [SemilinearSurjectivity.map_sum_of_linear_on S ks hlin _ _ (fun g _ => S.smul_mem _ (h1 g)), Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [SemilinearSurjectivity.map_smul_of_linear_on S ks hlin (h1 g), mul_assoc]
  congr 1
  have hv' : ρ g⁻¹ v = (((c g)⁻¹ : Ωˣ) : Ω) • v := by rw [hv, map_inv]
  have e1 : ρ g u * v = ρ g (u * ρ g⁻¹ v) := by
    rw [map_mul, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply]
  have h3 : u * ρ g⁻¹ v ∈ S := by rw [hv', mul_smul_comm]; exact S.smul_mem _ h2
  rw [e1, hinv g _ h3, hv', mul_smul_comm, SemilinearSurjectivity.map_smul_of_linear_on S ks hlin h2]

end CharacterProjectorCartier

end PadicSections.G.Mv
