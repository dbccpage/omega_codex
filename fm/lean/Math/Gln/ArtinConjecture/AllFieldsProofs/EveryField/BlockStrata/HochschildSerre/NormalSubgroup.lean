import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.HochschildSerre.InducedChains
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.HochschildSerre.GhostLemma
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation
open CategoryTheory ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.EF.Sh

theorem NormalSubgroupHochschildSerre.isHom_pow {R C : Type} [CommRing R] [AddCommGroup C] [Module R C] [DifferentialGrading C] (f : Module.End R C) (hf : IsHom 0 f) :
    ∀ k : ℕ, IsHom 0 (f ^ k)
  | 0 => by rw [pow_zero]; exact ⟨fun _ _ m => by simpa using m, fun _ => rfl⟩
  | k + 1 => by
    rw [pow_succ]
    exact ((NormalSubgroupHochschildSerre.isHom_pow f hf k).comp hf).cast (by simp)

theorem kills_of_normal {R Γ I A : Type} [CommRing R] [Group Γ] [AddCommGroup A] [Module R A] {Φ : Sys R Γ I A}
    (v : Φ.Valid) (Δ : Subgroup Γ) (hΔ : Δ.Normal) (z : Γ) (hz : ∀ γ : Γ, γ * z * γ⁻¹ * z⁻¹ ∈ Δ) (c : R) (e L : ℕ)
    (hU : KillsBy (restrictToSubgroup Φ Δ) (conjMap Φ Δ z) c e) (hL : HBound (restrictToSubgroup Φ Δ) L) :
    Kills Φ ((1 - c) ^ (e * (L + 1))) := by
  haveI := hΔ
  obtain ⟨τ, hτ, cv⟩ := NormalSubgroupHochschildSerre.exists_cover v Δ
  have hdg := cv.up
  set F : Module.End R (restrictToSubgroup Φ Δ).Ch := conjMap Φ Δ z with hFdef
  have hF : τ (QuotientGroup.mk z) = F := hτ z
  have hcomm : ∀ g : Γ ⧸ Δ, Commute (τ g) F := by
    intro g
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective g
    rw [← hF, Commute, SemiconjBy, ← map_mul, ← map_mul]
    congr 1
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
    have := hΔ.conj_mem _ (hz γ⁻¹) z⁻¹
    have e' : z⁻¹ * (γ⁻¹ * z * γ⁻¹⁻¹ * z⁻¹) * z⁻¹⁻¹ = (γ * z)⁻¹ * (z * γ) := by group
    rwa [e'] at this
  set φ : Module.End R (restrictToSubgroup Φ Δ).Ch := (F - c • LinearMap.id) ^ e with hφdef
  have hFhom : IsHom 0 F := by rw [← hF]; exact cv.act _
  have hsub : IsHom 0 (F - c • LinearMap.id : Module.End R (restrictToSubgroup Φ Δ).Ch) := ⟨fun n x m => by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
      exact sub_mem (hFhom.deg m) (by simpa using hdg.smul_mem c m), fun x => by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, hdg.d_smul, hFhom.comm]⟩
  have hφ : IsHom 0 φ := NormalSubgroupHochschildSerre.isHom_pow _ hsub e
  have hφc : ∀ g x, φ (τ g x) = τ g (φ x) := by
    intro g x
    have h1 : Commute (τ g) (F - c • LinearMap.id) :=
      (hcomm g).sub_right ((Commute.one_right (τ g)).smul_right c)
    have h2 := (h1.pow_right e).eq
    exact (LinearMap.congr_fun h2 x).symm
  have hcorF : ∀ x, ArtinAllFields.Ch.Corestriction₄.cor Φ Δ (F x) = ArtinAllFields.Ch.Corestriction₄.cor Φ Δ x := fun x => by rw [← hF]; exact cv.inv _ x
  have hr' : ∀ k : ℕ, ∀ x, ArtinAllFields.Ch.Corestriction₄.cor Φ Δ (((F - c • LinearMap.id : Module.End R (restrictToSubgroup Φ Δ).Ch) ^ k) x) =
      (1 - c) ^ k • ArtinAllFields.Ch.Corestriction₄.cor Φ Δ x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ, Module.End.mul_apply, ih, LinearMap.sub_apply, map_sub, hcorF, LinearMap.smul_apply, LinearMap.id_apply,
        map_smul, pow_succ, mul_smul, sub_smul, one_smul]
  have hr : ∀ x, ArtinAllFields.Ch.Corestriction₄.cor Φ Δ (φ x) = (1 - c) ^ e • ArtinAllFields.Ch.Corestriction₄.cor Φ Δ x := hr' e
  have := NormalSubgroupHochschildSerre.ghost cv φ hφ hφc ((1 - c) ^ e) hr hU L hL
  intro y hy
  obtain ⟨w, hw⟩ := this y hy
  exact ⟨w, by rw [hw, ← pow_mul]⟩

end ArtinAllFieldsProofs.StrataBlockAnnihilation
