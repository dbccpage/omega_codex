import Gln.ArtinConjecture.GaloisFields.PadicGroups.SchurOrthogonality.DeltaTranslates
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitSchurOrthogonality
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.G1 WhittakerFunctionals LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.SupercuspidalFixedPlace
set_option linter.unusedSectionVars false
variable {x : LocalCorrespondence.LF} {m : ℕ}

theorem lc (D : LocalCorrespondence.Ms x) {σ₁ σ₂ : LocalCorrespondence.Irr x (m + 1)} {Λ : σ₁.V →ₗ[ℂ] ℂ} (hΛ : ArtinGalois.EllipticWhittakerLocal.IsWhittakerFunctional D.ψ σ₁ Λ)
    (h0 : Λ ≠ 0) {l l' : ℕ} {e e' : σ₁.V} (he : IsKirillovDeltaVector D.ψ Λ l e) (he' : IsKirillovDeltaVector D.ψ Λ l' e') {v : x.G m}
    (hv : UniT v) (hL0 : ∀ k ∈ CongruenceSubgroupFamily x m l, v⁻¹ * k * v ∈ CongruenceSubgroupFamily x m 0)
    (hL' : ∀ k ∈ CongruenceSubgroupFamily x m l', v * k * v⁻¹ ∈ CongruenceSubgroupFamily x m l) :
    ∃ N : ℂ, ∀ β : σ₁.V →ₗ[ℂ] σ₂.V →ₗ[ℂ] ℂ, IsBlockDiagInvariantForm β → ∀ b : σ₂.V,
      (∀ k ∈ CongruenceSubgroupFamily x m l, σ₂.π (dG (v⁻¹ * k * v)) b = b) →
      β (σ₁.π (dG v⁻¹) e) b = N * (D.ψ (supA v.val) : ℂ)⁻¹ * β e' b := by
  classical
  have kc : ∀ h, kf Λ (σ₁.π (dG v⁻¹) e) h = kf Λ e (h * v⁻¹) := fun h => kf_pi Λ e v⁻¹ h
  obtain ⟨R, n, hR, hc⟩ := gd0 D hΛ h0 he' (c := σ₁.π (dG v⁻¹) e)
    (fun h hh => by
      rw [kc] at hh
      obtain ⟨w, k, hw, hk, e1⟩ := he.2 _ hh
      exact ⟨w * v, v⁻¹ * k * v, hw.mul hv, hL0 k hk, by
        have : h = h * v⁻¹ * v := by group
        rw [this, e1]; group⟩)
    (fun h k hk => by
      rw [kc, kc]
      have : h * k * v⁻¹ = h * v⁻¹ * (v * k * v⁻¹) := by group
      rw [this, kirillovFunction_deltaVector_mul_right he _ (hL' k hk)])
  refine ⟨∑ t ∈ R, (if kf Λ (σ₁.π (dG v⁻¹) e) t = 0 then 0 else 1) / n t, fun β hβ b hb => ?_⟩
  rw [form_exp hβ hc b, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t ht => ?_
  by_cases hz : kf Λ (σ₁.π (dG v⁻¹) e) t = 0
  · rw [hz, if_pos rfl]; ring
  rw [if_neg hz]
  have hz' := hz
  rw [kc] at hz'
  obtain ⟨w, k, hw, hk, e1⟩ := he.2 _ hz'
  have hkt : kf Λ (σ₁.π (dG v⁻¹) e) t = D.ψ (supA w.val) := by rw [kc, e1, he.1 _ _ hw hk]
  have ht0 : t = (w * v) * (v⁻¹ * k * v) := by
    have : t = t * v⁻¹ * v := by group
    rw [this, e1]; group
  have hw0 : w * v ∈ CongruenceSubgroupFamily x m 0 := by
    have : w * v = t * (v⁻¹ * k * v)⁻¹ := by rw [ht0]; group
    rw [this]; exact mul_mem (hR t ht) (inv_mem (hL0 k hk))
  have hb' : σ₂.π (dG t) b = σ₂.π (dG (w * v)) b := by
    rw [ht0, map_mul, map_mul, Module.End.mul_apply, hb k hk]
  rw [hb', ← hβ.move, unipotent_apply_deltaVector_eq_smul D hΛ h0 he' (hw.mul hv) hw0, map_smul, LinearMap.smul_apply, smul_eq_mul, hkt,
    superdiagonalSum_mul hw hv, AddChar.map_add_eq_mul, Circle.coe_mul, mul_inv]
  have hw1 : (D.ψ (supA w.val) : ℂ) * (D.ψ (supA w.val) : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (psi_ne _ _)
  linear_combination (1 / n t * (D.ψ (supA v.val) : ℂ)⁻¹ * β e' b) * hw1

end ArtinGaloisProofs.SplitSchurOrthogonality
