import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.MovingPlaceInertia
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.TrivialAction
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.ConjugationActionSmooth
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.OrderLiftingStep
open ArtinSoluble ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal ArtinAllFieldsProofs.EventuallyFullOrder

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ} {M₁ M₂ : Subgroup (𝔾 p)} {Z : Set (Place p)} {R : Type}
  [CommRing R] [CA.IsCNL R] {𝒜 : Subalgebra R (Mat n R)} {𝔟 : Ideal R} {𝔠 : Place p → Ideal R} {c x : 𝔾 p → Mat n R}
  {σ : Type} {v : σ → Place p} {e : σ → Mat n R}

theorem Hyp.rep_M₁ [Finite (IsLocalRing.ResidueField R)] (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) (g : D.k.toSubgroup)
    (hg : (g : 𝔾 p) ∈ M₁) : H.rep g = LinearMap.id := by
  have hgk : (g : 𝔾 p) ∈ D.k := g.2
  have hT : Tr 𝒜 (x g) := by
    refine H.act_triv x x (fun g hg a ha => (H.nrm_x (Setting.L_le_k D hg)).2 a ha)
      (fun g hg h hh => H.conj_mul (Setting.L_le_k D hg) (Setting.L_le_k D hh)) ?_
      (fun g hg => H.tr_pow g hg) (fun w hw g hg hgL => H.tr_unr w hw g hg hgL) g hg
    obtain ⟨U, hU⟩ := H.exists_open_tr
    refine ⟨U, fun g hg u hu huL a ha => ?_⟩
    have hgk' : g ∈ D.k := Setting.L_le_k D hg
    have huk : u ∈ D.k := Setting.L_le_k D huL
    have h1 := H.conj_mul hgk' huk a ha
    have h2 := conj_mem_smul (H.nrm_x hgk') (hU u hu huk a ha)
    have e : x (g * u) * a * (x (g * u))⁻¹ - x g * a * (x g)⁻¹ =
        (x (g * u) * a * (x (g * u))⁻¹ - x g * (x u * a * (x u)⁻¹) * (x g)⁻¹) +
          x g * (x u * a * (x u)⁻¹ - a) * (x g)⁻¹ := by noncomm_ring
    rw [e]; exact add_mem h1 h2
  have key : ∀ y ∈ 𝔟 • 𝒜.toSubmodule,
      x g * y * (x g)⁻¹ - y ∈ (IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule := by
    intro y hy
    refine Submodule.smul_induction_on hy (fun r hr a ha => ?_) (fun y₁ y₂ h₁ h₂ => ?_)
    · have e : x g * (r • a) * (x g)⁻¹ - r • a = r • (x g * a * (x g)⁻¹ - a) := by
        rw [mul_smul_comm, smul_mul_assoc, smul_sub]
      rw [e, show IsLocalRing.maximalIdeal R * 𝔟 = 𝔟 * IsLocalRing.maximalIdeal R from mul_comm _ _,
        Submodule.mul_smul]
      exact Submodule.smul_mem_smul hr (hT a ha)
    · have e : x g * (y₁ + y₂) * (x g)⁻¹ - (y₁ + y₂) =
          (x g * y₁ * (x g)⁻¹ - y₁) + (x g * y₂ * (x g)⁻¹ - y₂) := by
        rw [mul_add, add_mul]; abel
      rw [e]; exact add_mem h₁ h₂
  refine Submodule.linearMap_qext _ (LinearMap.ext fun m => ?_)
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, LinearMap.id_comp]
  rw [H.rep_apply]
  refine (Submodule.Quotient.eq _).2 ?_
  simp only [Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub]
  exact key m m.2

end ArtinAllFieldsProofs.OrderLiftingStep
