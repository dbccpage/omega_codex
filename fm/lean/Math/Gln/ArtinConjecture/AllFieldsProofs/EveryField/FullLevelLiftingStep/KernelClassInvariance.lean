import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.CocycleZeros
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.OrderLiftingStep
open ArtinSoluble ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal ArtinAllFieldsProofs.EventuallyFullOrder

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ} {M₁ M₂ : Subgroup (𝔾 p)} {Z : Set (Place p)} {R : Type}
  [CommRing R] [CA.IsCNL R] {𝒜 : Subalgebra R (Mat n R)} {𝔟 : Ideal R} {𝔠 : Place p → Ideal R} {c x : 𝔾 p → Mat n R}
  {σ : Type} {v : σ → Place p} {e : σ → Mat n R}

theorem Hyp.smul_mem_maximalIdeal_mul_smul_of_mem_smul (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) {b : R} (hb : b ∈ 𝔟) {z : Mat n R}
    (hz : z ∈ 𝔟 • 𝒜.toSubmodule) : b • z ∈ (IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule := by
  have h1 : b • z ∈ 𝔟 • 𝔟 • 𝒜.toSubmodule := Submodule.smul_mem_smul hb hz
  rw [← Submodule.mul_smul] at h1
  exact Submodule.smul_mono_left (Ideal.mul_mono_left H.b_le) h1

theorem smul_mem_mul_smul_of_mem_maximalIdeal_smul {b : R} (hb : b ∈ 𝔟) {z : Mat n R}
    (hz : z ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule) :
    b • z ∈ (IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule := by
  have h1 : b • z ∈ 𝔟 • IsLocalRing.maximalIdeal R • 𝒜.toSubmodule := Submodule.smul_mem_smul hb hz
  rwa [← Submodule.mul_smul, mul_comm] at h1

theorem Hyp.kills_frob (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) {b : R} (hb : b ∈ 𝔟) (γ φ : D.k.toSubgroup)
    (hφ : (φ : 𝔾 p) ∈ D.Γ) (hψ : ((γ * φ * γ⁻¹ : D.k.toSubgroup) : 𝔾 p) ∈ D.Γ)
    (m1 : b • x ((γ * φ * γ⁻¹ : D.k.toSubgroup) : 𝔾 p) ∈ IdealSmulOrder 𝒜 𝔟) (m2 : b • x (φ : 𝔾 p) ∈ IdealSmulOrder 𝒜 𝔟) :
    H.rep γ⁻¹ (Submodule.Quotient.mk ⟨_, m1⟩ : Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R)) =
      Submodule.Quotient.mk ⟨_, m2⟩ := by
  rw [H.rep_apply]
  refine (Submodule.Quotient.eq _).2 ?_
  set A := x ((γ⁻¹ : D.k.toSubgroup) : 𝔾 p)
  set P := x ((γ * φ * γ⁻¹ : D.k.toSubgroup) : 𝔾 p)
  set Φ := x (φ : 𝔾 p)
  show A * (b • P) * A⁻¹ - b • Φ ∈ (IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule
  obtain ⟨f1, hf1, e1⟩ := H.hx.mul _ (γ⁻¹).2 _ (γ * φ * γ⁻¹).2
  obtain ⟨f2, hf2, e2⟩ := H.hx.mul _ φ.2 _ (γ⁻¹).2
  have eg : ((γ⁻¹ : D.k.toSubgroup) : 𝔾 p) * ((γ * φ * γ⁻¹ : D.k.toSubgroup) : 𝔾 p) =
      (φ : 𝔾 p) * ((γ⁻¹ : D.k.toSubgroup) : 𝔾 p) := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, inv_mul_cancel_left]
  rw [eg, e2] at e1
  have hd : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ (H.det_x (γ⁻¹).2)
  have e3 : A * P * A⁻¹ + f1 * (A * P * A⁻¹) = Φ + f2 * Φ := by
    calc A * P * A⁻¹ + f1 * (A * P * A⁻¹) = ((1 + f1) * (A * P)) * A⁻¹ := by noncomm_ring
      _ = ((1 + f2) * (Φ * A)) * A⁻¹ := by rw [← e1]
      _ = (1 + f2) * Φ * (A * A⁻¹) := by simp only [mul_assoc]
      _ = Φ + f2 * Φ := by rw [hd, mul_one, add_mul, one_mul]
  have e4 : A * (b • P) * A⁻¹ - b • Φ = b • (f2 * Φ - f1 * (A * P * A⁻¹)) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
    congr 1
    calc A * P * A⁻¹ - Φ = (A * P * A⁻¹ + f1 * (A * P * A⁻¹)) - Φ - f1 * (A * P * A⁻¹) := by abel
      _ = (Φ + f2 * Φ) - Φ - f1 * (A * P * A⁻¹) := by rw [e3]
      _ = f2 * Φ - f1 * (A * P * A⁻¹) := by abel
  rw [e4]
  have hAP : A * P * A⁻¹ ∈ 𝒜 := (H.nrm_x (γ⁻¹).2).2 P (H.hx.memΓ _ hψ)
  exact H.smul_mem_maximalIdeal_mul_smul_of_mem_smul hb (sub_mem (mul_mem_smul_left hf2 (H.hx.memΓ _ hφ)) (mul_mem_smul_left hf1 hAP))

variable [Finite (IsLocalRing.ResidueField R)]

theorem Hyp.kills_shift (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) {b : R} (hb : b ∈ 𝔟) (g h ψ : D.k.toSubgroup)
    (eψ : g * h = ψ) (hg : (g : 𝔾 p) ∈ D.Γ) (hM : (h : 𝔾 p) ∈ M₂) (hh : (h : 𝔾 p) ∈ D.Γ)
    (m1 : b • x (ψ : 𝔾 p) ∈ IdealSmulOrder 𝒜 𝔟) (m2 : b • x (g : 𝔾 p) ∈ IdealSmulOrder 𝒜 𝔟) :
    (Submodule.Quotient.mk ⟨_, m1⟩ : Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R)) = Submodule.Quotient.mk ⟨_, m2⟩ := by
  subst eψ
  refine (Submodule.Quotient.eq _).2 ?_
  show b • x ((g * h : D.k.toSubgroup) : 𝔾 p) - b • x (g : 𝔾 p) ∈ (IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule
  obtain ⟨f, hf, e1⟩ := H.hx.mul g g.2 h h.2
  obtain ⟨f', hf', e2⟩ := H.x_M₂ hM hh
  have hX : x (g : 𝔾 p) ∈ 𝒜 := H.hx.memΓ g hg
  have e3 : x ((g * h : D.k.toSubgroup) : 𝔾 p) - x (g : 𝔾 p) =
      f * (x (g : 𝔾 p) * (1 + f')) + x (g : 𝔾 p) * f' := by
    rw [Subgroup.coe_mul, e1, e2]; noncomm_ring
  rw [← smul_sub, e3, smul_add]
  refine add_mem (H.smul_mem_maximalIdeal_mul_smul_of_mem_smul hb (mul_mem_smul_left hf (𝒜.mul_mem hX (𝒜.add_mem 𝒜.one_mem (mem_A_of_smul hf')))))
    (smul_mem_mul_smul_of_mem_maximalIdeal_smul hb (mul_mem_smul_right hX hf'))

end ArtinAllFieldsProofs.OrderLiftingStep
