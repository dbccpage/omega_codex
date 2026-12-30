import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.ResidualTrivialityGroupLemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.OrderLiftingStep
open ArtinSoluble ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal ArtinAllFieldsProofs.EventuallyFullOrder
open Topology Filter

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ} {M₁ M₂ : Subgroup (𝔾 p)} {Z : Set (Place p)} {R : Type}
  [CommRing R] [CA.IsCNL R] {𝒜 : Subalgebra R (Mat n R)} {𝔟 : Ideal R} {𝔠 : Place p → Ideal R} {c x : 𝔾 p → Mat n R}
  {σ : Type} {v : σ → Place p} {e : σ → Mat n R}

theorem one_add_mul_one_add_sub_one_mem_smul {n : ℕ} {R : Type} [CommRing R] {𝒜 : Subalgebra R (Mat n R)} {I : Ideal R}
    {a b : Mat n R} (ha : a ∈ I • 𝒜.toSubmodule) (hb : b ∈ I • 𝒜.toSubmodule) :
    (1 + a) * (1 + b) - 1 ∈ I • 𝒜.toSubmodule := by
  have e1 : (1 + a) * (1 + b) - 1 = a + b + a * b := by noncomm_ring
  rw [e1]
  exact add_mem (add_mem ha hb) (mul_mem_smul_left ha (mem_A_of_smul hb))

def Hyp.congruenceSubgroupModMax (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) : Subgroup (𝔾 p) where
  carrier := {g | g ∈ D.Γ ∧ x g - 1 ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule}
  one_mem' := by
    obtain ⟨f, hf, h⟩ := H.exists_solution_one_eq_one_add
    exact ⟨one_mem _, by rw [h, add_sub_cancel_left]; exact H.mem_maximalIdeal_smul_of_mem_smul hf⟩
  mul_mem' := by
    rintro g h ⟨hg, hg'⟩ ⟨hh, hh'⟩
    refine ⟨mul_mem hg hh, ?_⟩
    obtain ⟨f, hf, e1⟩ := H.hx.mul g (mem_baseSubgroup_of_mem_levelZero D hg.1) h (mem_baseSubgroup_of_mem_levelZero D hh.1)
    have e2 : x (g * h) - 1 = (1 + f) * (1 + ((1 + (x g - 1)) * (1 + (x h - 1)) - 1)) - 1 := by
      rw [e1]; noncomm_ring
    rw [e2]
    exact one_add_mul_one_add_sub_one_mem_smul (H.mem_maximalIdeal_smul_of_mem_smul hf) (one_add_mul_one_add_sub_one_mem_smul hg' hh')
  inv_mem' := by
    rintro g ⟨hg, hg'⟩
    refine ⟨inv_mem hg, ?_⟩
    obtain ⟨f, hf, e1⟩ := H.hx.mul g (mem_baseSubgroup_of_mem_levelZero D hg.1) g⁻¹ (mem_baseSubgroup_of_mem_levelZero D (inv_mem hg).1)
    obtain ⟨f₀, hf₀, e0⟩ := H.exists_solution_one_eq_one_add
    rw [mul_inv_cancel, e0] at e1
    have hy : x g⁻¹ ∈ 𝒜 := H.hx.memΓ _ (inv_mem hg)
    have e2 : x g⁻¹ - 1 = f₀ - ((1 + f) * (1 + (x g - 1)) - 1) * x g⁻¹ := by
      have e3 : (1 + f) * (x g * x g⁻¹) = (1 + f) * (1 + (x g - 1)) * x g⁻¹ := by noncomm_ring
      rw [e3] at e1
      have e4 : f₀ = (1 + f) * (1 + (x g - 1)) * x g⁻¹ - 1 := by rw [← e1]; abel
      rw [e4]; noncomm_ring
    rw [e2]
    exact sub_mem (H.mem_maximalIdeal_smul_of_mem_smul hf₀) (mul_mem_smul_left (one_add_mul_one_add_sub_one_mem_smul (H.mem_maximalIdeal_smul_of_mem_smul hf) hg') hy)

theorem Hyp.congruenceSubgroupModMax_isClosed (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) {N : ℕ}
    (hAR : ∀ a ∈ 𝒜, a ∈ IsLocalRing.maximalIdeal R ^ N • (⊤ : Submodule R (Mat n R)) →
      a ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule) :
    IsClosed (H.congruenceSubgroupModMax : Set (𝔾 p)) := by
  obtain ⟨U, hU⟩ := H.x_unif N
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal] at hU
  refine isClosed_of_closure_subset fun g hg => ?_
  have hgΓ : g ∈ D.Γ := (isClosed_setting_gamma D).closure_subset (closure_mono (fun h hh => hh.1) hg)
  have hgk : g ∈ D.k := mem_baseSubgroup_of_mem_levelZero D hgΓ.1
  obtain ⟨_, ⟨u, hu, rfl⟩, hh⟩ := mem_closure_iff.1 hg _ (isOpenMap_mul_left g _ U.isOpen) ⟨1, one_mem U, mul_one g⟩
  have huΓ : u ∈ D.Γ := by simpa using mul_mem (inv_mem hgΓ) hh.1
  have h1 := hU ⟨g, hgk⟩ ⟨u, mem_baseSubgroup_of_mem_levelZero D huΓ.1⟩ hu
  have h2 : x (g * u) - x g ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule :=
    hAR _ (sub_mem (H.hx.memΓ _ hh.1) (H.hx.memΓ _ hgΓ)) h1
  refine ⟨hgΓ, ?_⟩
  have e : x g - 1 = (x (g * u) - 1) - (x (g * u) - x g) := by abel
  rw [e]
  exact sub_mem hh.2 h2

theorem Hyp.solution_sub_one_mem_of_mem_inertia (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) {N : ℕ}
    (hAR : ∀ a ∈ 𝒜, a ∈ IsLocalRing.maximalIdeal R ^ N • (⊤ : Submodule R (Mat n R)) →
      a ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule)
    {w : Place p} (hw : w ∈ Z) (hwp : w ∉ pPlaces p) {g : 𝔾 p} (hg : g ∈ w.I) (hgk : g ∈ D.k) :
    x g - 1 ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule := by
  obtain ⟨hm, hD⟩ := (H.hZA w hw).resolve_left hwp
  obtain ⟨q, hqw, hq⟩ := Place.IsMoving.exists_marked hm D.k
  subst hqw
  have hφ : x q.φ ∈ 𝒜 := H.hx.memΓ q.φ (hD hq.isFrob.mem_D)
  obtain ⟨a, ha, f, hf, hfa⟩ := H.hx.chart q hw hq
  have ha' : a ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule := by
    refine Submodule.smul_mono (H.c_le q.w) ?_ ha
    exact fun y hy => Algebra.adjoin_le (Set.singleton_subset_iff.2 hφ) hy
  have hτΓ : q.τ ∈ D.Γ := hD (Place.I_le_D q.w hq.isTau.1.1)
  have hτ : q.τ ∈ H.congruenceSubgroupModMax := by
    refine ⟨hτΓ, ?_⟩
    rw [hfa]
    exact one_add_mul_one_add_sub_one_mem_smul (H.mem_maximalIdeal_smul_of_mem_smul hf) ha'
  have hle := Place.IsTau.I_le hm hq.isTau (H.congruenceSubgroupModMax_isClosed hAR) hτ
  exact (hle ⟨hg, hgk⟩).2

end ArtinAllFieldsProofs.OrderLiftingStep
