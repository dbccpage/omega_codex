import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.OrderLiftingStep
open ArtinSoluble ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal ArtinAllFieldsProofs.EventuallyFullOrder

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ} {M₁ M₂ : Subgroup (𝔾 p)} {Z : Set (Place p)} {R : Type}
  [CommRing R] [CA.IsCNL R] {𝒜 : Subalgebra R (Mat n R)} {𝔟 : Ideal R} {𝔠 : Place p → Ideal R} {c x : 𝔾 p → Mat n R}
  {σ : Type} {v : σ → Place p} {e : σ → Mat n R}

theorem Hyp.isFin [Finite (IsLocalRing.ResidueField R)] (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) : IsFin p H.rep := by
  set 𝔪 := IsLocalRing.maximalIdeal R with h𝔪
  have : IsNoetherian R (Mat n R) := isNoetherian_of_isNoetherianRing_of_finite R (Mat n R)
  have hkill : ∀ r ∈ 𝔪, ∀ m : Kern 𝒜 𝔟 𝔪, r • m = 0 := by
    intro r hr m
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    simp only [Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_smul]
    rw [Submodule.mul_smul]
    exact Submodule.smul_mem_smul hr m.2
  refine ⟨?_, ?_, 1, fun m => ?_⟩
  · have h : Module.IsTorsionBySet R (Kern 𝒜 𝔟 𝔪) (𝔪 : Set R) := fun m r => hkill r r.2 m
    let := h.module
    have := h.isScalarTower (S := R)
    have : Finite (R ⧸ 𝔪) := ‹Finite (IsLocalRing.ResidueField R)›
    have : Module.Finite (R ⧸ 𝔪) (Kern 𝒜 𝔟 𝔪) := Module.Finite.of_restrictScalars_finite R _ _
    exact Module.finite_of_finite (R ⧸ 𝔪)
  ·
    obtain ⟨N, hN⟩ := Ideal.exists_pow_inf_eq_pow_smul 𝔪 (IdealSmulOrder 𝒜 𝔟)
    have hAR : ∀ d ∈ IdealSmulOrder 𝒜 𝔟, d ∈ 𝔪 ^ (N + 1) • (⊤ : Submodule R (Mat n R)) → d ∈ (𝔪 * 𝔟) • 𝒜.toSubmodule := by
      intro d hd hd'
      rw [Submodule.mul_smul]
      have h1 := (hN (N + 1) (Nat.le_succ N)).le ⟨hd', hd⟩
      rw [Nat.add_sub_cancel_left, pow_one] at h1
      exact Submodule.smul_mono le_rfl inf_le_right h1
    have hL : ∀ a d : Mat n R, d ∈ 𝔪 ^ (N + 1) • (⊤ : Submodule R (Mat n R)) →
        a * d ∈ 𝔪 ^ (N + 1) • (⊤ : Submodule R (Mat n R)) ∧ d * a ∈ 𝔪 ^ (N + 1) • (⊤ : Submodule R (Mat n R)) := by
      intro a d hd
      rw [← Algebra.top_toSubmodule] at hd ⊢
      exact ⟨mul_mem_smul_right Algebra.mem_top hd, mul_mem_smul_left hd Algebra.mem_top⟩
    obtain ⟨N', -, -, hc'⟩ := H.hx.cont
    have hnb : ∀ᶠ g : D.k.toSubgroup in nhds 1,
        x g - x 1 ∈ 𝔪 ^ (N + 1) • (⊤ : Submodule R (Mat n R)) := by
      filter_upwards [hc' (N + 1) 1] with g hg
      refine Submodule.smul_mono ?_ le_top hg
      rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    rw [nhds_subtype, Filter.eventually_comap] at hnb
    obtain ⟨V, hV, hVo, h1V⟩ := eventually_nhds_iff.1 hnb
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hVo h1V
    intro m
    refine ⟨U, fun g hg => ?_⟩
    have hd : x g - x 1 ∈ 𝔪 ^ (N + 1) • (⊤ : Submodule R (Mat n R)) := hV _ (hU hg) g rfl
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    have e1 : H.rep (1 : D.k.toSubgroup) (Submodule.Quotient.mk m) = Submodule.Quotient.mk m := by simp
    refine Eq.trans ?_ e1
    rw [H.rep_apply, H.rep_apply]
    refine (Submodule.Quotient.eq _).2 ?_
    simp only [Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub, OneMemClass.coe_one]
    refine hAR _ (sub_mem (conj_mem_smul (H.nrm_x g.2) m.2) (conj_mem_smul (H.nrm_x (one_mem _)) m.2)) ?_
    have e2 : x g * (m : Mat n R) * (x g)⁻¹ - x 1 * m * (x 1)⁻¹ =
        (x g - x 1) * (m * (x g)⁻¹) + x 1 * m * (x g)⁻¹ * ((x 1 - x g) * (x 1)⁻¹) := by
      have k1 : (x g)⁻¹ * x g = 1 := Matrix.nonsing_inv_mul _ (H.det_x g.2)
      have k2 : x 1 * (x 1)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (H.det_x (one_mem _))
      calc _ = (x g - x 1) * (m * (x g)⁻¹)
            + x 1 * m * ((x g)⁻¹ * (x 1 * (x 1)⁻¹) - ((x g)⁻¹ * x g) * (x 1)⁻¹) := by
            rw [k1, k2, mul_one, one_mul]; noncomm_ring
        _ = _ := by noncomm_ring
    rw [e2]
    refine add_mem (hL _ _ hd).2 (hL _ _ (hL _ _ ?_).2).1
    rw [← neg_sub]
    exact neg_mem hd
  · rw [pow_one, ← Nat.cast_smul_eq_nsmul R]
    exact hkill _ H.p_mem m

end ArtinAllFieldsProofs.OrderLiftingStep
