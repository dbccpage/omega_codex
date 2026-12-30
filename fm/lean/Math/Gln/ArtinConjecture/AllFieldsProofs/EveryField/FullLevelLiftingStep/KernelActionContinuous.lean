import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.OrderLiftingStep
open ArtinSoluble ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal ArtinAllFieldsProofs.EventuallyFullOrder

section Small
variable {R : Type} [CommRing R] {n : ℕ}

theorem moving_entry_mem {I : Ideal R} {N : Submodule R (Mat n R)} {a : Mat n R} (ha : a ∈ I • N)
    (i k : Fin (n + 1)) : a i k ∈ I := by
  refine Submodule.smul_induction_on ha (fun r hr _ _ => ?_) (fun x y hx hy => ?_)
  · rw [Matrix.smul_apply, smul_eq_mul]; exact I.mul_mem_right _ hr
  · rw [Matrix.add_apply]; exact add_mem hx hy

theorem moving_mem_smul_top {I : Ideal R} {a : Mat n R} (ha : ∀ i k, a i k ∈ I) :
    a ∈ I • (⊤ : Submodule R (Mat n R)) := by
  rw [Matrix.matrix_eq_sum_single a]
  refine sum_mem fun i _ => sum_mem fun k _ => ?_
  rw [show Matrix.single i k (a i k) = a i k • Matrix.single i k (1 : R) by rw [Matrix.smul_single, smul_eq_mul, mul_one]]
  exact Submodule.smul_mem_smul (ha i k) trivial

theorem moving_conj_sub_mem {I : Ideal R} {u v : Mat n R} (hu : IsUnit u.det) (hv : IsUnit v.det)
    (h : ∀ i k, (u - v) i k ∈ I) (m : Mat n R) : u * m * u⁻¹ - v * m * v⁻¹ ∈ I • (⊤ : Submodule R (Mat n R)) := by
  refine moving_mem_smul_top fun i k => ?_
  let φ := (Ideal.Quotient.mk I).mapMatrix (m := Fin (n + 1))
  have e1 : φ u = φ v := by
    ext a b
    exact Ideal.Quotient.eq.2 (h a b)
  have hr : φ u * φ u⁻¹ = 1 := by rw [← map_mul, Matrix.mul_nonsing_inv _ hu, map_one]
  have hl : φ v⁻¹ * φ v = 1 := by rw [← map_mul, Matrix.nonsing_inv_mul _ hv, map_one]
  have e2 : φ u⁻¹ = φ v⁻¹ := by
    rw [← one_mul (φ u⁻¹), ← hl, mul_assoc, ← e1, hr, mul_one]
  have e3 : φ (u * m * u⁻¹) = φ (v * m * v⁻¹) := by simp only [map_mul, e1, e2]
  exact Ideal.Quotient.eq.1 (congrFun (congrFun e3 i) k)

end Small

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ} {M₁ M₂ : Subgroup (𝔾 p)} {Z : Set (Place p)} {R : Type}
  [CommRing R] [CA.IsCNL R] {𝒜 : Subalgebra R (Mat n R)} {𝔟 : Ideal R} {𝔠 : Place p → Ideal R} {c x : 𝔾 p → Mat n R}
  {σ : Type} {v : σ → Place p} {e : σ → Mat n R}

theorem Hyp.moving_locallyConstant (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e)
    (m : Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R)) : IsLocallyConstant fun g : D.k.toSubgroup => H.rep g m := by
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_
  obtain ⟨N, -, -, hN⟩ := H.hx.cont
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul (IsLocalRing.maximalIdeal R) (IdealSmulOrder 𝒜 𝔟)
  filter_upwards [hN (k + 1) g] with t ht
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal] at ht
  simp only [H.rep_apply]
  refine (Submodule.Quotient.eq _).2 ?_
  simp only [Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub]
  have h1 := moving_conj_sub_mem (H.det_x t.2) (H.det_x g.2) (moving_entry_mem ht) (m : Mat n R)
  have h2 : x t * (m : Mat n R) * (x t)⁻¹ - x g * (m : Mat n R) * (x g)⁻¹ ∈ IdealSmulOrder 𝒜 𝔟 :=
    sub_mem (conj_mem_smul (H.nrm_x t.2) m.2) (conj_mem_smul (H.nrm_x g.2) m.2)
  have h3 := (hk (k + 1) (Nat.le_succ k)).le (Submodule.mem_inf.2 ⟨h1, h2⟩)
  rw [Nat.add_sub_cancel_left, pow_one] at h3
  rw [Submodule.mul_smul]
  exact Submodule.smul_mono le_rfl inf_le_right h3

theorem Hyp.moving_isClosed_ker (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) :
    IsClosed ((Subgroup.map D.k.toSubgroup.subtype (MonoidHom.ker H.rep) : Subgroup (𝔾 p)) : Set (𝔾 p)) := by
  rw [Subgroup.coe_map]
  refine D.k.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ ?_
  have h : ((MonoidHom.ker H.rep : Subgroup D.k.toSubgroup) : Set D.k.toSubgroup) = ⋂ m, {g | H.rep g m = m} := by
    ext g
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_iInter, Set.mem_ofPred_eq, LinearMap.ext_iff,
      Module.End.one_apply]
  rw [h]
  exact isClosed_iInter fun m => ((H.moving_locallyConstant m).isClopen_fiber m).isClosed

end ArtinAllFieldsProofs.OrderLiftingStep
