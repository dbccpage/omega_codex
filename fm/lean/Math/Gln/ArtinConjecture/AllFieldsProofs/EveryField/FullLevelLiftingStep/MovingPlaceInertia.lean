import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.KernelActionContinuous
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.OrderLiftingStep
open ArtinSoluble ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal ArtinAllFieldsProofs.EventuallyFullOrder

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ} {M₁ M₂ : Subgroup (𝔾 p)} {Z : Set (Place p)} {R : Type}
  [CommRing R] [CA.IsCNL R] {𝒜 : Subalgebra R (Mat n R)} {𝔟 : Ideal R} {𝔠 : Place p → Ideal R} {c x : 𝔾 p → Mat n R}
  {σ : Type} {v : σ → Place p} {e : σ → Mat n R}

theorem Hyp.trivialOn_moving (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) {w : Place p} (hw : w ∈ Z) (hm : w.IsMoving) :
    TrivialOn H.rep w.I := by
  obtain ⟨q, hqw, hq⟩ := Place.IsMoving.exists_marked hm D.k
  have hD : w.D ≤ D.Γ := (H.hZA w hw).elim (fun h => absurd h hm.not_mem_pPlaces) fun h => h.2
  have hφ : x q.φ ∈ 𝒜 := H.hx.memΓ q.φ (hD (hqw ▸ hq.isFrob.mem_D))
  obtain ⟨a, ha, f, hf, hfa⟩ := H.hx.chart q (hqw ▸ hw) hq
  have ha' : a ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule := by
    refine Submodule.smul_mono (H.c_le q.w) ?_ ha
    exact fun y hy => Algebra.adjoin_le (Set.singleton_subset_iff.2 hφ) hy
  have hf' : f ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule := Submodule.smul_mono_left H.b_le hf
  have hτ : H.rep ⟨q.τ, hq.isTau.1.2⟩ = 1 := by
    change cj 𝒜 𝔟 _ (x q.τ) = LinearMap.id
    rw [hfa, show (1 + f) * (1 + a) = 1 + (f + a + f * a) by noncomm_ring]
    exact conjAction_one_add_eq_id le_rfl (add_mem (add_mem hf' ha') (mul_mem_smul_left hf' (mem_A_of_smul ha')))
  have hle := Place.IsTau.I_le (hqw ▸ hm) hq.isTau H.moving_isClosed_ker ⟨⟨q.τ, hq.isTau.1.2⟩, hτ, rfl⟩
  intro g hg m
  obtain ⟨g', hg', hgg⟩ := hle ⟨hqw ▸ hg, g.2⟩
  obtain rfl : g' = g := Subtype.ext hgg
  exact LinearMap.congr_fun (MonoidHom.mem_ker.1 hg') m

end ArtinAllFieldsProofs.OrderLiftingStep
