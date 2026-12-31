import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.UnramifiedCochain
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.KernelFinite
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.Defect
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.DefectUnramified
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.PlaceRepresentatives
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.WildPlaceTrivialisation
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.MovingPlaceTrivialisation
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.ChartsAllMarkings
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.DualSelmerVanishing
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.LiftedSolution
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.OrderLiftingStep
open ArtinSoluble ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal ArtinAllFieldsProofs.EventuallyFullOrder

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ} {M₁ M₂ : Subgroup (𝔾 p)} {Z : Set (Place p)} {R : Type}
  [CommRing R] [CA.IsCNL R] {𝒜 : Subalgebra R (Mat n R)} {𝔟 : Ideal R} {𝔠 : Place p → Ideal R} {c x : 𝔾 p → Mat n R}
  {σ : Type} {v : σ → Place p} {e : σ → Mat n R}

theorem Hyp.exists_step_unram [Finite σ] [Finite (IsLocalRing.ResidueField R)] (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e)
    (hU : Unr D Z ((IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule) x) : Goal D Z 𝒜 𝔟 𝔠 c x v e := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  obtain ⟨ι₀, _, w₀, τ, φ, hR⟩ := H.exists_reps
  have hFin := H.isFin
  obtain ⟨N, hN⟩ := hFin.torsion
  obtain ⟨ρ', hB⟩ := exists_dual (K := D.k) hFin hN
  have hP1 : ∀ j, 1 + e j ∈ 𝒜 := fun j => add_mem (one_mem 𝒜) (mem_A_of_smul (H.he j))
  have hP1u : ∀ j, IsUnit (1 + e j).det := fun j => det_unit (res1_one_add le_rfl (H.he j))
  have hP2 : ∀ j, ((1 + e j).transpose)⁻¹ ∈ 𝒜 := fun j => by
    refine matInv_mem 𝒜 (H.htr _ (hP1 j)) ?_
    rw [Matrix.det_transpose]; exact hP1u j
  have hP2u : ∀ j, IsUnit (((1 + e j).transpose)⁻¹).det := fun j => by
    rw [Matrix.det_nonsing_inv, Matrix.det_transpose]; exact (hP1u j).ringInverse
  have tw := fun j => H.exists_triv_wild (hP1 j) (hP1u j) (H.hx.frame j)
  have tc := fun j => H.exists_triv_wild (hP2 j) (hP2u j) (H.hx.frame' j)
  have tm := fun i => H.exists_triv_moving (hR.deep i) (hR.reps.mem (Sum.inr (Sum.inr i))) (hR.split i) rfl rfl
  choose t1 ht1s ht1r ht1f using tw
  choose t2 ht2s ht2r ht2f using tc
  choose t3 ht3s ht3r E hE ht3c using tm
  let t : σ ⊕ σ ⊕ ι₀ → D.k.toSubgroup → Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R) := Sum.elim t1 (Sum.elim t2 t3)
  have hwild : ∀ j, v j ∈ pPlaces p := fun j => H.hv.mem j
  have hwild' : ∀ j, complexConjugation p • v j ∈ pPlaces p := fun j => by
    have := H.hv.mem j
    simp only [pPlaces, Set.mem_ofPred_eq, Place.char_smul] at this ⊢
    exact this
  have hmov : ∀ i, w₀ i ∉ pPlaces p := fun i => (hR.deep i).moving.not_mem_pPlaces
  have hL : ∀ i, B1 H.rep (W v w₀ i).D ≤ H.L w₀ τ φ i ∧ H.L w₀ τ φ i ≤ Z1 H.rep (W v w₀ i).D := by
    rintro (j | j | i)
    · have hw1 : W v w₀ (Sum.inl j) ∈ pPlaces p := hwild j
      rw [Hyp.L, localConditionSubmodule_of_mem _ _ _ hw1]
      exact ⟨le_rfl, B1_le_Z1 hFin.smooth⟩
    · have hw1 : W v w₀ (Sum.inr (Sum.inl j)) ∈ pPlaces p := hwild' j
      rw [Hyp.L, localConditionSubmodule_of_mem _ _ _ hw1]
      exact ⟨le_rfl, B1_le_Z1 hFin.smooth⟩
    · have hw1 : W v w₀ (Sum.inr (Sum.inr i)) ∉ pPlaces p := hmov i
      rw [Hyp.L, localConditionSubmodule_of_not_mem _ _ _ hw1]
      refine ⟨le_inf (B1_le_Z1 hFin.smooth) fun h ⟨m, hm⟩ => ?_, inf_le_left⟩
      have hτI : ((τ i : D.k.toSubgroup) : 𝔾 p) ∈ (w₀ i).I := (hR.deep i).isTau.1.1
      have h0 : h (RepresentativeMarking (σ := σ) τ (Sum.inr (Sum.inr i))) = 0 := by
        simp only [RepresentativeMarking, Sum.elim_inr]
        rw [hm _ ((w₀ i).I_le_D hτI),
          H.trivialOn_moving (hR.reps.mem (Sum.inr (Sum.inr i))) (hR.deep i).moving _ hτI, sub_self]
      simp only [Submodule.mem_comap, LinearMap.proj_apply, h0, zero_mem]
  obtain ⟨u, su, hi, hu, hLu⟩ := ArtinAllFields.AppS.smul_obstruction (K := D.k) (S := Z) (v := W v w₀) D.complex_k H.level hR.reps hB
    (fun w hw => H.trivialOn hw) (H.L w₀ τ φ) hL 1 (fun y hy o => by rw [one_smul]; exact H.claim hR hB y hy o)
    H.dft_cocycle (H.dft_unram hU) t
    (by rintro (j | j | i); exacts [ht1s j, ht2s j, ht3s i])
    (by rintro (j | j | i); exacts [ht1r j, ht2r j, ht3r i])
  have m1 : ∀ j, ∃ m, ∀ g : D.k.toSubgroup, ↑g ∈ (v j).D → (1 • t1 j - u) g = H.rep g m - m := fun j => by
    have := hLu (Sum.inl j)
    have hw1 : W v w₀ (Sum.inl j) ∈ pPlaces p := hwild j
    rw [Hyp.L, localConditionSubmodule_of_mem _ _ _ hw1] at this
    exact this
  have m2 : ∀ j, ∃ m, ∀ g : D.k.toSubgroup, ↑g ∈ (complexConjugation p • v j).D → (1 • t2 j - u) g = H.rep g m - m := fun j => by
    have := hLu (Sum.inr (Sum.inl j))
    have hw1 : W v w₀ (Sum.inr (Sum.inl j)) ∈ pPlaces p := hwild' j
    rw [Hyp.L, localConditionSubmodule_of_mem _ _ _ hw1] at this
    exact this
  choose m₁ hm₁ using m1
  choose m₂ hm₂ using m2
  refine ⟨cochainLiftedSolution D x u, fun j => (1 + sec (m₁ j)) * (1 + e j) - 1,
    fun j => (1 + sec (m₂ j)) * ((1 + e j).transpose)⁻¹ - 1, ⟨H.lift_cont su, H.lift_res, H.lift_mul hu, ?_, H.lift_unr hU hu hi,
      H.chart_all hR _ (H.lift_cont su) H.lift_res (H.lift_mul hu) H.lift_memΓ H.lift_nrm fun i => ?_,
      H.lift_mem, H.lift_memΓ, H.lift_span, fun j => ?_, fun j => ?_⟩, H.lift_cong, fun j => ?_, fun j => H.frame_f j _ _⟩
  ·
    intro g hg
    exact H.lift_pol g hg
  ·
    have hN := hLu (Sum.inr (Sum.inr i))
    have hw1 : W v w₀ (Sum.inr (Sum.inr i)) ∉ pPlaces p := hmov i
    rw [Hyp.L, localConditionSubmodule_of_not_mem _ _ _ hw1] at hN
    exact H.lift_chart (hR.split i (Place.IsFrob.mem_D (hR.deep i).isFrob)) (hE i) (ht3c i) hN.2
  · intro g hg hk
    have := H.lift_frame (hP1 j) (hP1u j) (ht1f j) (hm₁ j) g hg hk
    simpa only [add_sub_cancel] using this
  · intro g hg hk
    have := H.lift_frame (hP2 j) (hP2u j) (ht2f j) (hm₂ j) g hg hk
    simpa only [add_sub_cancel] using this
  · simpa only [sub_sub] using H.frame_e j (m₁ j)

end ArtinAllFieldsProofs.OrderLiftingStep
