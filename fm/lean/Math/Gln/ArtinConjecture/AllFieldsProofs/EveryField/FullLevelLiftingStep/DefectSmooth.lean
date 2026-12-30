import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.DefectEquation
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.OrderLiftingStep
open ArtinSoluble ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal ArtinAllFieldsProofs.EventuallyFullOrder
open Topology Filter

section General

theorem exists_invariant {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (K : OpenSubgroup G) {α : Type} (f : K.toSubgroup → α) (hf : IsLocallyConstant f) :
    ∃ U : OpenNormalSubgroup G, ∀ g u : K.toSubgroup, (u : G) ∈ U → f (g * u) = f g := by
  have hc : IsCompact (Set.univ : Set K.toSubgroup) :=
    (Topology.IsInducing.subtypeVal.isCompact_iff).2 (by simpa using K.isClosed.isCompact)
  have ev : ∀ᶠ u in 𝓝 (1 : K.toSubgroup), ∀ g ∈ (Set.univ : Set K.toSubgroup), f (g * u) = f g := by
    refine hc.eventually_forall_of_forall_eventually fun g _ => ?_
    have t : Tendsto (fun q : K.toSubgroup × K.toSubgroup => q.2 * q.1) (𝓝 (1, g)) (𝓝 g) := by
      simpa [Pi.mul_def] using (continuous_snd.mul continuous_fst).tendsto ((1 : K.toSubgroup), g)
    filter_upwards [t.eventually (hf.eventually_eq g),
      (continuous_snd.tendsto ((1 : K.toSubgroup), g)).eventually (hf.eventually_eq g)] with q h1 h2
    exact h1.trans h2.symm
  obtain ⟨O, hO, hopen, h1⟩ := mem_nhds_iff.1 ev
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (K.isOpen.isOpenMap_subtype_val _ hopen) ⟨1, h1, rfl⟩
  refine ⟨U, fun g u hu => ?_⟩
  obtain ⟨u', hu', e⟩ := hU hu
  obtain rfl : u' = u := Subtype.ext e
  exact hO hu' g trivial

variable {R : Type} [CommRing R] {n : ℕ}

theorem smul_top_mul_left {I : Ideal R} {a : Mat n R} (b : Mat n R)
    (ha : a ∈ I • (⊤ : Submodule R (Mat n R))) : a * b ∈ I • (⊤ : Submodule R (Mat n R)) := by
  rw [← Algebra.top_toSubmodule] at ha ⊢
  exact mul_mem_smul_left ha Algebra.mem_top

theorem smul_top_mul_right {I : Ideal R} (a : Mat n R) {b : Mat n R}
    (hb : b ∈ I • (⊤ : Submodule R (Mat n R))) : a * b ∈ I • (⊤ : Submodule R (Mat n R)) := by
  rw [← Algebra.top_toSubmodule] at hb ⊢
  exact mul_mem_smul_right Algebra.mem_top hb

end General

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ} {M₁ M₂ : Subgroup (𝔾 p)} {Z : Set (Place p)} {R : Type}
  [CommRing R] [CA.IsCNL R] {𝒜 : Subalgebra R (Mat n R)} {𝔟 : Ideal R} {𝔠 : Place p → Ideal R} {c x : 𝔾 p → Mat n R}
  {σ : Type} {v : σ → Place p} {e : σ → Mat n R}

theorem Hyp.x_unif (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) (m : ℕ) :
    ∃ U : OpenNormalSubgroup (𝔾 p), ∀ g u : D.k.toSubgroup, (u : 𝔾 p) ∈ U →
      x (g * u) - x g ∈ Ring.jacobson R ^ m • (⊤ : Submodule R (Mat n R)) := by
  obtain ⟨U, hU⟩ := exists_invariant D.k
    (fun g => (Submodule.Quotient.mk (x g) : Mat n R ⧸ Ring.jacobson R ^ m • (⊤ : Submodule R (Mat n R))))
    ((IsLocallyConstant.iff_eventually_eq _).2 fun g => by
      filter_upwards [H.hx.cont.eventually_mem_top m g] with g' h using (Submodule.Quotient.eq _).2 h)
  exact ⟨U, fun g u hu => (Submodule.Quotient.eq _).1 (hU g u hu)⟩

theorem Hyp.dft_smooth (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) : SmoothOn₂ ⊤ H.dft := by
  obtain ⟨m, hm⟩ := IsCont.artinRees (Ring.jacobson R) (N := (⊤ : Submodule R (Mat n R))) Module.Finite.fg_top
    (IdealSmulOrder 𝒜 𝔟) 1
  obtain ⟨U, hU⟩ := H.x_unif m
  refine ⟨U, fun a b u v _ _ _ _ hu hv => ?_⟩
  have hN : ((b⁻¹ * u * b * v : D.k.toSubgroup) : 𝔾 p) ∈ U :=
    mul_mem (by simpa using! U.isNormal'.conj_mem _ hu (b : 𝔾 p)⁻¹) hv
  have du := hU (a * b) _ hN
  rw [← Subgroup.coe_mul, show a * b * (b⁻¹ * u * b * v) = a * u * (b * v) by group] at du
  have dw : x (a * u) * x (b * v) - x a * x b ∈ Ring.jacobson R ^ m • (⊤ : Submodule R (Mat n R)) := by
    rw [show x (a * u) * x (b * v) - x a * x b = (x (a * u) - x a) * x (b * v) + x a * (x (b * v) - x b) by noncomm_ring]
    exact add_mem (smul_top_mul_left _ (hU a u hu)) (smul_top_mul_right _ (hU b v hv))
  refine H.dft_eq_of ?_
  have hBA := sub_mem (H.multiplicativityDefectMatrix_mem (a * u) (b * v)) (H.multiplicativityDefectMatrix_mem a b)
  have hunit := H.isUnit_solution_mul_solution (a * u) (b * v)
  have key : (multiplicativityDefectMatrix x (a * u) (b * v) - multiplicativityDefectMatrix x a b) * (x (a * u : D.k.toSubgroup) * x (b * v : D.k.toSubgroup)) ∈
      Ring.jacobson R ^ m • (⊤ : Submodule R (Mat n R)) := by
    have e1 := H.one_add_multiplicativityDefectMatrix_mul (a * u) (b * v)
    have e2 := H.one_add_multiplicativityDefectMatrix_mul a b
    simp only [Subgroup.coe_mul] at e1 e2 du dw ⊢
    rw [show (multiplicativityDefectMatrix x (a * u) (b * v) - multiplicativityDefectMatrix x a b) * (x (a * u) * x (b * v)) =
      (1 + multiplicativityDefectMatrix x (a * u) (b * v)) * (x (a * u) * x (b * v)) - (1 + multiplicativityDefectMatrix x a b) * (x a * x b)
        - (1 + multiplicativityDefectMatrix x a b) * (x (a * u) * x (b * v) - x a * x b) by noncomm_ring, e1, e2]
    exact sub_mem du (smul_top_mul_right _ dw)
  have hd : multiplicativityDefectMatrix x (a * u) (b * v) - multiplicativityDefectMatrix x a b ∈ Ring.jacobson R ^ m • (⊤ : Submodule R (Mat n R)) := by
    have := smul_top_mul_left (x (a * u : D.k.toSubgroup) * x (b * v : D.k.toSubgroup))⁻¹ key
    rwa [mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hunit), mul_one] at this
  have := hm _ hd hBA
  rwa [pow_one, IsLocalRing.ringJacobson_eq_maximalIdeal, ← Submodule.mul_smul] at this

end ArtinAllFieldsProofs.OrderLiftingStep
